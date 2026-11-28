// ==UserScript==
// @name         DeepSeek 公式渲染修复（KaTeX）
// @namespace    https://chat.deepseek.com/
// @version      1.2.0
// @description  自动把 DeepSeek 网页版里没渲染的 LaTeX（\[...\]、$$...$$、\(...\)、\begin{...}、被吞掉定界符的公式）用 KaTeX 重新渲染
// @author       Doubao
// @match        https://chat.deepseek.com/*
// @run-at       document-idle
// @grant        none
// @license      MIT
// ==/UserScript==

/*
 * 原理：
 * DeepSeek 的解析器在流式输出时会把块公式的 \[ / \] 吃掉，且常把一句话拆进多个 <span>，
 * 于是公式以裸文本（甚至只剩一个孤零零的 ]）留在 DOM 里，永远不会补渲染。
 * 本脚本按「段落块」拼接整段文本识别公式，再用 Range 跨节点替换成 KaTeX 渲染结果。
 *
 * 依赖浏览器扩展：Tampermonkey / ScriptCat。
 */

(function () {
  'use strict';

  /* ================= 配置 ================= */
  const KATEX_VERSION = '0.16.11';
  const CDN_BASES = [
    'https://registry.npmmirror.com/katex/' + KATEX_VERSION + '/files/dist',
    'https://cdn.jsdelivr.net/npm/katex@' + KATEX_VERSION + '/dist',
    'https://fastly.jsdelivr.net/npm/katex@' + KATEX_VERSION + '/dist',
    'https://unpkg.com/katex@' + KATEX_VERSION + '/dist',
  ];
  const DEBOUNCE = 120;        // 流式输出期间合并渲染的间隔(ms)
  const SWEEP_INTERVAL = 4000; // 兜底巡检间隔(ms)
  const MAX_MATH_LEN = 3000;   // 单条公式最大长度
  const DEBUG = false;         // 排查时改 true，控制台会打印识别细节

  const TAG = '[DS-KaTeX]';
  const CONTAINER_SEL = '.ds-markdown, [class*="ds-markdown"], [class*="ds-think"]';
  const SKIP_TAGS = new Set(['PRE', 'CODE', 'SCRIPT', 'STYLE', 'TEXTAREA', 'INPUT', 'BUTTON', 'SVG', 'MATH']);
  const BLOCK_TAGS = new Set(['P', 'DIV', 'LI', 'UL', 'OL', 'TD', 'TH', 'TR', 'TABLE', 'BLOCKQUOTE',
    'H1', 'H2', 'H3', 'H4', 'H5', 'H6', 'SECTION', 'ARTICLE', 'MAIN', 'BODY', 'DETAILS', 'SUMMARY',
    'FIGURE', 'FORM', 'HEADER', 'FOOTER', 'ASIDE', 'NAV', 'PRE', 'DL', 'DD', 'DT']);
  const CJK_RE = /[\u3000-\u303F\u4E00-\u9FFF\uFF01-\uFF60]/;
  const STOPWORDS = /\b(the|and|with|for|that|this|which|from|are|was|were|is|be|then|when|where|can|will|used|we|you|it)\b/i;

  /* ================= KaTeX 加载 ================= */
  let katexState = 0; // 0 未开始/失败, 1 加载中, 2 就绪
  let timer = null;
  const pending = new Set();      // 待处理容器
  const cleanLen = new WeakMap(); // 容器上次处理完的文本长度，避免空转

  function loadKatex() {
    if (katexState === 1 || katexState === 2) return;
    if (window.katex && typeof window.katex.render === 'function') { katexState = 2; return; }
    katexState = 1;
    let i = 0;
    const next = () => {
      if (i >= CDN_BASES.length) {
        katexState = 0;
        console.warn(TAG, 'KaTeX 全部 CDN 加载失败');
        return;
      }
      const base = CDN_BASES[i++];
      const link = document.createElement('link');
      link.rel = 'stylesheet';
      link.href = base + '/katex.min.css';
      link.dataset.dsktx = '1';
      document.head.appendChild(link);

      const script = document.createElement('script');
      script.src = base + '/katex.min.js';
      script.async = true;
      script.onload = () => {
        katexState = 2;
        console.info(TAG, 'KaTeX 就绪，来源：' + base);
        schedule(true);
      };
      script.onerror = () => {
        script.remove();
        link.remove();
        next();
      };
      document.head.appendChild(script);
    };
    next();
  }

  /* ================= 文本匹配规则 ================= */
  const MATCHERS = [
    { name: 'bracket', re: /\\\[([\s\S]{1,4000}?)\\\]/g, display: true, prio: 0 },
    { name: 'dollar', re: /\$\$([\s\S]{1,4000}?)\$\$/g, display: true, prio: 1 },
    { name: 'env', re: /\\begin\{([a-zA-Z*]+)\}[\s\S]{1,4000}?\\end\{\1\}/g, display: true, prio: 2 },
    { name: 'paren', re: /\\\(([\s\S]{1,4000}?)\\\)/g, display: false, prio: 3 },
    { name: 'bareBracket', re: /\[([^\[\]\n]{1,600}?)\]/g, display: true, prio: 4 },
    { name: 'bareParen', re: /\(([^()\n]{1,300}?)\)/g, display: false, prio: 5 },
  ];

  function isUsable(m) {
    const c = m.content;
    if (!c || !c.trim() || c.length > MAX_MATH_LEN) return false;
    if (m.name === 'paren' && c.indexOf('\n') !== -1) return false;
    if (m.name === 'dollar' && !/\\[a-zA-Z]+|[_^=]/.test(c)) return false;
    if (m.name === 'bareBracket' || m.name === 'bareParen') {
      if (CJK_RE.test(c)) return false;
      if (!/\\[a-zA-Z]{2,}/.test(c)) return false;
      if (c.length > 600) return false;
    }
    return true;
  }

  function findNext(text, from) {
    let best = null;
    for (const pat of MATCHERS) {
      pat.re.lastIndex = from;
      const m = pat.re.exec(text);
      if (!m) continue;
      const raw = pat.name === 'env' ? m[0] : m[1];
      if (!raw) continue;
      const cand = { start: m.index, end: m.index + m[0].length, content: raw, display: pat.display, name: pat.name, prio: pat.prio };
      if (!best || cand.start < best.start || (cand.start === best.start && cand.prio < best.prio)) best = cand;
    }
    return best;
  }

  function findNextValid(text) {
    let from = 0;
    while (from < text.length) {
      const m = findNext(text, from);
      if (!m) return null;
      if (isUsable(m)) return m;
      from = m.end;
    }
    return null;
  }

  function spanOfTrimmed(text) {
    const start = text.length - text.trimStart().length;
    const end = text.trimEnd().length;
    return { start, end, content: text.slice(start, end) };
  }

  /* 情况一：整段只剩结尾的 ]，开头定界符被吞掉的块公式
   * 形如 "A_u = \frac{u_o}{u_i} = -g_m R_D \parallel r_o]"（前面可能还带一句中文提示） */
  function matchEndBracket(text) {
    const sp = spanOfTrimmed(text);
    if (!sp.content || sp.content.charAt(sp.content.length - 1) !== ']') return null;
    const body = sp.content.slice(0, -1).trimEnd();
    if (/\\\[|\\\]|\\\(|\\\)|\$\$/.test(body)) return null; // 自带定界符的交给正则
    let cut = 0;
    for (let i = body.length - 1; i >= 0; i--) {
      if (CJK_RE.test(body.charAt(i))) { cut = i + 1; break; }
    }
    const rawTail = body.slice(cut);
    const content = rawTail.trim();
    if (!content || content.length > 600) return null;
    if (CJK_RE.test(content)) return null;
    if (!/\\[a-zA-Z]{2,}/.test(content)) return null;
    if (!/[=_^]/.test(content)) return null;
    if (/\n\s*\n/.test(content)) return null;
    const cStart = sp.start + cut + (rawTail.length - rawTail.trimStart().length);
    // end 含结尾的 ]，替换时一并清掉
    return { start: cStart, end: sp.end, content: content, display: true, lone: true };
  }

  /* 情况二：段落里一段「裸公式」——不含中文、没有任何定界符，
   * 只要能看出是公式（有 \frac 之类命令 + 等号，且不是英文句子），就按块级渲染。
   * 截图里的形态就是这种：中文提示 + 换行 + 纯公式，定界符全丢。 */
  function matchNakedSegment(text) {
    const sp = spanOfTrimmed(text);
    const t = sp.content;
    if (!t || t.length > 900) return null;
    if (/\\\[|\\\]|\\\(|\\\)|\$\$/.test(t)) return null; // 有定界符的交给正则

    // 按中文字符切段，逐段判断
    const segs = [];
    let start = 0;
    for (let i = 0; i <= t.length; i++) {
      if (i === t.length || CJK_RE.test(t.charAt(i))) {
        if (i > start) segs.push([start, i]);
        start = i + 1;
      }
    }

    for (const seg of segs) {
      const a = seg[0];
      const b = seg[1];
      const raw = t.slice(a, b);
      const lead = raw.length - raw.trimStart().length;
      const trail = raw.length - raw.trimEnd().length;
      let content = raw.slice(lead, raw.length - trail);
      if (!content) continue;

      let sAbs = a + lead;
      let eAbs = b - trail;

      // 段尾若挂着被吃掉的 ]，一并纳入替换范围
      if (content.charAt(content.length - 1) === ']') {
        content = content.slice(0, -1).trimEnd();
        eAbs = sAbs + content.length;
      } else {
        let probe = eAbs;
        while (probe < t.length && t.charAt(probe) === ' ') probe++;
        if (t.charAt(probe) === ']') eAbs = probe + 1;
      }

      if (content.length < 5 || content.length > 400) continue;
      if (/\n\s*\n/.test(content)) continue;
      if (!/\\[a-zA-Z]{2,}/.test(content)) continue;
      if (!/=/.test(content)) continue;
      if (/[.!?]\s*$/.test(content)) continue;
      if (STOPWORDS.test(content)) continue;

      const wholeBlock = a === 0 && b === t.length;
      return { start: sp.start + sAbs, end: sp.start + eAbs, content, display: true, lone: wholeBlock };
    }
    return null;
  }

  function pickMatch(text) {
    return matchEndBracket(text) || matchNakedSegment(text) || findNextValid(text);
  }

  /* ================= 渲染 ================= */
  function renderMath(content, display) {
    const k = window.katex;
    if (!k || typeof k.render !== 'function') return null;
    const span = document.createElement('span');
    span.className = display ? 'dsktx-block' : 'dsktx-inline';
    span.setAttribute('data-dsktx', '1');
    if (display) span.title = content;
    try {
      k.render(content, span, {
        displayMode: !!display,
        throwOnError: false,
        strict: 'ignore',
        trust: false,
        errorColor: '#c0392b',
      });
    } catch (e) {
      return null;
    }
    return span;
  }

  /* ================= 按段落块收集文本 ================= */
  function buildBlockMap(container) {
    const map = new Map();
    const walker = document.createTreeWalker(container, NodeFilter.SHOW_TEXT, {
      acceptNode(node) {
        if (!node.nodeValue) return NodeFilter.FILTER_REJECT;
        let p = node.parentElement;
        while (p && p !== container.parentElement) {
          if (p.nodeType === 1) {
            if (SKIP_TAGS.has(p.tagName)) return NodeFilter.FILTER_REJECT;
            if (p.hasAttribute && p.hasAttribute('data-dsktx')) return NodeFilter.FILTER_REJECT;
            // 只跳过「确实已经渲染好」的 KaTeX（html/mathml 两套输出），
            // 渲染失败留下的 katex-error 外壳仍然要处理
            if (p.classList && (p.classList.contains('katex-html') || p.classList.contains('katex-mathml'))) {
              return NodeFilter.FILTER_REJECT;
            }
            const cls = typeof p.className === 'string' ? p.className : '';
            if (cls.indexOf('CodeMirror') !== -1) return NodeFilter.FILTER_REJECT;
            if (p.isContentEditable) return NodeFilter.FILTER_REJECT;
          }
          p = p.parentElement;
        }
        return NodeFilter.FILTER_ACCEPT;
      },
    });

    let n;
    while ((n = walker.nextNode())) {
      let p = n.parentElement;
      let block = null;
      while (p) {
        if (BLOCK_TAGS.has(p.tagName)) { block = p; break; }
        p = p.parentElement;
      }
      if (!block || !container.contains(block)) continue;
      let arr = map.get(block);
      if (!arr) { arr = []; map.set(block, arr); }
      arr.push(n);
    }
    return map;
  }

  function locate(its, offset) {
    for (const it of its) {
      if (offset >= it.start && offset < it.end) return { node: it.node, offset: offset - it.start };
    }
    const last = its[its.length - 1];
    if (offset >= last.end) return { node: last.node, offset: last.node.nodeValue.length };
    if (offset < its[0].start) return { node: its[0].node, offset: 0 };
    return null;
  }

  // 纯公式段渲染后，若紧邻的下一段只剩一个 ]，一并清掉（那是被吃掉的定界符残骸）
  function cleanupStrayBracket(block) {
    let sib = block.nextElementSibling;
    let hops = 0;
    while (sib && hops++ < 2) {
      const txt = (sib.textContent || '').trim();
      if (!txt) { sib = sib.nextElementSibling; continue; }
      if (/^\]$/.test(txt)) sib.remove();
      break;
    }
  }

  // 找包裹着这段裸公式的「渲染失败外壳」（DeepSeek 自己的错误块或 KaTeX 的 katex-error）
  function formulaWrapper(node, block) {
    let p = node.parentElement;
    while (p && p !== block) {
      if (p.nodeType === 1) {
        const cls = typeof p.className === 'string' ? p.className : '';
        if ((p.classList && p.classList.contains('katex')) || /katex-?error|math-?error/i.test(cls)) return p;
      }
      p = p.parentElement;
    }
    return null;
  }

  // 外壳里除了这段公式基本没别的内容，才可以整块替换掉（避免连带删掉后面的说明文字）
  function wrapperIsFormula(wrap, content) {
    const a = (wrap.textContent || '').replace(/\s+/g, '');
    const b = String(content).replace(/\s+/g, '');
    if (!b) return false;
    return a.length <= b.length + 20;
  }

  // 渲染结果如果被塞进了 katex / katex-error 外壳里，把外壳剥掉，避免留下空壳和错误样式
  function liftOutOfShell(el, block) {
    let p = el.parentElement;
    while (p && p !== block) {
      const cls = typeof p.className === 'string' ? p.className : '';
      const isShell = (p.classList && p.classList.contains('katex')) || /katex-?error|math-?error/i.test(cls);
      if (!isShell) break;
      let otherText = '';
      for (const n of p.childNodes) {
        if (n === el) continue;
        otherText += (n.textContent || '');
      }
      if (otherText.trim()) break;
      const grand = p.parentElement;
      if (!grand) break;
      grand.replaceChild(el, p);
      p = el.parentElement;
    }
  }

  function processBlock(block, nodes) {
    let rendered = 0;
    for (let guard = 0; guard < 30; guard++) {
      const its = [];
      let pos = 0;
      for (const node of nodes) {
        if (!node || !node.nodeValue || !block.contains(node)) continue;
        const len = node.nodeValue.length;
        its.push({ node, start: pos, end: pos + len });
        pos += len;
      }
      if (!its.length) break;

      const joined = its.map(x => x.node.nodeValue).join('');
      const m = pickMatch(joined);
      if (!m) break;

      const s = locate(its, m.start);
      const e = locate(its, m.end);
      if (!s || !e) break;

      const el = renderMath(m.content, m.display);
      if (!el) break;

      const wrap = formulaWrapper(s.node, block);
      if (wrap && wrapperIsFormula(wrap, m.content)) {
        // 失败外壳整块换掉，顺带清掉错误图标
        wrap.parentNode.insertBefore(el, wrap);
        wrap.remove();
      } else {
        const range = document.createRange();
        range.setStart(s.node, Math.min(s.offset, s.node.nodeValue.length));
        range.setEnd(e.node, Math.min(e.offset, e.node.nodeValue.length));
        range.deleteContents();
        range.insertNode(el);
      }
      liftOutOfShell(el, block);
      rendered++;
      if (m.lone) cleanupStrayBracket(block);
    }
    return rendered;
  }

  function mayHaveMath(text) {
    return text.indexOf('\\') !== -1 || text.indexOf('$$') !== -1;
  }

  function chainOf(el) {
    const parts = [];
    let n = el;
    while (n && n.nodeType === 1 && parts.length < 8) {
      let s = n.tagName.toLowerCase();
      const cls = typeof n.className === 'string' ? n.className.trim() : '';
      if (cls) s += '.' + cls.split(/\s+/).join('.');
      parts.unshift(s);
      n = n.parentElement;
    }
    return parts.join(' > ');
  }

  function firstLatexHost(container) {
    const els = container.querySelectorAll('*');
    for (const el of els) {
      if (el.children.length) continue;
      if ((el.textContent || '').indexOf('\\') !== -1) return el;
    }
    return null;
  }

  function processContainer(container) {
    if (!container || !container.isConnected) return;
    if (!mayHaveMath(container.textContent || '')) {
      cleanLen.set(container, container.textContent.length);
      return;
    }
    const map = buildBlockMap(container);
    let rendered = 0;
    for (const [block, nodes] of map) {
      try { rendered += processBlock(block, nodes); } catch (e) { if (DEBUG) console.warn(TAG, '块处理失败', e); }
    }
    cleanLen.set(container, container.textContent.length);

    if (!rendered && DEBUG) {
      const host = firstLatexHost(container);
      console.log(TAG, '未识别到公式 | 节点链:', host ? chainOf(host) : '(none)',
        '| 片段:', host ? (host.textContent || '').slice(0, 70) : '');
    }
  }

  /* ================= 调度 ================= */
  function schedule(immediate) {
    if (immediate && timer) {
      clearTimeout(timer);
      timer = null;
    }
    if (timer) return;
    timer = setTimeout(() => { timer = null; run(); }, immediate ? 0 : DEBOUNCE);
  }

  function containers() {
    const all = document.querySelectorAll(CONTAINER_SEL);
    const res = [];
    for (const el of all) {
      if (el.parentElement && el.parentElement.closest(CONTAINER_SEL)) continue; // 只取最外层
      res.push(el);
    }
    return res;
  }

  function run() {
    if (katexState !== 2) { loadKatex(); return; }

    const targets = [];
    if (pending.size) {
      for (const c of pending) if (c.isConnected) targets.push(c);
      pending.clear();
    } else {
      for (const c of containers()) {
        if (mayHaveMath(c.textContent || '')) targets.push(c);
      }
    }

    for (const c of targets) {
      if (cleanLen.get(c) === c.textContent.length) continue; // 内容没变，跳过
      try { processContainer(c); } catch (e) { console.warn(TAG, '处理容器出错', e); }
    }
  }

  function containerOf(el) {
    if (!el || el.nodeType !== 1) return null;
    const c = el.closest ? el.closest(CONTAINER_SEL) : null;
    if (c) return c;
    if (document.querySelector(CONTAINER_SEL)) return null;
    return document.querySelector('main') || document.body;
  }

  function onMutations(muts) {
    let dirty = false;
    for (const m of muts) {
      const t = m.target;
      const tel = t.nodeType === 1 ? t : t.parentElement;
      if (tel && tel.closest) {
        if (tel.closest('[data-dsktx]')) continue;
        if (tel.closest('textarea, input, [contenteditable="true"]')) continue;
      }

      if (m.type === 'characterData') {
        const c = t.parentElement ? containerOf(t.parentElement) : null;
        if (c) { pending.add(c); dirty = true; }
        continue;
      }

      const tc = containerOf(t);
      if (tc) { pending.add(tc); dirty = true; }

      for (const node of m.addedNodes) {
        if (node.nodeType !== 1) continue;
        if (node.hasAttribute && node.hasAttribute('data-dsktx')) continue;
        const near = containerOf(node);
        if (near) { pending.add(near); dirty = true; }
        if (node.querySelectorAll) {
          for (const x of node.querySelectorAll(CONTAINER_SEL)) pending.add(x);
        }
      }
    }
    if (dirty) schedule();
  }

  /* ================= 样式 ================= */
  function injectStyle() {
    if (document.getElementById('dsktx-style')) return;
    const style = document.createElement('style');
    style.id = 'dsktx-style';
    style.textContent = [
      '.dsktx-block{display:block;overflow-x:auto;overflow-y:hidden;padding:.15em 0;}',
      '.dsktx-block .katex-display{margin:0 !important;}',
      '.dsktx-block .katex{font-size:1.05em;}',
      '.dsktx-inline .katex{font-size:1em;}',
    ].join('\n');
    document.head.appendChild(style);
  }

  /* ================= 启动 ================= */
  function start() {
    injectStyle();
    loadKatex();

    const mo = new MutationObserver(onMutations);
    mo.observe(document.body, { childList: true, subtree: true, characterData: true });

    setTimeout(() => schedule(true), 300);
    setInterval(() => { if (katexState === 2) schedule(); }, SWEEP_INTERVAL);

    console.info(TAG, '已启用');
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', start, { once: true });
  } else {
    start();
  }
})();
