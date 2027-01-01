/**
 * Browser code for sizing, panning and zooming a blueprint graph, inlined by both
 * `AUDIT_REPORT.html` and `dep_graph.html` (each page must stay a single file).
 *
 * The graph starts whole when its labels stay readable, and otherwise at `READABLE` scale,
 * centred, for the reader to drag. Shrinking a wide graph to a phone gives 3px labels.
 *
 * Options: `pad` (px around the graph), `padTop()` (px kept free above it), `maxStart`
 * (largest starting scale), `autoHeight` (`{ target, max }`: the stage takes the height of
 * the drawn graph, and vertical swipes scroll the page while all of it shows), `wheel`
 * (zoom with the wheel) and `ignore` (selector of controls lying on the stage).
 */
export const GRAPH_VIEW_JS = String.raw`function graphView(stage, canvas, opts) {
    const READABLE = 0.75, MAX = 3.5, KEEP = 60, SLOP = 6;
    const svg = canvas.querySelector('svg');
    const w = parseFloat(svg.getAttribute('width')) || 800;
    const h = parseFloat(svg.getAttribute('height')) || 400;
    const pad = opts.pad;
    const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
    const padTop = () => opts.padTop ? opts.padTop() : pad;
    let scale = 1, fitScale = 1, tx = 0, ty = 0, moved = false, lastW = 0, lastH = 0;

    function apply() {
      // Part of the graph always stays on the stage.
      tx = clamp(tx, KEEP - w * scale, stage.clientWidth - KEEP);
      ty = clamp(ty, KEEP - h * scale, stage.clientHeight - KEEP);
      canvas.style.transform = 'translate(' + tx + 'px,' + ty + 'px) scale(' + scale + ')';
      if (opts.autoHeight) stage.style.touchAction = h * scale + 2 * pad > stage.clientHeight + 1 ? 'none' : 'pan-y';
    }
    function measure() {
      const sw = stage.clientWidth - 2 * pad;
      if (opts.autoHeight) {
        const { target, max } = opts.autoHeight;
        const s = Math.min(opts.maxStart, Math.max(READABLE, Math.min(sw / w, (target - 2 * pad) / h)));
        // On a touch screen, leave room beside the graph for the finger that scrolls the page.
        const room = window.matchMedia('(pointer: coarse)').matches ? 0.75 * window.innerHeight : max;
        stage.style.height = Math.floor(Math.min(max, room, Math.ceil(h * s + 2 * pad))) + 'px';
      }
      fitScale = Math.min(opts.maxStart, sw / w, (stage.clientHeight - padTop() - pad) / h);
      lastW = stage.clientWidth;
      lastH = stage.clientHeight;
    }
    function place(s) {
      scale = s;
      stage.scrollLeft = stage.scrollTop = 0;
      const top = padTop();
      tx = (stage.clientWidth - w * s) / 2;
      ty = Math.max(top, (stage.clientHeight - h * s) / 2);
      apply();
    }
    function reset() {
      if (!stage.clientWidth) return;
      moved = false;
      measure();
      place(Math.min(opts.maxStart, Math.max(READABLE, fitScale)));
    }
    function fit() { moved = true; place(fitScale); }
    function zoomAt(factor, cx, cy) {
      const next = clamp(scale * factor, Math.min(READABLE, fitScale), MAX);
      tx = cx - next / scale * (cx - tx);
      ty = cy - next / scale * (cy - ty);
      scale = next;
      moved = true;
      apply();
    }
    const zoom = factor => zoomAt(factor, stage.clientWidth / 2, stage.clientHeight / 2);
    function centre(box, s) {
      scale = s;
      tx = stage.clientWidth / 2 - (box.x + box.width / 2) * s;
      ty = stage.clientHeight / 2 - (box.y + box.height / 2) * s;
      moved = true;
      apply();
    }
    /** Bring the elements into view if any is outside it: all of them if readable, else the first. */
    function reveal(els) {
      if (!els.length) return;
      const boxes = els.map(el => el.getBBox());
      const x = Math.min(...boxes.map(b => b.x)), y = Math.min(...boxes.map(b => b.y));
      const box = { x, y, width: Math.max(...boxes.map(b => b.x + b.width)) - x, height: Math.max(...boxes.map(b => b.y + b.height)) - y };
      if (tx + x * scale >= 0 && ty + y * scale >= 0 && tx + (x + box.width) * scale <= stage.clientWidth &&
        ty + (y + box.height) * scale <= stage.clientHeight) return;
      const all = Math.min((stage.clientWidth - 2 * pad) / box.width, (stage.clientHeight - 2 * pad) / box.height);
      if (all >= READABLE) centre(box, Math.min(all, Math.max(scale, READABLE)));
      else centre(boxes[0], Math.max(scale, READABLE));
    }

    // One pointer drags, two pinch. A drag may start on a node, and then does not open it.
    const pts = new Map();
    let start = null, dragged = false;
    const gesture = () => {
      const [a, b = a] = [...pts.values()];
      return { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2, d: Math.hypot(a.x - b.x, a.y - b.y) };
    };
    stage.addEventListener('pointerdown', e => {
      if (!pts.size) dragged = false;
      if (e.button || pts.size > 1 || (opts.ignore && e.target.closest(opts.ignore))) return;
      pts.set(e.pointerId, { x: e.clientX, y: e.clientY });
      start = { x: e.clientX, y: e.clientY };
    });
    window.addEventListener('pointermove', e => {
      if (!pts.has(e.pointerId)) return;
      if (!dragged && pts.size === 1 && Math.hypot(e.clientX - start.x, e.clientY - start.y) < SLOP) return;
      dragged = moved = true;
      stage.classList.add('panning');
      const from = gesture();
      pts.set(e.pointerId, { x: e.clientX, y: e.clientY });
      const to = gesture();
      tx += to.x - from.x;
      // A vertical swipe that scrolls the page must not also nudge the graph.
      if (pts.size > 1 || e.pointerType !== 'touch' || stage.style.touchAction !== 'pan-y') ty += to.y - from.y;
      if (pts.size > 1 && from.d && to.d) {
        const r = stage.getBoundingClientRect();
        zoomAt(to.d / from.d, to.x - r.left, to.y - r.top);
      } else apply();
    });
    for (const type of ['pointerup', 'pointercancel']) window.addEventListener(type, e => {
      pts.delete(e.pointerId);
      if (!pts.size) stage.classList.remove('panning');
    });
    stage.addEventListener('click', e => {
      if (dragged) { e.preventDefault(); e.stopPropagation(); }
      dragged = false;
    }, true);
    // The page must neither scroll nor zoom during a pinch on the graph.
    stage.addEventListener('touchmove', e => { if (e.touches.length > 1 && e.cancelable) e.preventDefault(); }, { passive: false });
    if (opts.wheel) stage.addEventListener('wheel', e => {
      e.preventDefault();
      const r = stage.getBoundingClientRect();
      zoomAt(e.deltaY < 0 ? 1.14 : 1 / 1.14, e.clientX - r.left, e.clientY - r.top);
    }, { passive: false });

    reset();
    // Rotating the phone or resizing the window refits an untouched graph and keeps a moved one centred.
    new ResizeObserver(() => {
      const dw = stage.clientWidth - lastW, dh = stage.clientHeight - lastH;
      if (!stage.clientWidth || (!dw && (!dh || opts.autoHeight))) return;
      if (!moved) return reset();
      const oldH = lastH;
      measure();
      tx += dw / 2;
      ty += (stage.clientHeight - oldH) / 2;
      apply();
    }).observe(stage);
    return { reset, fit, zoom, centre, reveal };
  }`
