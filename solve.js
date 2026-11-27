// solve.js — a fast drop-in for makefun-diff 1.0.0.
//
// Returns, for one case's input { old, new }, exactly makefun-diff 1.0.0's
// patch as one JSON string. Implements the rule in RULES.txt directly:
//   - lines are cut after every \n (\r is part of its line); a last line
//     with no \n is a line too; equality is same code units incl. \n.
//   - the common prefix of lines is kept, then the common suffix of the
//     lines left; between them Myers's greedy search from the first lines,
//     keeping on each diagonal the path reaching furthest into the old
//     text, deletion winning ties, never past either text's end, no
//     edge-diagonal pruning, every snake followed fully; the first path
//     to reach both ends is the script.
//   - the patch is built per the same rule (header, hunks, 3 kept lines
//     of context, runs at most 6 kept lines apart share a hunk, `%`
//     after a no-newline final line, identical texts = header alone).
//
// Speed comes from structure, not from different decisions: lines are
// interned to integer ids (equality becomes an int compare), and the
// search keeps each round's furthest-x in a flat Int32Array, retaining
// every round's array so the exact script can be retraced with the
// same tie-break. No dependency, no I/O, no caching between cases.

const CONTEXT = 3;
const NONE = -2;

// Split a text into lines the way the rule says: cut after every \n;
// the remainder after the last \n is a line only when it is non-empty.
function tokenize(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const nl = text.indexOf('\n', start);
    if (nl === -1) break;
    lines.push(text.slice(start, nl + 1));
    start = nl + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

export function run(input) {
  const oldText = input.old;
  const newText = input.new;

  // --- tokenize + intern -------------------------------------------------
  // One shared map per case, so an id means the same line in both texts.
  const ids = new Map();
  let nextId = 0;
  const intern = (line) => {
    let id = ids.get(line);
    if (id === undefined) {
      id = nextId++;
      ids.set(line, id);
    }
    return id;
  };
  const oldLines = tokenize(oldText);
  const newLines = tokenize(newText);
  const a = new Int32Array(oldLines.length);
  const b = new Int32Array(newLines.length);
  for (let i = 0; i < oldLines.length; i++) a[i] = intern(oldLines[i]);
  for (let i = 0; i < newLines.length; i++) b[i] = intern(newLines[i]);

  const N = a.length;
  const M = b.length;

  // --- common prefix, then common suffix of the remainder ----------------
  let pre = 0;
  while (pre < N && pre < M && a[pre] === b[pre]) pre++;
  let suf = 0;
  while (suf < N - pre && suf < M - pre && a[N - 1 - suf] === b[M - 1 - suf]) suf++;

  const ai = pre;
  const ae = N - suf;
  const bi = pre;
  const be = M - suf;
  const n = ae - ai;
  const m = be - bi;

  // --- the edit script, as merged segments over the middle ----------------
  // Each segment: { kind: '=' | '-' | '+', len }.
  const segments = (n === 0 && m === 0) ? [] : myers(a, ai, n, b, bi, m);

  // --- build the patch ----------------------------------------------------
  return buildPatch(oldLines, newLines, pre, suf, segments);
}

// Myers forward search on the middle slices a[ai..ai+n), b[bi..bi+m).
// Returns the merged segment list (equal / deleted / inserted runs).
function myers(a, ai, n, b, bi, m) {
  // history[d] = Int32Array(2d+1) of furthest x per diagonal k, indexed
  // j = k + d; NONE where the diagonal was unreachable at that round.
  const history = [];
  // Round 0: the snake from (0, 0).
  {
    const v0 = new Int32Array(1);
    v0.fill(NONE);
    let x = 0;
    while (x < n && x < m && a[ai + x] === b[bi + x]) x++;
    v0[0] = x;
    history.push(v0);
    if (x >= n && x >= m) return [];
  }

  let D = -1;
  let kFinal = 0;
  outer: for (let d = 1; d <= n + m; d++) {
    const prev = history[d - 1];
    const cur = new Int32Array(2 * d + 1);
    cur.fill(NONE);
    for (let k = -d; k <= d; k += 2) {
      let x = NONE;
      // Deletion: from diagonal k-1, x advances by one.
      const jDel = k + d - 2;
      let byDel = NONE;
      if (jDel >= 0 && jDel < prev.length && prev[jDel] !== NONE) {
        const cand = prev[jDel] + 1;
        if (cand <= n) byDel = cand;
      }
      // Insertion: from diagonal k+1, x stays, y advances by one.
      const jIns = k + d;
      let byIns = NONE;
      if (jIns >= 0 && jIns < prev.length && prev[jIns] !== NONE) {
        const cand = prev[jIns];
        if (cand - k <= m) byIns = cand;
      }
      // Deletion wins ties (byDel >= byIns).
      if (byDel !== NONE && (byIns === NONE || byDel >= byIns)) x = byDel;
      else if (byIns !== NONE) x = byIns;
      else continue;
      // Follow the snake fully.
      let y = x - k;
      while (x < n && y < m && a[ai + x] === b[bi + y]) { x++; y++; }
      cur[k + d] = x;
      if (x >= n && y >= m) {
        D = d;
        kFinal = k;
        history.push(cur);
        break outer;
      }
    }
    history.push(cur);
  }
  if (D === -1) throw new Error('myers: no path found');

  // Trace back from (D, kFinal), recomputing each round's choice with
  // the same tie-break, and collect the segments in reverse.
  const rev = [];
  let k = kFinal;
  for (let d = D; d >= 1; d--) {
    const cur = history[d];
    const prev = history[d - 1];
    const x = cur[k + d];
    // Recompute which move reached (d, k).
    const jDel = k + d - 2;
    let byDel = NONE;
    if (jDel >= 0 && jDel < prev.length && prev[jDel] !== NONE) {
      const cand = prev[jDel] + 1;
      if (cand <= n) byDel = cand;
    }
    const jIns = k + d;
    let byIns = NONE;
    if (jIns >= 0 && jIns < prev.length && prev[jIns] !== NONE) {
      const cand = prev[jIns];
      if (cand - k <= m) byIns = cand;
    }
    let prevK;
    let xAfterEdit;
    let kind;
    if (byDel !== NONE && (byIns === NONE || byDel >= byIns)) {
      prevK = k - 1;
      xAfterEdit = byDel;
      kind = '-';
    } else {
      prevK = k + 1;
      xAfterEdit = byIns;
      kind = '+';
    }
    const snakeLen = x - xAfterEdit;
    if (snakeLen > 0) rev.push({ kind: '=', len: snakeLen });
    rev.push({ kind, len: 1 });
    k = prevK;
  }
  // The round-0 snake (the equal run before the first edit).
  const x0 = history[0][0];
  if (x0 > 0) rev.push({ kind: '=', len: x0 });

  rev.reverse();
  // Merge consecutive segments of the same kind.
  const merged = [];
  for (const s of rev) {
    const last = merged[merged.length - 1];
    if (last && last.kind === s.kind) last.len += s.len;
    else merged.push({ kind: s.kind, len: s.len });
  }
  return merged;
}

// Build the patch string from the full texts and the middle segments.
// pre/suf are the common-prefix/suffix lengths in lines; the segments
// cover the middle between them, and prefix/suffix lines are kept.
function buildPatch(oldLines, newLines, pre, suf, segments) {
  const N = oldLines.length;
  const M = newLines.length;

  // Walk the segments from the start of the middle, tracking the old
  // and new cursors, and collect the changes: maximal runs of non-kept
  // segments, each with its old/new start and lengths.

  const changes = []; // { oldStart, oldLen, newStart, newLen }
  let o = pre;
  let w = pre;
  let del = 0;
  let ins = 0;
  const flush = () => {
    if (del > 0 || ins > 0) {
      changes.push({ oldStart: o - del, oldLen: del, newStart: w - ins, newLen: ins });
      del = 0;
      ins = 0;
    }
  };
  for (const s of segments) {
    if (s.kind === '=') {
      flush();
      o += s.len;
      w += s.len;
    } else if (s.kind === '-') {
      del += s.len;
      o += s.len;
    } else {
      ins += s.len;
      w += s.len;
    }
  }
  flush();
  const deleted = changes.reduce((t, c) => t + c.oldLen, 0);
  const inserted = changes.reduce((t, c) => t + c.newLen, 0);

  // Group changes into hunks: two changes share a hunk when the kept
  // lines between them number at most 2*CONTEXT; each hunk shows up
  // to CONTEXT kept lines before its first and after its last change.
  const hunks = []; // { startOld, endOld, changes }
  for (const c of changes) {
    const start = Math.max(0, c.oldStart - CONTEXT);
    const end = Math.min(N, c.oldStart + c.oldLen + CONTEXT);
    if (hunks.length > 0) {
      const last = hunks[hunks.length - 1];
      // Kept lines between the last hunk's last change and this one,
      // less the CONTEXT already covered by the last hunk's tail.
      const gap = c.oldStart - last.endOld;
      if (gap <= CONTEXT) {
        last.endOld = end;
        last.changes.push(c);
        continue;
      }
    }
    hunks.push({ startOld: start, endOld: end, changes: [c] });
  }

  // Emit. Each element of `out` is one output line without its
  // trailing newline; the final join adds exactly one '\n' per line.
  // The hunk's old/new line counts come straight from its range:
  // ol is the old lines it covers, nl is ol plus the net delta of
  // its changes, so no second pass over the lines is needed.
  const out = [];
  out.push(`makefun-diff/1 old=${N} new=${M} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}`);
  for (const h of hunks) {
    // New start of the hunk: the old start shifted by the net delta
    // of every change fully before this hunk's first change. (A
    // pure-insertion change at the hunk's own start is IN the hunk,
    // not before it, so it must not be counted here.)
    let newStart = h.startOld;
    const firstIdx = changes.indexOf(h.changes[0]);
    for (let i = 0; i < firstIdx; i++) newStart += changes[i].newLen - changes[i].oldLen;
    const ol = h.endOld - h.startOld;
    let nl = ol;
    for (const c of h.changes) nl += c.newLen - c.oldLen;
    out.push(`@ ${h.startOld + 1} ${ol} ${newStart + 1} ${nl}`);
    // Walk the hunk's old lines; at each change emit its deletions
    // then its insertions; otherwise emit a kept line. Track both
    // cursors so the `%` rule can be decided by line index.
    let ci = 0;
    let oi = h.startOld;
    let wi = newStart;
    while (oi < h.endOld || ci < h.changes.length) {
      const c = h.changes[ci];
      if (c && oi === c.oldStart) {
        for (let i = 0; i < c.oldLen; i++) {
          const s = oldLines[oi + i];
          out.push('-' + (s.endsWith('\n') ? s.slice(0, -1) : s));
          if (oi + i === N - 1 && !s.endsWith('\n')) out.push('%');
        }
        for (let i = 0; i < c.newLen; i++) {
          const s = newLines[wi + i];
          out.push('+' + (s.endsWith('\n') ? s.slice(0, -1) : s));
          if (wi + i === M - 1 && !s.endsWith('\n')) out.push('%');
        }
        oi += c.oldLen;
        wi += c.newLen;
        ci++;
      } else {
        const s = oldLines[oi];
        out.push('=' + (s.endsWith('\n') ? s.slice(0, -1) : s));
        // A line that ends its text with no newline is written with
        // one and followed by a `%` line. Decided by line index.
        if ((oi === N - 1 || wi === M - 1) && !s.endsWith('\n')) out.push('%');
        oi++;
        wi++;
      }
    }
  }
  return out.join('\n') + '\n';
}
