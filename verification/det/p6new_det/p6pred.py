"""Thread predicates for the NEW rule P6 (30 Nov, from the Lean route ABWStepP6Res).

threads(H)      maximal threads: components of the degree-2 vertices that are paths; returns (ends, interior size)
old_pred(H)     re-implementation of runs/multicomp_det.py::has_parallel_or_loop (a loop thread, or ANY two threads
                with the same pair of ends) -- used only to cross-check the thread extraction against the original
new_pred(H)     the narrowed pre-emption: a loop thread (P5), or >= 2 threads of interior length EXACTLY 2 with the
                same ends (new P6).  Parallel threads of other lengths are no longer pre-empted (they go to P7)."""
import collections


def threads(H):
    deg = dict(H.degree()); seen = set(); out = []
    for v in H:
        if deg[v] != 2 or v in seen: continue
        comp = {v}; stack = [v]; seen.add(v)
        while stack:
            a = stack.pop()
            for b in H[a]:
                if deg[b] == 2 and b not in comp:
                    comp.add(b); seen.add(b); stack.append(b)
        ends = [b for a in comp for b in H[a] if b not in comp]
        if not ends: continue                      # a whole cycle component (does not occur in the local pictures)
        out.append((tuple(sorted(ends)), len(comp)))
    return out


def old_pred(H):
    cnt = collections.Counter()
    for ends, n in threads(H):
        if ends[0] == ends[1]: return True        # loop thread (its end has degree >= 3 automatically)
        cnt[ends] += 1
    return any(c >= 2 for c in cnt.values())


def new_pred(H):
    cnt = collections.Counter()
    for ends, n in threads(H):
        if ends[0] == ends[1]: return True        # P5: loop thread
        if n == 2: cnt[ends] += 1
    return any(c >= 2 for c in cnt.values())     # new P6: >= 2 threads of interior length exactly 2, same ends


def why_old(H):
    """which thread pairs made the OLD predicate fire (for reporting): list of (ends, sorted interior sizes)"""
    by = collections.defaultdict(list); loops = []
    for ends, n in threads(H):
        if ends[0] == ends[1]: loops.append((ends, n))
        else: by[ends].append(n)
    return loops, {e: sorted(v) for e, v in by.items() if len(v) >= 2}
