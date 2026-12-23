"""Sanity check for lem:ribbon-fiber (sec:descent): the ribbon Schur class of a composition equals
the closure of the composition under factor reversal in the composition product, for all
compositions of weight at most 9.  Ribbon Schur functions are compared in the h-basis (the h_k are
algebraically independent)."""
from collections import defaultdict
from itertools import product

def comps(n):
    if n == 0:
        yield ()
        return
    for k in range(1, n + 1):
        for c in comps(n - k):
            yield (k,) + c

def ribbon_h(alpha):
    out = defaultdict(int)
    l = len(alpha)
    for mask in product([0, 1], repeat=l - 1):
        parts, cur, sign = [], alpha[0], 1
        for i, m in enumerate(mask):
            if m:
                cur += alpha[i + 1]
            else:
                parts.append(cur); cur = alpha[i + 1]; sign = -sign
        parts.append(cur)
        out[tuple(sorted(parts))] += sign
    return {k: v for k, v in out.items() if v}

def odot(a, b):
    return a[:-1] + (a[-1] + b[0],) + b[1:]

def power(e, k):
    r = e
    for _ in range(k - 1):
        r = odot(r, e)
    return r

def diamond(a, e):
    r = ()
    for ai in a:
        p = power(e, ai)
        r = p if not r else r + p
    return r

def decomps(beta):
    """All (alpha, eps) with alpha diamond eps == beta, as factor tuples are generated from the
    pair of the whole composition."""
    n = len(beta)
    w = sum(beta)
    res = []
    for ew in range(1, w + 1):
        if w % ew:
            continue
        for e in comps(ew):
            for a in comps(w // ew):
                if diamond(a, e) == beta:
                    res.append((a, e))
    return res

def reversals(beta):
    out = set()
    for a, e in decomps(beta):
        out.add(diamond(a, e[::-1]))
    return out

for n in range(1, 10):
    cl = defaultdict(set)
    for c in comps(n):
        cl[tuple(sorted(ribbon_h(c).items()))].add(c)
    for cls in cl.values():
        seen = set(); start = next(iter(cls))
        stack = [start]; seen.add(start)
        while stack:
            x = stack.pop()
            for y in reversals(x) | {x[::-1]}:
                if y not in seen:
                    seen.add(y); stack.append(y)
        # reversal closure must stay inside the class, and inside it must equal the class
        assert seen <= cls, (n, start)
        assert seen == cls, (n, start, sorted(cls - seen))
    print(n, "ok", len(cl), "classes")
print("ALL PASS")
