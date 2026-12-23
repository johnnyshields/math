r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Beta lists of the row probes Row_j o_omega E at a legal positive mark (prop:noncell-realization,
positive case; eq:coding, eq:caps).  For a legal ordinary-(a) mark of period q, width w and phases
(s, t), the probe is the union of the translates E + k v, k < j, and its lists are read from the
lists (XE, YE) of E by

  X_F = {j q + s}  U  {y + k q : k < j, y in XE, y mod q != s, (y <= q or k = j - 1)},
  Y_F = {t}        U  {z + k q : k < j, z in YE, z mod q != t,
                       (z = 0 and k = 0) or (1 <= z <= q) or (z > q and k = j - 1)}.

Asserted on every legal ordinary-(a) positive mark of a random census, j = 1..4, with the phases
computed from the diagram.  Also asserted: the same lists equal the union of translates minus the
cross-copy common betas (the union rule of check_positive_probe_structure.py, claim (L)), on every
legal mark whose phases coincide, where the cancelled set is exactly the interior slots
{i q + tau : 1 <= i < j}.  (The coincident marks of the census are h-type and ordinary-(a); the
coincident e-type marks are case (b).)
"""
import random
from check_row_probe_caps import (legal_marks, probe, is_skew, connected, random_skew, content,
                                  betas)


def case_of(E, W, v):
    """The attachment case (a)-(d) of the mark (W, v) on E, by the definitions LowerH ... UpperV."""
    up = {(x[0] + v[0], x[1] + v[1]) for x in W}
    O = set(E) - set(W) - up
    if not O:
        return None
    lo = min(content(x) for x in O)
    hi = max(content(x) for x in O)
    lowH = any(content(x) == lo and (x[0], x[1] - 1) in W for x in O)
    lowV = any(content(x) == lo and (x[0] + 1, x[1]) in W for x in O)
    upH = any(content(x) == hi and (x[0], x[1] + 1) in up for x in O)
    upV = any(content(x) == hi and (x[0] - 1, x[1]) in up for x in O)
    if lowH and upH:
        return 'a'
    if lowV and upV:
        return 'b'
    if lowH and upV:
        return 'c'
    if lowV and upH:
        return 'd'
    return None


def predicted(XE, YE, q, s, t, j):
    X = {j * q + s}
    for k in range(j):
        for y in XE:
            if y % q != s and (y <= q or k == j - 1):
                X.add(y + k * q)
    Y = {t}
    for k in range(j):
        for z in YE:
            if z % q != t and ((z == 0 and k == 0) or (1 <= z <= q) or (z > q and k == j - 1)):
                Y.add(z + k * q)
    return X, Y


def union_rule(XE, YE, q, j):
    ux = {x + k * q for k in range(j) for x in XE}
    uz = {x + k * q for k in range(j) for x in YE}
    common = {x for x in ux & uz
              if any(x - k * q in XE and x - k2 * q in YE
                     for k in range(j) for k2 in range(j) if k != k2)
              and not any(x - k * q in XE and x - k * q in YE for k in range(j))}
    return ux - common, uz - common, common


def main(marks=60, coinc=10):
    rng = random.Random(17)
    seen = set()
    stats = {'a': 0, 'b': 0, 'c': 0, 'd': 0, 'coinc': 0, 'union_rule': 0, 'eh': {}}
    bad_other = 0
    tries = 0
    while (stats['a'] < marks or stats['coinc'] < coinc) and tries < 400000:
        tries += 1
        E = random_skew(rng, rng.randint(2, 4))
        if E in seen or not is_skew(E) or not connected(E) or not 2 <= len(E) <= 10:
            continue
        seen.add(E)
        rows = len({x[0] for x in E})
        XE, YE = betas(E)
        for w, v, ph in legal_marks(E):
            if ph is None or w == 0:
                continue
            q = max(map(content, E)) - min(map(content, E)) + 1 - w
            if q < 2:
                continue
            lo = min(map(content, E))
            # recover the lower copy: legal_marks does not return it; rebuild it from the phases
            # by searching the unique legal W with this (w, v)
            cand = []
            band = sorted(x for x in E if content(x) <= lo + w - 1)
            sw = min((x for x in E if content(x) == lo))
            for mask in range(1, 1 << len(band)):
                Wc = {band[k] for k in range(len(band)) if mask >> k & 1}
                if sw not in Wc or len({content(x) for x in Wc}) != w:
                    continue
                if {(x[0] + v[0], x[1] + v[1]) for x in Wc} <= set(E) and connected(Wc):
                    cand.append(Wc)
            cs = {case_of(E, Wc, v) for Wc in cand}
            cs.discard(None)
            if len(cs) != 1:
                continue
            case = cs.pop()
            if not all(is_skew(probe(E, v, j)) and connected(probe(E, v, j)) for j in (1, 2, 3, 4)):
                continue
            stats[case] += 1
            if case != 'a':
                continue
            s, t = ph
            for j in (1, 2, 3, 4):
                X, Z = betas(probe(E, v, j))
                PX, PY = predicted(set(XE), set(YE), q, s, t, j)
                assert set(X) == PX and set(Z) == PY, (sorted(E), w, v, ph, j, X, Z, PX, PY)
            if s == t:
                stats['coinc'] += 1
                typ = 'h' if v[0] == 2 - rows else 'e' if v[0] == 1 - rows else '?'
                for j in (2, 3):
                    X, Z = betas(probe(E, v, j))
                    ux, uz, common = union_rule(set(XE), set(YE), q, j)
                    assert set(X) == ux and set(Z) == uz, (sorted(E), w, v, ph, j)
                    # beyond the slots (j' q + tau, j' < j) the cancelled set
                    extra = {x for x in common if x % q != s}
                    assert common == {i * q + s for i in range(1, j)}, (sorted(E), w, v, ph, j, common)
                    d = stats['eh'].setdefault(typ, [0, 0])
                    d[0] += 1
                    d[1] += bool(extra)
                stats['union_rule'] += 1
    print('marks by case', {k: stats[k] for k in 'abcd'}, 'coincident (a)', stats['coinc'],
          'union rule checked', stats['union_rule'], 'cancellation by type [marks, with non-slot cancellation]', stats['eh'])
    assert stats['a'] >= 20 and stats['coinc'] >= 5
    print('PASS: probe lists = native-slot union formula at every ordinary-(a) positive mark')


if __name__ == '__main__':
    main()
