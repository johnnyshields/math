"""Re-derivation of the tie-break and indexing claims for the LGV involution.

Loads the model of `scripts/verify_appB_lgv_paths.py` verbatim (import, not copy)
and re-runs the involutivity question for several selection rules:

  full4     minimal height, minimal path index, minimal abscissa, minimal partner
  drop_x    minimal height, minimal path index, minimal partner   (script's naive rule)
  drop_u    minimal height, minimal abscissa, minimal path index, minimal partner
  max_v     minimal height, minimal path index, minimal abscissa, MAXIMAL partner
  max_x     minimal height, minimal path index, MAXIMAL abscissa, minimal partner
  drop_i    minimal path index, minimal height, minimal abscissa, minimal partner

and, separately, the same full4 rule applied to families indexed by SINK
rather than by source.

Also checks, for the pure-h model (a = 0), that "some pair shares a lattice
point" agrees with "some pair's interval condition holds at a height i < b",
which is the notion `EdreiClass.crossSet` implements.
"""

import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_appB_lgv_paths as V  # noqa: E402


# --------------------------------------------------------------------------
# selection rules.  Each returns (i, u, v) or None; the abscissa is internal.
# --------------------------------------------------------------------------


def crossings_at(fam, b, a, i):
    """All (u, x, v) with u < v sharing the abscissa x at height i."""
    out = []
    m = len(fam)
    for u in range(m):
        lu, ru = V.occupied(fam[u], b, a, i)
        for v in range(u + 1, m):
            lv, rv = V.occupied(fam[v], b, a, i)
            lo, hi = max(lu, lv), min(ru, rv)
            for x in range(lo, hi + 1):
                out.append((u, x, v))
    return out


def sel_full4(fam, b, a):
    for i in range(b + a + 1):
        cs = crossings_at(fam, b, a, i)
        if cs:
            u, x, v = min(cs)
            return (i, u, v)
    return None


def sel_drop_x(fam, b, a):
    for i in range(b + a + 1):
        cs = crossings_at(fam, b, a, i)
        if cs:
            u, x, v = min(cs, key=lambda t: (t[0], t[2]))
            return (i, u, v)
    return None


def sel_drop_u(fam, b, a):
    for i in range(b + a + 1):
        cs = crossings_at(fam, b, a, i)
        if cs:
            u, x, v = min(cs, key=lambda t: (t[1], t[0], t[2]))
            return (i, u, v)
    return None


def sel_max_v(fam, b, a):
    for i in range(b + a + 1):
        cs = crossings_at(fam, b, a, i)
        if cs:
            u, x, v = min(cs, key=lambda t: (t[0], t[1], -t[2]))
            return (i, u, v)
    return None


def sel_max_x(fam, b, a):
    for i in range(b + a + 1):
        cs = crossings_at(fam, b, a, i)
        if cs:
            u, x, v = min(cs, key=lambda t: (t[0], -t[1], t[2]))
            return (i, u, v)
    return None


def sel_drop_i(fam, b, a):
    """Least path index first, then least height."""
    best = None
    for i in range(b + a + 1):
        for (u, x, v) in crossings_at(fam, b, a, i):
            key = (u, i, x, v)
            if best is None or key < best:
                best = key
    if best is None:
        return None
    u, i, x, v = best
    return (i, u, v)


RULES = {
    "full4": sel_full4,
    "drop_x": sel_drop_x,
    "drop_u": sel_drop_u,
    "max_v": sel_max_v,
    "max_x": sel_max_x,
    "drop_i": sel_drop_i,
}


# --------------------------------------------------------------------------
# the involution, source-indexed and sink-indexed
# --------------------------------------------------------------------------


def apply_source(rule, tau, fam, b, a):
    """Source-indexed: swap the tails of slots u, v; compose tau with (u v)."""
    cr = rule(fam, b, a)
    if cr is None:
        return None
    i, u, v = cr
    tau2 = list(tau)
    tau2[u], tau2[v] = tau[v], tau[u]
    return tuple(tau2), V.swap_tails(fam, i, u, v, b)


def apply_sink(rule, sig, fam, b, a):
    """Sink-indexed: slot u holds the path that ENDS at C[u], starting at S[sig[u]].

    Swapping the tails of slots u and v makes slot u end at C[v], so the two
    entries are exchanged to restore the sink indexing -- that exchange is what
    moves the prefixes."""
    cr = rule(fam, b, a)
    if cr is None:
        return None
    i, u, v = cr
    swapped = V.swap_tails(fam, i, u, v, b)
    out = list(swapped)
    out[u], out[v] = swapped[v], swapped[u]
    sig2 = list(sig)
    sig2[u], sig2[v] = sig[v], sig[u]
    return tuple(sig2), tuple(out)


def to_sink_indexed(tau, fam):
    """Source-indexed (tau, fam) -> sink-indexed (sig, g) with g[tau[v]] = fam[v]."""
    m = len(fam)
    g = [None] * m
    for v in range(m):
        g[tau[v]] = fam[v]
    sig = [None] * m
    for v in range(m):
        sig[tau[v]] = v
    return tuple(sig), tuple(g)


# --------------------------------------------------------------------------
# the sweeps
# --------------------------------------------------------------------------


def families(m, b, a, maxpart):
    for lam in V.partitions_upto(m, maxpart):
        for mu in V.partitions_upto(m, maxpart):
            if not V.contains(lam, mu):
                continue
            for tau in itertools.permutations(range(m)):
                for fam in V.enum_families(lam, mu, m, b, a, tau):
                    yield lam, mu, tau, fam


def sweep(m, b, a, maxpart, label):
    print(f"\n=== m={m} b={b} a={a} maxpart={maxpart}  ({label}) ===")
    stats = {name: [0, 0, None] for name in RULES}   # tested, failures, witness
    sink = [0, 0, None]
    total = 0
    inter = 0
    for lam, mu, tau, fam in families(m, b, a, maxpart):
        total += 1
        if V.is_non_intersecting(fam, b, a):
            continue
        inter += 1
        for name, rule in RULES.items():
            img = apply_source(rule, tau, fam, b, a)
            if img is None:
                continue
            stats[name][0] += 1
            back = apply_source(rule, img[0], img[1], b, a)
            if back != (tau, fam):
                stats[name][1] += 1
                if stats[name][2] is None:
                    stats[name][2] = (lam, mu, tau, fam, rule(fam, b, a))
        sig, g = to_sink_indexed(tau, fam)
        img = apply_sink(sel_full4, sig, g, b, a)
        if img is not None:
            sink[0] += 1
            back = apply_sink(sel_full4, img[0], img[1], b, a)
            if back != (sig, g):
                sink[1] += 1
                if sink[2] is None:
                    sink[2] = (lam, mu, sig, g)
    print(f"  families: {total} total, {inter} intersecting")
    for name in RULES:
        t, f, w = stats[name]
        mark = "OK " if f == 0 else "FAIL"
        print(f"  {mark} {name:8s} {f:5d} / {t:5d} not involutive")
        if w is not None:
            print(f"        witness lam={w[0]} mu={w[1]} tau={w[2]} sel={w[4]}")
            for p in w[3]:
                print(f"          {p}")
    mark = "OK " if sink[1] == 0 else "FAIL"
    print(f"  {mark} sink-indexed full4  {sink[1]:5d} / {sink[0]:5d} not involutive")
    if sink[2] is not None:
        print(f"        witness lam={sink[2][0]} mu={sink[2][1]} sig={sink[2][2]}")
        for p in sink[2][3]:
            print(f"          {p}")
    return total, inter


def check_crossset_matches(m, b, maxpart):
    """Pure-h model: `is_non_intersecting` (which also tests the point level b)
    against the interval condition at heights i < b that Lean's `crossSet` uses."""
    bad = 0
    n = 0
    for lam, mu, tau, fam in families(m, b, 0, maxpart):
        n += 1
        lean = any(
            fam[u][i] <= fam[v][i + 1] and fam[v][i] <= fam[u][i + 1]
            for u in range(m) for v in range(u + 1, m) for i in range(b)
        )
        script = not V.is_non_intersecting(fam, b, 0)
        if lean != script:
            bad += 1
    print(f"\ncrossSet vs is_non_intersecting, m={m} b={b}: {bad} disagreements in {n} families")
    return bad


def main():
    # the pure-h model -- the geometry the even alphabet runs on
    sweep(3, 2, 0, 2, "pure h, the case the Lean module formalizes")
    sweep(3, 3, 0, 2, "pure h, three heights")
    sweep(4, 2, 0, 2, "pure h, four paths")
    # the script's own box for check (4)
    sweep(3, 1, 2, 2, "mixed, the box of check4_threefold's second call")
    sweep(2, 2, 0, 3, "pure h, two paths")

    check_crossset_matches(3, 2, 2)
    check_crossset_matches(3, 3, 2)
    check_crossset_matches(2, 2, 3)


def check_154_of_1808():
    """Locate the denominator of the '154 of 1808' claim: count the intersecting families
    check (4) (`check45`) actually tests, and the sink-indexed failures in each of its boxes."""
    print("\nsource-vs-sink indexing, over check (4)'s own two boxes")
    total = sink_fail = 0
    for (m, b, a, maxpart, label) in [
        (2, 2, 2, 3, "check45 first call"),
        (3, 1, 2, 2, "check45 second call"),
    ]:
        n = f = 0
        for lam, mu, tau, fam in families(m, b, a, maxpart):
            if V.is_non_intersecting(fam, b, a):
                continue
            n += 1
            sig, g = to_sink_indexed(tau, fam)
            img = apply_sink(sel_full4, sig, g, b, a)
            if img is None:
                continue
            if apply_sink(sel_full4, img[0], img[1], b, a) != (sig, g):
                f += 1
        print("    m=%d b=%d a=%d maxpart=%d: %4d intersecting, %3d sink-indexed failures  (%s)"
              % (m, b, a, maxpart, n, f, label))
        total += n
        sink_fail += f
    print("    TOTAL: %d intersecting families, %d sink-indexed failures" % (total, sink_fail))
    assert (total, sink_fail) == (1808, 154), (total, sink_fail)
    print("    reproduces the recorded 154 of 1808 exactly; all failures are in the m = 3 box,")
    print("    so the effect needs m >= 3 and is invisible to any two-path search.")


def check_threefold_needs_abscissa():
    """The configuration on which the three-fold rule fails to be an involution and the
    four-fold rule does not.  Three paths over one h-level sweeping [0,5], [6,7], [3,8]:
    only (u,v) and (w,v) meet, so the three-fold rule swaps the tails of u and v, which
    widens u's sweep to [0,8] and hands u the nearer partner w on the way back."""
    print("\nwhy the four-fold rule is used even though the box search does not force it")
    b, a = 1, 0
    fam = ((0, 5), (6, 7), (3, 8))
    verdicts = {}
    for name, rule in [("three-fold (no abscissa)", sel_drop_x), ("four-fold", sel_full4)]:
        sel = rule(fam, b, a)
        i, u, v = sel
        fam2 = V.swap_tails(fam, i, u, v, b)
        sel2 = rule(fam2, b, a)
        fam3 = V.swap_tails(fam2, sel2[0], sel2[1], sel2[2], b)
        ok = fam3 == fam and sel2 == sel
        verdicts[name] = ok
        print("    %-24s %s -> %s -> %s   involutive: %s" % (name, fam, fam2, fam3, ok))
    assert verdicts["three-fold (no abscissa)"] is False
    assert verdicts["four-fold"] is True
    print("    These sources are not decreasing, so the configuration never arises with")
    print("    Jacobi-Trudi endpoints -- which is why the box search above misses it.  But")
    print("    sum_famWeight_eq_sum_nonIntersecting is proved for ARBITRARY endpoints, where")
    print("    it does arise, so the abscissa selector is needed for the proof as stated.")


if __name__ == "__main__":
    main()
    check_154_of_1808()
    check_threefold_needs_abscissa()
    print("\nALL PASS")
