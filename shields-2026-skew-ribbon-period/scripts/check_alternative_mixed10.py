r"""Paper section `app:alternative`, `eq:modified-cap-table` row `mixed 10`, and the proof of
`prop:alternative-scalar` in Boolean state `10`.

On sampled `g`-periodic sources with a cap profile and the state-`10` Boolean data (`sigma` a return
column `a + sigma in Y` that is not a cap column `a + q + sigma not in Y`, `tau` a lower return row
only if a cap row), with the first window `E` (rows `X cap [1, m]`, columns `(Y cap [0, m])` minus
`v = a + sigma`) and the last window `F` (rows and columns shifted down by `q`, the extra column
`tau`), asserted on every instance:

  1. the zero-free cores of `E` and `F` coincide;
  2. the core has the height data of a connected diagram of span `m`, so `m` is a core row;
  3. `v` is a common core row (`v in X`, `v + q in X`) or absent from all lists; `t = tau < v <= m`,
     `t` a column of `E` and `F`; `v` is a column of neither `E` nor `F`;
  4. `Z_F \ Z_E subset (t, v)` holds if and only if the two end-pole filter conditions hold: every
     lower return row outside `I_-` lies above `tau`, and every upper cap row outside the upper
     return rows lies at or below `sigma`.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _source_common import sample  # noqa: E402


def main():
    rng = random.Random(23)
    n = nprof = nbool = ndom_true = ndom_false = ncore = nabs = 0
    while nbool < 400 and n < 600000:
        n += 1
        s = sample(rng, want_pins=False, period=None)
        X, Y, N, c, q, a, m = (s[k] for k in ('X', 'Y', 'N', 'c', 'q', 'a', 'm'))
        R, C = set(X), set(Y)
        M = a + q

        def h(u):
            return sum(x > u for x in R) - sum(y > u for y in C)

        sigs = [sg for sg in range(c + 1)
                if all(h(M + u) - h(a + u) == -(1 if sg <= u else 0) for u in range(-1, c + 1))]
        taus = [ta for ta in range(c + 1)
                if all(h(u) - h(q + u) == -(1 if u < ta else 0) for u in range(-1, c + 1))]
        if not sigs or not taus:
            continue
        nprof += 1
        sg, ta = sigs[0], taus[0]
        v, t = a + sg, ta
        # state 10: sigma a return column, not a cap column; tau a lower return row only if a cap row
        if not (v in C and (M + sg) not in C):
            continue
        if (t + q) in R and not (t in R and t >= 1):
            continue
        nbool += 1
        A = {x for x in R if x <= m}
        Cm = {y for y in C if y <= m} - {v}
        F = {x - q for x in R if x >= q}
        Cf = {t} | {y - q for y in C if y >= q}
        assert A - Cm == F - Cf and Cm - A == Cf - F, ('core', s, sg, ta)
        X0, Y0 = A - Cm, Cm - A
        assert len(X0) == len(Y0)
        assert all(1 <= x <= m for x in X0) and all(0 <= y <= m for y in Y0)
        for x in range(1, m + 1):
            assert sum(y >= x for y in Y0) + 1 <= sum(z >= x for z in X0), ('height', s, x)
        assert m in X0
        assert 0 <= t < v <= m and t in Cm and t in Cf and m in A and m in F
        assert v not in Cm and v not in Cf
        assert (v in R) == ((v + q) in R)
        if v in R:
            assert v in X0 and v in F - Cf
            ncore += 1
        else:
            assert v not in A and v not in F and v not in Cm and v not in Cf
            nabs += 1
        ZE, ZF = A & Cm, F & Cf
        assert v not in ZE and v not in ZF
        domain = all(t < z < v for z in ZF - ZE)
        upCap = {u for u in range(c + 1) if N - c + u in R}
        upRet = {u for u in range(c + 1) if a + u in R}
        lowRows = {u for u in range(c + 1) if q + u in R}
        Iminus = {u for u in range(1, c + 1) if u in R}
        filt = (all(t < u for u in lowRows - Iminus) and all(u <= sg for u in upCap - upRet))
        assert domain == filt, ('domain', s, sg, ta, domain, filt)
        if domain:
            ndom_true += 1
        else:
            ndom_false += 1
    print(f"sources {n}; with profile {nprof}; state 10 {nbool} (v core row {ncore}, v absent {nabs}); "
          f"filter holds {ndom_true}; filter fails {ndom_false}")
    assert nbool > 0 and ncore > 0 and nabs > 0
    print("PASS")


if __name__ == "__main__":
    main()
