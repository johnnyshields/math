r"""Paper section `app:alternative`, `eq:modified-cap-table` row `mixed 01`, and the proof of
`prop:alternative-scalar` in Boolean state `01`.

On sampled `g`-periodic sources with a cap profile and the state-`01` Boolean data (`sigma` not a
return row, `sigma` a return column only if a cap column, `tau` a lower return row `q + tau in X`
that is not a cap row `tau not in X`), with the first window `E` (rows `{r} + (X cap [1, m])`,
`r = a + sigma`, columns `Y cap [0, m]`) and the last window `F` (rows and columns shifted down by
`q`, the row `tau` deleted), asserted on every instance:

  1. the zero-free cores of `E` and `F` coincide;
  2. the core has the height data of a connected diagram of span `m`;
  3. `u = tau` is a row of neither window's unit set nor of the common core rows, `r` is a row of
     both windows, column `0` is a column of both windows, `0 <= u < r <= m`;
  4. `Z_E \ Z_F subset (u, r)` holds if and only if the two end-pole filter conditions of state
     `01` hold: every lower cap column outside the lower return columns lies at or above `tau`,
     and every upper return column outside `C_+` lies below `sigma`.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _source_common import sample  # noqa: E402


def main():
    rng = random.Random(31)
    n = nprof = nbool = ndom_true = ndom_false = 0
    stats = {'q_in_Y': 0, 'q_not_Y': 0, 'tau0': 0}
    while nbool < 400 and n < 900000:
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
        r, u = a + sg, ta
        # state 01: upper ordinary Boolean; tau a lower return row that is not a cap row
        if r in R or (a + sg in C and M + sg not in C):
            continue
        if not ((u + q) in R and u not in R):
            continue
        nbool += 1
        A = {r} | {x for x in R if x <= m}
        Cm = {y for y in C if y <= m}
        F = {x - q for x in R if x >= q} - {u}
        Cf = {y - q for y in C if y >= q}
        assert A - Cm == F - Cf and Cm - A == Cf - F, ('core', s, sg, ta)
        X0, Y0 = A - Cm, Cm - A
        assert len(X0) == len(Y0)
        assert all(1 <= x <= m for x in X0) and all(0 <= y <= m for y in Y0)
        for x in range(1, m + 1):
            assert sum(y >= x for y in Y0) + 1 <= sum(z >= x for z in X0), ('height', s, x)
        ZE, ZF = A & Cm, F & Cf
        assert 0 <= u < r <= m
        assert r in A and r in F and 0 in Cm
        assert u not in A and u not in F and u not in X0 and u not in ZE and u not in ZF
        if 0 in Cf:
            stats['q_in_Y'] += 1
        else:
            stats['q_not_Y'] += 1
        stats['tau0'] += (u == 0)
        domain = all(u < z < r for z in ZE - ZF)
        vcap = {v for v in range(c + 1) if v == 0 or (v in C)}
        lowCols = {v for v in range(c + 1) if q + v in C}
        refCols = {v for v in range(c + 1) if a + v in C}
        Cplus = {v for v in range(c + 1) if M + v in C}
        filt = (all(u <= v for v in vcap - lowCols) and all(v < sg for v in refCols - Cplus))
        assert domain == filt, ('domain', s, sg, ta, domain, filt)
        if domain:
            ndom_true += 1
        else:
            ndom_false += 1
    print(f"sources {n}; with profile {nprof}; state 01 {nbool}; filter holds {ndom_true}; "
          f"filter fails {ndom_false}; col 0 of F {stats}")
    assert nbool > 0
    print("PASS")


if __name__ == "__main__":
    main()
