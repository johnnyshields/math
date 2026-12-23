r"""Paper section `app:alternative` (An alternative geometric realization of the scalar).

`eq:modified-cap-table`, ordinary row `00`, and the proof of `prop:alternative-scalar`.  On sampled
`g`-periodic sources with a cap profile (the height differences of `eq:cap-height-pole` solved for
the active indices `sigma`, `tau`) and the ordinary Boolean state (`sigma` not a return row,
`tau` not a lower return column, `sigma` a return column only if a cap column, `tau` a lower return
row only if a cap row), with the first window `E` (rows `{r} + rows <= m`, `r = a + sigma`, columns
`<= m`) and the last window `F` (rows and columns shifted down by `q`, the extra column `tau`),
asserted on every instance:

  1. the zero-free cores of `E` and `F` coincide (`A \ C` and `C \ A`);
  2. the core has the height data of a connected diagram of span `m`;
  3. `r` and `t = tau` are shared units or core entries of both windows, and `r + q` is a row of the
     source (the cap row at `sigma`), `tau` a column of the source;
  4. the directional domain `Z_E \ Z_F in (0, r)`, `Z_F \ Z_E in (t, m)` holds if and only if the
     two end-pole filter conditions hold: every lower return row outside `I_-` lies above `tau`,
     and every upper return column outside `C_+` lies below `sigma`.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _source_common import sample  # noqa: E402


def main():
    rng = random.Random(11)
    n = nprof = nbool = ndom_true = ndom_false = 0
    while nbool < 400 and n < 400000:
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
        r, t = a + sg, ta
        if r in R or (t + q) in C:
            continue
        if (a + sg in C and M + sg not in C) or (t + q in R and t not in R):
            continue
        nbool += 1
        A = R_E = {r} | {x for x in R if x <= m}
        Cm = {y for y in C if y <= m}
        F = {x - q for x in R if x >= q}
        Cf = {t} | {y - q for y in C if y >= q}
        assert A - Cm == F - Cf and Cm - A == Cf - F, ('core', s, sg, ta)
        X0, Y0 = A - Cm, Cm - A
        assert len(X0) == len(Y0)
        assert all(1 <= x <= m for x in X0) and all(0 <= y <= m for y in Y0)
        for x in range(1, m + 1):
            assert sum(y >= x for y in Y0) + 1 <= sum(z >= x for z in X0), ('height', s, x)
        assert (r + q) in R and t in C and r in A and t in Cm and r in F and t in Cf and 0 <= t < r <= m
        ZE, ZF = A & Cm, F & Cf
        domain = (all(0 < z < r for z in ZE - ZF) and all(t < z < m for z in ZF - ZE))
        lowRows = {v for v in range(c + 1) if q + v in R}
        Iminus = {v for v in range(1, c + 1) if v in R}
        refCols = {v for v in range(c + 1) if a + v in C}
        Cplus = {v for v in range(c + 1) if M + v in C}
        filt = (all(t < v for v in lowRows - Iminus) and all(v < sg for v in refCols - Cplus))
        assert domain == filt, ('domain', s, sg, ta, domain, filt)
        if domain:
            ndom_true += 1
        else:
            ndom_false += 1
    print(f"sources {n}; with profile {nprof}; ordinary Boolean {nbool}; "
          f"filter holds {ndom_true}; filter fails {ndom_false}")
    assert nbool > 0
    print("PASS")


if __name__ == "__main__":
    main()
