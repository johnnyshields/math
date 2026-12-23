r"""Paper section `app:aligned` (Aligned reconstruction before minimality).

Row count of the probe Row_j o E (eq:phi, prop:noncell-realization): for every legal mark (v, w) on
a connected skew E, the number of rows r_j of the probe satisfies r_j = r_1 - (j - 1) v_0, so the
increment r_{j+1} - r_j = -v_0 = r_2 - r_1 is constant for j = 1..5.  The probe is computed as the
union of the translates E + k v, k < j (the model used throughout the row-probe checks).
"""
import random
from check_row_probe_caps import legal_marks, probe, is_skew, connected, random_skew


def main(marks=40):
    rng = random.Random(5); seen = set(); n = 0; tries = 0; checked = 0
    ten = {(0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1)}
    cands = [ten]
    while n < marks and tries < 200000:
        tries += 1
        E = random_skew(rng, rng.randint(2, 4))
        if E in seen or not is_skew(E) or not connected(E) or not 2 <= len(E) <= 10:
            continue
        seen.add(E); cands.append(E); n += 1
    for E in cands:
        E = {tuple(x) for x in E}
        if not (is_skew(E) and connected(E)):
            continue
        for w, v, ph in legal_marks(E):
            ps = {j: probe(E, v, j) for j in range(1, 7)}
            if not all(is_skew(p) and connected(p) for p in ps.values()):
                continue
            r = {j: len({x[0] for x in ps[j]}) for j in ps}
            for j in range(1, 7):
                assert r[j] == r[1] - (j - 1) * v[0], (sorted(E), w, v, r)
            for j in range(1, 6):
                assert r[j + 1] - r[j] == r[2] - r[1] == -v[0], (sorted(E), w, v, r)
            checked += 1
    assert checked > 20, checked
    print("PASS check_positive_rows:", checked, "legal marks")


if __name__ == "__main__":
    main()
