"""Check the index conventions of the links Z_i of a22repeat:actual-links.

For a connected skew profile (rows r_0..r_n, overlaps-minus-one g_0..g_{n-1}) we compute the full
beta lists xi, zeta, the proper flags (row xi_{j+1}, column zeta_j), and the interior blocks
(a cut between flags j-1 and j when xi_{j+1} < zeta_{j-1}).  Flag index increases as the physical position decreases, so in flag order the first block B_a is
the higher occurrence Y_{i+1} and the later block B_b is Y_i.  The link between them has the rows
xi_{j+1} over all flags j from the first of B_a to the last of B_b, except the row of the first flag
of B_b (the largest row of Y_i), and the columns zeta_j over the same flags except the column of the
last flag of B_a (the least column of Y_{i+1}).  Only genuine blocks (every flag has
zeta_j < xi_{j+1}) are used as occurrences.  The script tests, over all small profiles, whether that
pair of lists is a connected beta board.

Paper section: C.6, `a22repeat:actual-links` (the links of repeated occurrences).
"""
import itertools
import sys


def betas(r, g):
    n = len(g)
    zeta = [sum(r[k + 1] - g[k] for k in range(i, n)) for i in range(n + 1)]
    xi = [zeta[i] + r[i] for i in range(n + 1)]
    return xi, zeta


def valid(r, g):
    n = len(g)
    if any(x <= 0 for x in r):
        return False
    return all(0 <= g[j] < min(r[j], r[j + 1]) for j in range(n))


def blocks(xi, zeta):
    n = len(xi) - 1
    cuts = [i for i in range(1, n) if xi[i + 1] < zeta[i - 1]]
    label, c = [], 0
    for i in range(n):
        if i in cuts:
            c += 1
        label.append(c)
    out = {}
    for i, l in enumerate(label):
        out.setdefault(l, []).append(i)
    return [(v[0], v[-1]) for _, v in sorted(out.items())]


MINFLAGS = int(sys.argv[1]) if len(sys.argv) > 1 else 1


def main():
    tested = bad_ne = bad_conn = bad_span = 0
    example = None
    for n in range(2, 7):
        for r in itertools.product(range(1, 5), repeat=n + 1):
            for g in itertools.product(range(0, 4), repeat=n):
                if not valid(r, g):
                    continue
                xi, zeta = betas(r, g)
                bl = blocks(xi, zeta)
                gen = [all(zeta[j] < xi[j + 1] for j in range(x, y + 1)) and y - x + 1 >= MINFLAGS
                       for (x, y) in bl]
                for a in range(len(bl)):
                    if not gen[a]:
                        continue
                    for b in range(a + 1, len(bl)):
                        if not gen[b]:
                            continue
                        # flag order: block a is the higher-position occurrence Y_{i+1}, block b is Y_i
                        F, L = bl[a][0], bl[b][1]
                        rows = [xi[j + 1] for j in range(F, L + 1) if j != bl[b][0]]
                        cols = [zeta[j] for j in range(F, L + 1) if j != bl[a][1]]
                        tested += 1
                        ne = all(cols[i] < rows[i] for i in range(len(rows)))
                        cn = all(cols[i] <= rows[i + 1] for i in range(len(rows) - 1))
                        if not ne:
                            bad_ne += 1
                            example = example or ("ne", r, g, bl[a], bl[b])
                        if not cn:
                            bad_conn += 1
                            example = example or ("conn", r, g, bl[a], bl[b])
    print("tested", tested, "bad strict-nonempty", bad_ne, "bad connectivity", bad_conn)
    print("first failure", example)
    assert tested > 0, "no pair was tested"
    assert bad_ne == 0 and bad_conn == 0, example
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
