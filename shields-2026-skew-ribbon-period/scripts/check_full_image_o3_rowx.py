r"""Paper section `app:aligned`, eq:phi / prop:full-image: for X a row of R cells, X o_v E equals the probe
Row_R o E (union of E + k v, k < R), so s_{X o E} = Phi(h_R)/A^(R-1) and P = h_R, L = A^(R-1) are full-image data."""
import check_positive_branch_marks as bm
from check_row_probe_caps import probe, normalize
E = frozenset([(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)])
v = (-2, 2)
for R in range(2, 6):
    X = {(0, j) for j in range(R)}
    G = bm.compose(X, E, v)
    assert normalize(G) == normalize(probe(E, v, R)), R
    union = set()
    for k in range(R):
        union |= {(a + k*v[0], b + k*v[1]) for a, b in E}
    assert normalize(union) == normalize(G), R
    print(R, len(G), 'ok')
