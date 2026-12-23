r"""Paper section `app:aligned`, eq:positive-section / eq:phi: the width-3 'o3' mark
E = [(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)], w=3, v=(-2,2), phases (2,2), q=4.
Row-X comparison (X a row of R cells): s_{X o E} = Phi(h_R)/A^(R-1), so FullImageData holds with P = h_R, L = A^(R-1)
(A = s_W in h_1..h_3).  Test the h- and e-coordinate calibration of this mark."""
import random
from fractions import Fraction as Fr
from check_row_probe_caps import legal_marks, probe, is_skew, connected
import check_positive_section as ps

E = frozenset([(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)])
ms = [m for m in legal_marks(E) if m[0] == 3 and m[1] == (-2, 2)]
print('marks', ms)
w, v, ph = ms[0]
assert ph == (2, 2)
print('probes connected skew', [is_skew(probe(E, v, j)) and connected(probe(E, v, j)) for j in (1, 2, 3)])
cnt = {'h': 0, 'e': 0, 'neither': 0, 'degenerate': 0}
for seed in range(1, 40):
    phi = ps.run(E, w, v, ph[0], seed)
    if phi is None:
        continue
    cnt[ps.classify(phi, seed)] += 1
print('o3 calibration', cnt)
