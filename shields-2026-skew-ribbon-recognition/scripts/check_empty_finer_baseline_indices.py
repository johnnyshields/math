"""Index data of the baseline hypotheses at an empty finer (ph:empty-chart, ph:ordinary-baseline).

At an empty finer v = 0, so delta = v - w = -w < 0 for every original width 0 < w < r.  The
baseline hypotheses (without 0 < delta) require, at the phases s = t = 0:
  beta = s - delta + tau*r in [0, r), s != beta, Q + beta = (M + tau)*r + s, Q = M*r + delta,
and the support bound of the neutral numerator at the raised rows: for every M >= 3 and
2 <= M + j - k, the index (M + j - k)*r + delta + s is at least r + v = N_J.
"""
for r in range(2, 12):
    for w in range(1, r):
        v, s, delta = 0, 0, -w
        assert delta < 0
        for M in range(3, 9):
            Q = M * r + delta
            tau = 1 if s < delta else 0
            beta = s - delta + tau * r
            assert tau == 0 and beta == w and 0 <= beta < r and s != beta
            assert Q + beta == (M + tau) * r + s
            for c in range(2, M + M):
                assert c * r + delta + s >= r + v
print("ALL PASS")
