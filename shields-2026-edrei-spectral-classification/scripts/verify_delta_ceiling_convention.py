r"""Paper \S10 (`subsec:rational-setup`), the note after \eqref{eq:delta0}--\eqref{eq:delta1}.

The excess exponents are ceiling sums whose numerators can be negative, so the note fixes the
convention: the ceilings are taken over the integers.  Three separate claims sit there, and
they are not all equally strong.  This script separates them.

  (1) The numerator really can be negative on the staircase domain -- the printed witness
      a = 2, b = 0, k = 1, n = 1, j = 1 gives n - a - j + 1 = -1, with n >= k satisfied.
  (2) Each summand of \eqref{eq:delta0} is nonetheless nonnegative on n >= k: a summand is
      negative exactly when n <= b + j - 1, which with j <= k - b forces n < k.
  (3) The shift identity

          ceil((n-b-j+1)/(a-b)) = 1 + ceil((n-a-j+1)/(a-b)),

      which carries \eqref{eq:app-order-raw} to \eqref{eq:app-order-delta}, holds over the
      integers with no sign hypothesis on either numerator.
  (4) Replacing a negative numerator by 0 -- the clamping convention -- changes NOTHING on the
      staircase domain n >= k.  Every parameter tuple where clamping breaks (3) has n < k.
      So on the domain where the paper uses these exponents the convention is a convenience,
      not a change of value, and the manuscript's "the convention is not cosmetic ... fails
      once a negative numerator is replaced by 0" overstates what the domain supports.

Exhaustive integer sweep; exact arithmetic.
"""
from math import ceil


def ceil_div(x, r):
    """ceil(x / r) over the integers, r > 0, x of either sign."""
    return -((-x) // r)


print("(1) the printed witness: a=2, b=0, k=1, n=1, j=1")
a, b, k, n, j = 2, 0, 1, 1, 1
assert a > b and k > b and 1 <= j <= k - b, "witness must lie in the a>b, k>b branch"
assert n >= k, "witness must lie on the staircase domain"
num = n - a - j + 1
assert num == -1, num
print("    n - a - j + 1 = %d < 0, with n >= k and the summand present" % num)
print("    its ceiling is ceil(%d/%d) = %d" % (num, a - b, ceil_div(num, a - b)))

print("\n(2) every summand of delta_0 is nonnegative on n >= k")
neg = []
for a in range(1, 25):
    for b in range(0, a):                       # a > b
        for k in range(b + 1, 25):              # k > b
            for n in range(k, 60):              # staircase domain
                for j in range(1, k - b + 1):
                    if ceil_div(n - a - j + 1, a - b) < 0:
                        neg.append((a, b, k, n, j))
assert not neg, neg[:5]
print("    swept a<=24, b<a, b<k<=24, k<=n<60: no negative summand")

print("\n(3) the shift identity holds over Z, with no sign hypothesis")
checked = 0
for r in range(1, 30):
    for x in range(-200, 200):                  # x = n - a - j + 1, either sign
        assert ceil_div(x + r, r) == 1 + ceil_div(x, r), (r, x)
        checked += 1
print("    %d (r, x) pairs, x from -200 to 199: exact" % checked)

print("\n(4) clamping a negative numerator to 0 changes nothing on n >= k,")
print("    and every parameter tuple where it breaks the shift identity has n < k")
broken_on_domain, broken_off_domain = [], []
changed_value = []
for a in range(1, 20):
    for b in range(0, a):
        r = a - b
        for k in range(b + 1, 20):
            for n in range(0, 45):
                for j in range(1, k - b + 1):
                    lo = n - a - j + 1                       # delta_0 numerator
                    hi = n - b - j + 1                       # raw-form numerator
                    true_lo, true_hi = ceil_div(lo, r), ceil_div(hi, r)
                    clamp_lo = ceil_div(max(lo, 0), r)
                    clamp_hi = ceil_div(max(hi, 0), r)
                    if clamp_lo != true_lo and n >= k:
                        changed_value.append((a, b, k, n, j))
                    if clamp_hi != 1 + clamp_lo:
                        (broken_on_domain if n >= k else broken_off_domain).append(
                            (a, b, k, n, j))
assert not changed_value, changed_value[:5]
assert not broken_on_domain, broken_on_domain[:5]
assert broken_off_domain, "expected clamping to break the identity somewhere off the domain"
print("    on n >= k: clamping changes no summand value (0 cases) and breaks the shift in")
print("               0 cases")
print("    off n >= k: the shift breaks in %d cases, e.g. (a,b,k,n,j) = %s"
      % (len(broken_off_domain), broken_off_domain[0]))

print("\n(5) conclusion: over Z is the right convention because the shift identity needs no")
print("    sign hypothesis; but on the staircase domain n >= k the clamped and the integer")
print("    conventions agree, so the note must not claim the clamped one fails there.")

print("\nALL PASS")
