"""Is every narrow upper mark of E = V o_mu J ordinary when the marked finer J is self-rotational?

`rt:self-inner`: "Suppose J = J*.  The half-turn fixing J takes W_omega to W_omega + d ... the two
attachments are of the same kind: every narrow upper is ordinary."
Enumerated: finers J (at most J_CELLS cells) with J equal to its half-turn up to translation, each
with its empty mark (v = 0) or its legal intersection marks of case (a) with width v > 0; connected
coarse V with span >= 3 and at most V_CELLS cells; E = V o_mu J by the gluing composition; and every
legal intersection mark omega of E with 0 < w < r, w != v (its period is span E - w).  The attachment
case of omega is tabulated (third argument `all`: every finer J, as a control); any (c) or (d) is printed."""
import sys

from _gluing_common import compose, empty_mark, intersection_mark, legal, normalize, rotate, span
from check_two_copy_flags import diagrams

J_CELLS = int(sys.argv[1]) if len(sys.argv) > 1 else 6
V_CELLS = int(sys.argv[2]) if len(sys.argv) > 2 else 4
ALL = sys.argv[3] if len(sys.argv) > 3 else 'symmetric'
tab = {}
mixed = []
n_E = 0
for J in diagrams(J_CELLS):
    if ALL != 'all' and normalize(rotate(J)) != normalize(J):
        continue
    marks = [empty_mark(J)]
    for cell in J:
        try:
            mk = intersection_mark(J, cell)
        except AssertionError:
            continue
        if mk.case == 'a' and legal(mk) and mk.lower:
            marks.append(mk)
    for mk in marks:
        r, v = mk.period, mk.width
        for V in diagrams(V_CELLS):
            if span(V) < 3:
                continue
            try:
                E = compose(V, mk)
            except AssertionError:
                continue
            n_E += 1
            for u in E:
                try:
                    om = intersection_mark(E, u)
                except AssertionError:
                    continue
                if not (0 < om.width < r) or om.width == v:
                    continue
                key = ("finer empty" if not mk.lower else "finer a", om.case)
                tab[key] = tab.get(key, 0) + 1
                if om.case in 'cd' and len(mixed) < 5:
                    mixed.append((sorted(J), (r, v), om.case, sorted(V), u, om.width))
print("compositions E examined:", n_E)
print("upper attachment case counts by (finer kind, upper case):", tab)
for m in mixed:
    print("MIXED upper:", m)
assert n_E > 0 and not mixed and all(k[1] in "ab" for k in tab), "a narrow upper over a self-rotational finer is mixed"
