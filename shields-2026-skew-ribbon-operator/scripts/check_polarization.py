r"""Paper section `sec:operators` (A cubic identity on the proper interval).

Check the averaging and polarization in `lem:cubic` and `eq:mixed` in a
free associative algebra.  SymPy's noncommuting symbols distinguish the
orders of the multipliers and the operators they act on.
"""

from sympy import expand, symbols


def main():
    s, p, q, mf, ms, mp, mq = symbols('S P Q M_f M_Sf M_Pf M_Qf', commutative=False)

    def derivative(c, mc, m_turn):
        return mc*c + c*m_turn - c*mf*c

    def paired_average(a, ma):
        return (derivative(s+a, ms+ma, ms-ma) + derivative(s-a, ms-ma, ms+ma)) / 2

    def quadratic(a, ma):
        return ma*a - a*ma - a*mf*a

    for a, ma in ((p, mp), (q, mq)):
        assert expand(paired_average(a, ma) - derivative(s, ms, ms) - quadratic(a, ma)) == 0

    # Apply the operator below to g: M_{Bf} Z g is (Zg)(Bf), and
    # Z M_{Bf} g is Z(g Bf).  Keep all six placements separate.
    b, z, mb, mz = p-q, p+q, mp-mq, mp+mq
    mixed = mz*b + mb*z - z*(mf*b + mb) - b*(mf*z + mz)
    assert expand(mixed) != 0
    assert expand(mixed - 2*(quadratic(p, mp) - quadratic(q, mq))) == 0
    print('PASS: paired averages and six mixed terms in the free associative algebra')


if __name__ == '__main__':
    main()
