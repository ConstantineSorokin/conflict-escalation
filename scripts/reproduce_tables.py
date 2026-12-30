#!/usr/bin/env python3
"""Reproduce the numerical values reported in the paper outside the garbling path.

Companion to reproduce_figure1.py (which produces Figure 1 of main.tex, Figure O1
of online.tex, and the benchmark values along the garbling path).  This script
evaluates, from the formulas established in the paper, the values that the paper
reports as computed numerically, and prints the exact expressions next to the
values that have them, so that their rounding can be checked:

  * Table 1 (Proposition 3): peace, utilities, and aggregate welfare in the
    symmetric equilibrium for the baseline F0 = Beta(1/4, 2) on [0, 1];
  * Table 2 (Proposition 4(ii)): peace and utility for F(x) = x and F(x) = x^2;
  * Table 3 (Section 4.3): peace with no information and with full information
    for a benefit uniform on [0, B], B = 1, 2, 10;
  * Section 4.1 and Online Appendix OE: aggregate welfare under symmetric full
    information for a benefit uniform on [0, B], B = 1, 10;
  * Online Appendix OE: the upper bound on peace of Proposition OE.1 for a
    benefit uniform on [0, B], B = 1, 10, against full information; the move
    from Uniform[0, 1] to Uniform[0, 2]; and the
    example with negative values (Uniform[-1, 1] to Uniform[-2, 2]);
  * Remark OD.3: the boundary term and half the symmetric derivative for
    F uniform on [2, 3] and delta(x) = 6(x-2) - 24(x-2)^2 + 20(x-2)^3.

All quantities use the quantile formulas of the paper: with Q the quantile
function of the common posterior distribution F,

    Z(u)  = int_0^u Q(v) / (1 - v) dv                (planned exposure at rank u),
    q[F]  = int_0^1 2(1-u) exp(-Z(u)) du             (equation peace1),
    U[F]  = int_0^1 exp(-Z(u)) [2(1-u) + N(u)] du,   N(u) = int_u^1 Q(v) dv
                                                     (equation utility-quantile),

and aggregate welfare is 2 U[F].  Requires SciPy.  Usage:

    python3 scripts/reproduce_tables.py
"""

from __future__ import annotations

import math

from scipy.integrate import quad
from scipy.optimize import brentq

E = math.e


def symmetric_outcomes(Q, mean):
    """Return (q, U) for the symmetric selected equilibrium with quantile function Q."""
    def Z(u):
        return quad(lambda v: Q(v) / (1.0 - v), 0.0, u, limit=400)[0]

    def N(u):
        return quad(Q, u, 1.0, limit=400)[0]

    # The integrands vanish quickly near u = 1 because exp(-Z(u)) does.
    q = quad(lambda u: 2.0 * (1.0 - u) * math.exp(-Z(u)), 0.0, 1.0, limit=400)[0]
    U = quad(lambda u: math.exp(-Z(u)) * (2.0 * (1.0 - u) + N(u)), 0.0, 1.0, limit=400)[0]
    return q, U


def uniform_outcomes(B):
    """Closed-form exposure for Uniform[0, B]: Z(u) = B(-u - log(1-u))."""
    def expZ(u):
        return math.exp(B * u) * (1.0 - u) ** B

    q = quad(lambda u: 2.0 * (1.0 - u) * expZ(u), 0.0, 1.0, limit=400)[0]
    U = quad(lambda u: expZ(u) * (2.0 * (1.0 - u) + B * (1.0 - u * u) / 2.0), 0.0, 1.0, limit=400)[0]
    return q, U


def line(label, value, exact=None, exact_label=None, digits=3):
    text = f"  {label:<52s} {value:.6f}  (rounds to {value:.{digits}f})"
    if exact is not None:
        text += f"   exact {exact_label} = {exact:.6f}, |diff| = {abs(exact - value):.1e}"
    print(text)


def table1():
    print("Table 1 (Proposition 3): Baseline F0 = Beta(1/4, 2) on [0, 1]")
    F0 = lambda x: 1.25 * x ** 0.25 - 0.25 * x ** 1.25

    def Q(u):
        if u <= 0.0:
            return 0.0
        if u >= 1.0:
            return 1.0
        return brentq(lambda x: F0(x) - u, 0.0, 1.0, xtol=1e-15)

    q, U = symmetric_outcomes(Q, 1.0 / 9.0)
    line("probability of peace q[F0]", q)
    line("each party's utility U[F0]", U)
    line("aggregate welfare 2U[F0]", 2 * U)
    print(f"  analytical lower bound on welfare 15/7 = {15 / 7:.6f}; holds: {2 * U >= 15 / 7}")
    print("  Party 1 fully informed (exact): peace 1, party 1 10/9 = %.6f, party 2 1, welfare 19/9 = %.6f"
          % (10 / 9, 19 / 9))


def table2():
    print("Table 2 (Proposition 4(ii)): F0(x) = x and F1(x) = x^2 on [0, 1]")
    q0, U0 = uniform_outcomes(1.0)
    line("peace under F0", q0, 4 * E - 10, "4e-10")
    line("utility under F0", U0, 3 * E - 7, "3e-7")
    q1, U1 = symmetric_outcomes(lambda u: math.sqrt(u), 2.0 / 3.0)
    line("peace under F1", q1, (9 - E ** 2) / 2, "(9-e^2)/2")
    line("utility under F1 (numerical)", U1)
    print(f"  analytical bound in Appendix E: 230/27 - e^2 = {230 / 27 - E ** 2:.6f} < 3e-7 = {3 * E - 7:.6f};"
          f" numerical utility below the bound: {U1 <= 230 / 27 - E ** 2}")


def table3():
    print("Table 3 (Section 4.3): benefit uniform on [0, B]")
    exact = {1: (4 * E - 10, "4e-10"), 2: ((3 * E ** 2 - 19) / 4, "(3e^2-19)/4")}
    for B in (1, 2, 10):
        mu = B / 2
        none = 2 / (2 + mu)
        q, _ = uniform_outcomes(float(B))
        ex = exact.get(B)
        line(f"B = {B}: no information 2/(2+mu)", none)
        if ex:
            line(f"B = {B}: full information", q, ex[0], ex[1])
        else:
            line(f"B = {B}: full information (numerical)", q)
        print(f"      relative increase {100 * (q / none - 1):.1f}%  (rounded to the nearest percent in Table 3)")


def welfare_uniform():
    print("Section 4.1 and Online Appendix OE: welfare, benefit uniform on [0, B]")
    for B in (1, 10):
        _, U = uniform_outcomes(float(B))
        ex = (6 * E - 14, "6e-14") if B == 1 else (None, None)
        line(f"B = {B}: symmetric full-information welfare 2U", 2 * U, ex[0], ex[1], digits=2)
        print("      certain peace with the partially informed party's upper endpoint below B:"
              f" 2 + B/2 = {2 + B / 2}")


def peace_bounds():
    print("Online Appendix OE (Proposition OE.1): upper bound on peace, benefit uniform on [0, B]")
    for B in (1, 10):
        bound = 0.75 + 0.25 * 2.0 / (2.0 + B)  # pi = 1/2, lowest value 0, highest value B
        q, _ = uniform_outcomes(float(B))
        line(f"B = {B}: bound 3/4 + 1/(2(2+B))", bound)
        line(f"B = {B}: full information", q)


def negative_values():
    print("Online Appendix OE: negative values, posterior values uniform on [-a, a]")
    exact = {1: (E - 7 / 4, "e-7/4"), 2: ((3 * E ** 2 - 7) / 16, "(3e^2-7)/16")}
    for a in (1, 2):
        # Types with negative values concede at once, so only max{theta, 0} matters:
        # the quantile function is zero below the median and a(2u - 1) above it.
        Q = lambda u, a=a: max(a * (2.0 * u - 1.0), 0.0)
        q, _ = symmetric_outcomes(Q, a / 4.0)
        line(f"Uniform[-{a}, {a}]: peace", q, exact[a][0], exact[a][1])


def uniform_one_to_two():
    print("Online Appendix OE: both benefits from Uniform[0, 1] to Uniform[0, 2]")
    q1, U1 = uniform_outcomes(1.0)
    q2, U2 = uniform_outcomes(2.0)
    line("peace, Uniform[0, 1]", q1, 4 * E - 10, "4e-10")
    line("peace, Uniform[0, 2]", q2, (3 * E ** 2 - 19) / 4, "(3e^2-19)/4")
    line("utility, Uniform[0, 1]", U1, 3 * E - 7, "3e-7")
    line("utility, Uniform[0, 2]", U2, (3 * E ** 2 - 17) / 4, "(3e^2-17)/4")


def remark_od3():
    print("Remark OD.3: F uniform on [2, 3], delta(x) = 6y - 24y^2 + 20y^3 with y = x - 2")
    d = lambda y: 6 * y - 24 * y ** 2 + 20 * y ** 3
    D = lambda y: 3 * y ** 2 - 8 * y ** 3 + 5 * y ** 4

    def q_sym(eta):
        f = lambda y: 1 + eta * d(y)
        S = lambda y: 1 - (y + eta * D(y))

        def beta(y):
            return quad(lambda t: (2 + t) * f(t) / S(t), 0.0, y, limit=400)[0]

        return 2 * quad(lambda y: S(y) * f(y) * math.exp(-beta(y)), 0.0, 1.0, limit=400)[0]

    q0 = q_sym(0.0)
    h = 3e-3
    d2 = (q_sym(h) - q_sym(-h)) / (2 * h)
    integral = quad(lambda y: D(y) / ((2 + y) ** 2 * (1 - y)), 0.0, 1.0, limit=400)[0]
    boundary = (2 ** 2 / 2) * q0 * abs(integral)
    line("q[F]", q0)
    line("symmetric derivative d2 (central difference)", d2, digits=4)
    line("half the symmetric derivative", d2 / 2, digits=3)
    line("boundary term (theta_low^2/2) q[F] |int D/(x^2 S)|", boundary, digits=3)
    print(f"  boundary term exceeds half the derivative: {boundary > d2 / 2}")


if __name__ == "__main__":
    table1()
    print()
    table2()
    print()
    table3()
    print()
    welfare_uniform()
    print()
    peace_bounds()
    print()
    uniform_one_to_two()
    print()
    negative_values()
    print()
    remark_od3()
