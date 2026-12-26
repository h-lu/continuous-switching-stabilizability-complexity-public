"""Exact examples for the signed return, the cone predicate and the revised readouts.

Run with python3 -B checks/clarifications.py. No floating-point comparisons.
The examples distinguish predicates. They do not decide the infinite-word questions.
"""
from itertools import product
from math import prod
from sympy import Matrix, Rational as Q, diag, exp, eye, log, pi, simplify, symbols, zeros


def signed_return():
    """A full half-turn and a quarter-turn use the very same rational generator."""
    I = eye(2)
    u = I[:, 0]
    f = u.T
    C = u * f - I
    J = Matrix([[0, -1], [1, 0]])
    t = symbols("t", positive=True)
    hold = (t*C).exp()
    assert hold == diag(1, exp(-t)) and (f*u)[0] == 1
    for a in (1, 0):
        D = a*I + J
        X = (pi*D).exp()
        short = (pi*D/2).exp()
        assert X == -exp(a*pi)*I
        assert (f*X*u)[0] == -exp(a*pi)
        assert hold*X == -exp(a*pi)*diag(1, exp(-t))
        assert short == exp(a*pi/2)*J and (f*short*u)[0] == 0
        assert ((hold*short)**2 + exp(a*pi-t)*I).applyfunc(simplify) == zeros(2)
        # At t=a*pi the two-step magnitude is one, then falls strictly.
        assert simplify(exp(a*pi-t).subs(t, a*pi)) == 1
        assert simplify(exp(a*pi-t).subs(t, a*pi+log(2))) == Q(1, 2)
    print("Signed returns for D=aI+J (a=1,0): gain -exp(a*pi), direct radius exp(a*pi).")
    print("After scaling pi to pi/2: gain 0, squared endpoint -exp(a*pi-t) I.")


def common_vector():
    """Every positive-duration word in a singleton has the indicated total time."""
    A = diag(0, -1, -1, -1, -1)
    t, s = symbols("t s", positive=True)
    W = (t*A).exp()
    assert (W*(s*A).exp() - ((t+s)*A).exp()).applyfunc(simplify) == zeros(5)
    p = Matrix(symbols("p0:5", real=True))
    assert simplify((p.T*W*p)[0] - p.dot(p) + (1-exp(-t))*sum(x*x for x in p[1:])) == 0
    e, h = eye(5)[:, 0], eye(5)[:, 1]
    assert e.dot(e) == h.dot(h) == 1
    assert (e.T*W*e)[0] == 1 and (h.T*W*h)[0] == exp(-t)
    assert W.subs(t, log(2)) == diag(1, *([Q(1, 2)] * 4))
    print("A=diag(0,-1,-1,-1,-1): common unit e1 gives 1; e2 gives exp(-T) for T>0.")
    print("Unit-vector defect: 1-p^T Wp = (1-exp(-T)) sum_{j=2}^5 p_j^2.")


def averages_and_sign():
    """Separate averaging two flows from evolving under the average."""
    P, Q0, I = diag(1, 0), diag(0, 1), eye(2)
    assert P*P == P and Q0*Q0 == Q0
    bar = (P+Q0)/2
    t = 2*log(2)
    mix = ((t*(P-I)).exp() + (t*(Q0-I)).exp())/2
    flow = (t*(bar-I)).exp()
    assert mix == Q(5, 8)*I and flow == I/2
    assert bar**2 != (P**2+Q0**2)/2
    # A block identity for the averaged auxiliary generator, with noncommuting projections.
    T = Matrix([[1, 2], [0, 0]])
    assert T*T == T and T*Q0 != Q0*T
    q, a = symbols("q a", real=True)
    D = lambda Z: diag(0, Z-a*I)
    assert (q*D(T)+(1-q)*D(Q0)-D(q*T+(1-q)*Q0)).expand() == zeros(3)
    x, y, delta, Y11, Y12, Y22, z, v, r = symbols("x y delta Y11 Y12 Y22 z v r")
    B = Matrix([[x, z], [y, v]])
    def read(X, j=1):
        return X[0, 0] - 2*delta*X[0, 1] + j*3*delta**2*X[1, 1]/4
    c = B[:, 0]
    hit = Matrix([delta, 1])
    assert read(hit*hit.T, 0) == -delta**2
    assert read(hit*hit.T, 1) == -delta**2/4
    # r = D^(-k). The division by det(B) is common to both expressions.
    Y = Matrix([[r*Y11, Y12], [Y12, Y22/r]])
    assert (read(B*Y*B.T).expand().coeff(r, 1)-Y11*read(c*c.T)).expand() == 0
    print("Flow average 5I/8 versus average-generator flow I/2 at 2 log 2.")
    print("Auxiliary average, two signs at the hit and the coefficient of D^(-k) verified.")


def edge_bounds():
    """All two-fragment placements on the twelve-edge example, including empty fragments."""
    # E=exp(theta), a=scalar gain. The minimum is over alternatives at the same destination.
    choices = [[(1, 8)], [(1, 2), (1, 4)], [(1, 2)], [(2, 8)], [(2, 8)], [(1, 8)]]*2
    edge = [min([1] + [Q(a*E, E*E+1) for a, E in options]) for options in choices]
    for i, options in enumerate(choices):
        for a, E in options:
            c, s = Q(E*E+1, 2*E), Q(E*E-1, 2*E)
            assert a*(c-s) == Q(a, E) >= a/(2*c) >= edge[i] > 0
    kappa = prod(edge)**2
    arcs = [prod(edge[(i+j) % 12] for j in range(r)) for i in range(12) for r in range(12)]
    assert len(arcs) == 144 and kappa > 0
    assert all(x*y >= kappa for x, y in product(arcs, repeat=2))
    # A circuit has G=2 and j=0,1,2 copies of the optional letter.
    assert [Q(2**4, 2**j) for j in range(3)] == [16, 8, 4]
    print("12 vertices: 14 one-edge inequalities, 20736 pairs of residual arcs, 3 circuit factors.")


def counter_table():
    moves = [(1, 19, 1, 0), (1, 30, 0, 1), (2, 5, -1, 0), (3, 2, 0, -1)]
    trials = 0
    for c0, c1, j in product(range(6), range(6), range(4)):
        def x(c, d, i):
            return 14*2**c*3**d*55**i
        old = x(c0, c1, j)
        for d, r, a, b in moves:
            assert (old % (14*d) == 0) == (c0+a >= 0 and c1+b >= 0)
            if not old % (14*d):
                assert old*5*(3*d+r)//d == x(c0+a, c1+b, j+1)
        assert old*5*(3+8) == x(c0, c1, j+1)
        for modulus, c in [(2, c0), (3, c1)]:
            assert (old//14 % modulus != 0) == (c == 0)
        trials += 1
    assert trials == 144
    print("Counter table: 144 boundary states, four updates and both zero branches.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    signed_return()
    common_vector()
    averages_and_sign()
    edge_bounds()
    counter_table()
