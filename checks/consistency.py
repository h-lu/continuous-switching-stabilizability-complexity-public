"""Supplementary exact checks. Run from any directory with Python and SymPy.

The twelve-vertex reconstruction solves the two column conditions separately
from the Fraction implementation in polygon.py. It reads the reference data
only for the final comparison. No time or angle is rounded.
"""
from itertools import combinations, product
import json
from pathlib import Path

from sympy import Matrix, Rational as Q, diag, eye, zeros, symbols, expand, exp, pi

DATA = Path(__file__).resolve().parents[1] / "evidence" / "polygon.json"


def graph_thresholds():
    """Four-vertex graphs, and the initial-value problem at equality."""
    pairs = tuple(combinations(range(4), 2))
    less = equal = greater = 0
    for flags in product((False, True), repeat=6):
        edges = {p for p, active in zip(pairs, flags) if active}
        independent = [v for size in range(1, 5) for v in combinations(range(4), size)
                       if edges.isdisjoint(combinations(v, 2))]
        alpha = max(map(len, independent))
        for j in range(2, 5):
            h, b = Q(1, alpha), Q(1, j - 1)
            assert bool(h < b) == any(len(v) == j for v in independent)
            if h == b:
                equal += 1
            elif h < b:
                less += 1
            else:
                greater += 1
    assert less + equal + greater == 192
    b, t = symbols("b t", positive=True)
    y = (1 + b * exp(-(1+b)*t))/(1+b)
    r = (1 - exp(-(1+b)*t))/(1+b)
    assert y.subs(t, 0) == 1 and r.subs(t, 0) == 0
    assert (r.diff(t)+r-y).simplify() == 0 and (y.diff(t)-b*r+b*y).simplify() == 0
    print(f"Thresholds: 192 graph/threshold pairs, h<b: {less}, h=b: {equal}, h>b: {greater}.")
    print("Critical trajectory: both differential equations and both initial conditions.")


def scalar_checks():
    """Rank-one identity, a mixed hold with zero gain, and level crossings."""
    u = Matrix([1, 0])
    R = u * u.T
    J = Matrix([[0, -1], [1, 0]])
    C = 4*(R-eye(2))
    D = 2*J-C
    # The half mixture of C and D is J. A hold of length pi/2 has endpoint J.
    assert (D+C)/2 == J and J**2 == -eye(2)
    assert (pi*J/2).exp() == J
    s = symbols("s", positive=True)  # s = exp(-4t)
    assert u.dot(J*u) == 0
    assert ((s*eye(2)+(1-s)*R)*J)**2 == -s*eye(2)
    a, b, c, d = symbols("a b c d")
    X = Matrix([[a,b],[c,d]])
    assert (R*X)**2 == (u.T*X*u)[0]*(R*X)
    # At a projective level with one upward and one downward crossing.
    v, w = symbols("v w", positive=True)
    A, B = symbols("A B", real=True)
    assert (w*v + v*(-w))/(v+w) == 0
    assert expand(((A/v+B/w)/(1/v+1/w) - (w*A+v*B)/(v+w)).cancel()) == 0
    print("Return: rank-one square and finite mixed hold with zero coefficient.")
    print("Two crossings: inverse-speed weights and weighted growth identity.")


def polygon_checks():
    half = [(5,0), (4,3), (3,4), (0,5), (-3,4), (-4,3)]
    p = [Matrix(x) for x in half] + [-Matrix(x) for x in half]
    e, f = eye(2).columnspace()
    direction = [-e, e, -e, e, f, -f]
    eps = Q(1, 2**24)
    frame = [diag(2, Q(1,2)) if i in (3,9) else eye(2) for i in range(12)]
    w = [p[i-1]-p[i] for i in range(12)]
    normal = [Matrix([v[1], -v[0]]) for v in w]
    offsets = [zeros(2) for _ in range(12)]
    for i in range(1, 13):
        k = i % 12
        nxt = offsets[k-1] - eps*normal[k]*direction[k%6].T
        if k:
            offsets[k] = nxt
        else:
            assert nxt == zeros(2)
    U, V, P = [], [[] for _ in p], [[] for _ in p]
    for i in range(12):
        U.append(Matrix.vstack(Matrix([[1, 0, 0]]), p[i].row_join(offsets[i]*frame[i]),
                               zeros(2,1).row_join(frame[i])))
    bounds, arg, forward = [], [], {}
    for i in range(12):
        d = direction[i % 6]
        a = 2 if i % 6 in (3,4) else 1
        mu = Q(1,a)
        gamma = (d.T*frame[i-1]*d)[0]
        choices = {1:(2,4), 2:(2,)}.get(i%6, (8,))
        assert normal[(i+6)%12] == -normal[i]
        for E in choices:
            c, s = Q(E*E+1, 2*E), Q(E*E-1, 2*E)
            image = Matrix.vstack(Matrix([a*c-1]), a*s*d)
            scaled = Matrix.vstack(Matrix([a*s]), (a*c-mu)*d)/gamma
            if i == 1 and E == 2:
                assert image == Matrix([1,3,0])/4 and scaled == Matrix([3,1,0])/4
            # Solve C_i w_i = image and eps C_i b_i = scaled simultaneously.
            columns = Matrix.hstack(w[i], eps*normal[i])
            C = columns.T.LUsolve(Matrix.hstack(image, scaled).T).T
            assert C*normal[i] == scaled/eps
            direct = diag(1, frame[i].inv())
            read = Matrix.hstack(direct[:,0], zeros(3,2), direct[:,1:])
            read += C*Matrix.hstack(-p[i], eye(2), -offsets[i])
            V[i].append(read)
            P[i].append(U[i]*read)
            assert read*U[i] == eye(3)
            H = Matrix.vstack(Matrix([[c]]).row_join(s*d.T),
                              (s*d).row_join(eye(2)+(c-1)*d*d.T))
            assert read*U[i-1] == a*H
            forward[i,E] = read*U[i-1]
            for k in range(12):
                if k in (i,(i-1)%12):
                    continue
                A = read*U[k]
                bounds.append(2*A[0,0]-sum(map(abs,A)))
                arg.append((i,k))
    assert len(forward) == 14 and len(bounds) == 140
    minimizers = [x for x,b in zip(arg,bounds) if b == min(bounds)]
    assert minimizers == [(3,1),(9,7)] and min(bounds) == Q(70367750127601,83886080)
    first = []
    for x, y in product((2,4), repeat=2):
        M = eye(3)
        for i in list(range(1,12))+[0]:
            E = {1:x, 7:y, 2:2, 8:2}.get(i, 8)
            M = forward[i,E]*M
        first.append(tuple(M[0,:]))
    assert first == [(16,0,0),(20,12,0),(20,12,0),(34,30,0)]
    data = json.loads(DATA.read_text())
    def read_matrix(A):
        return Matrix(A).applyfunc(Q)

    assert U == [read_matrix(item) for item in data["U"]]
    for key, local in (("V",V),("P",P)):
        assert local == [[read_matrix(A) for A in row] for row in data[key]]
    assert bounds == [Q(x) for x in data["bounds"]]
    print("SymPy reconstruction: offsets close, 14 stays, 14 forward maps, 140 jumps.")
    print(f"Minimum {min(bounds)} at {minimizers}. Circuit first rows: {first}.")
    print("All U, V, P and ordered bounds equal the Fraction export.")
    return U, V, P


def orbit_checks(U, V, P):
    """Check the algebra of the auxiliary coordinates, with no positivity assumption."""
    z = U[0]*Matrix([1,-1,0])/2
    g = Matrix([[1,1,-Q(1,2)]])*V[0][0]
    assert (g*z)[0] == 0
    eta, a = Q(1,17), 3
    u = Matrix.vstack(Matrix([1]),eta*z)
    f = Matrix.hstack(Matrix([1]),eta*g)
    assert (f*u)[0] == 1
    t1, t2 = symbols("t1 t2")   # normalized variables t_i = exp(-duration_i)
    checked = 0
    for i in range(12):
        for M in P[i]:
            N = P[(i+1)%12][0]
            first, second = eye(5)+(1/t1-1)*M, eye(5)+(1/t2-1)*N
            Z = second*first
            W = diag(1, t2**a*second) * diag(1, t1**a*first)
            column = Matrix.vstack(Matrix([0]), eta*(t1*t2)**a*Z*z)
            row = Matrix.hstack(Matrix([0]), eta*(t1*t2)**a*g*Z)
            assert (W*u-eye(6)[:,0]-column).expand().is_zero_matrix
            assert (f*W-eye(6)[0,:]-row).expand().is_zero_matrix
            normalized = (t1*t2*Z).expand()
            assert normalized.subs({t1:0,t2:0}) == N*M
            checked += 1
    assert checked == 14
    print(f"Lift: {checked} ordered two-hold tests of both orbit identities and the projection limit.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    graph_thresholds()
    scalar_checks()
    orbit_checks(*polygon_checks())
