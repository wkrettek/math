"""Check the report's angular cubes and Jacobian signatures using exact fractions.

Run python3 verify.py. No package or network access is required.
The separating cubic argument in the report then excludes additional states.
"""
from fractions import Fraction as Q
from itertools import combinations

# Reference bus first, with all voltage magnitudes equal to one.
W = ((0, 930, 930, 930), (930, 0, 902, 900),
     (930, 902, 0, 898), (930, 900, 898, 0))
R = Q(3, 10**6)
L = 4 * max(sum(map(abs, row)) for row in W[1:])
# Row i gives 10^6 times each half-angle tangent of center i.
CENTERS = (
    (1067, -1923043295, 1066),
    (-4555699, -37234819, 253103),
    (-25780245, -28665357, 75617),
    (91526, -21566019, -23276288),
    (-13220210, -17089446, 137703),
    (114775, -17082383, -18697782),
    (-295547167, -1392862, 743143),
    (140875339, -738032, 1406115),
    (12416142, -215137, 7731581),
    (538, 538, 538),
    (1066, 1066, -1925259224),
    (-1920842094, 1067, 1066),
    (-23427714, 80558, -27882554),
    (-13673419, 131396, -18190756),
    (-1414840, 733470, -252678898),
    (-734704, 1415934, 132526898),
    (10291837, 8991311, -213855),
    (-223505, 15133947, 6573046),
    (-239433, 18224571, 5589514),
    (1859999462, 1859999462, 1859999462),
)


def check(center):
    t = [Q(0)] + [Q(m, 10**6) for m in center]
    c = [(1-u*u)/(1+u*u) for u in t]
    s = [2*u/(1+u*u) for u in t]
    J, F = [], []
    for i in range(1, 4):
        F.append(sum(W[i][j]*(s[i]*c[j] - c[i]*s[j]) for j in range(4)) - 1)
        w = [W[i][j]*(c[i]*c[j] + s[i]*s[j]) for j in range(4)]
        J.append([sum(w) if i == j else -w[j] for j in range(1, 4)])

    # Symmetric adjugate and leading principal minors.
    (a, d, e), (_, b, f), (_, _, h) = J
    A = ((b*h-f*f, e*f-d*h, d*f-b*e),
         (e*f-d*h, a*h-e*e, d*e-a*f),
         (d*f-b*e, d*e-a*f, a*b-d*d))
    det = sum(x*y for x, y in zip(J[0], A[0]))
    minors = (1, a, a*b-d*d, det)
    if 0 in minors:
        raise ArithmeticError("A leading principal minor vanished")
    index = sum(u*v < 0 for u, v in zip(minors, minors[1:]))
    q = L * R * max(sum(map(abs, row)) for row in A) / abs(det)
    step = max(abs(sum(x*y for x, y in zip(row, F))) for row in A) / abs(det)
    return c[1:] + s[1:], q, step/R + q, index


def main():
    data = [check(row) for row in CENTERS]
    if len(data) != 20 or L != 10928:
        raise ArithmeticError("Wrong number of centers or row bound")
    q = max(row[1] for row in data)
    containment = max(row[2] for row in data)
    separation = min(max(abs(x-y) for x, y in zip(a[0], b[0]))
                     for a, b in combinations(data, 2))
    if not (q < Q(111, 1000) and containment < Q(321, 1000)):
        raise ArithmeticError("Contraction or containment bound failed")
    if not separation > Q(45, 1000) > 2*R:
        raise ArithmeticError("Separation bound failed")
    counts = [sum(r[3] == i for r in data) for i in range(4)]
    if counts != [1, 4, 9, 6]:
        raise ArithmeticError("Unexpected Jacobian signatures")
    print("20 disjoint cubes, each with one nonsingular real solution.")
    print("Contraction < 0.111, containment < 0.321, separation > 0.045.")
    print("Counts for 0, 1, 2, 3 negative eigenvalues:", counts)


if __name__ == "__main__":
    main()
