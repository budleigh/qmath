"""Reconstruct the 180 integer coefficient tests in §§7–8 of paper/main.tex.

Run with Python 3. The six substitutions and five trees below follow the
paper directly. No Lean output or computer algebra package is needed.
"""

from collections import defaultdict
from operator import add


class Poly(dict):
    """Sparse polynomial with exponent tuples in the order (a, b, v, u, d)."""

    def __add__(self, other):
        total = Poly(self)
        for e, n in other.items():
            total[e] = total.get(e, 0) + n
        return total

    def __sub__(self, other):
        return self + (-1) * other

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({e: n * other for e, n in self.items()}) if other else Poly()
        total = defaultdict(int)
        for e, n in self.items():
            for f, m in other.items():
                total[tuple(map(add, e, f))] += n * m
        return Poly(total)

    __rmul__ = __mul__


VARIABLES = [Poly({tuple(int(i == j) for j in range(5)): 1}) for i in range(5)]
ONE = Poly({(0, 0, 0, 0, 0): 1})

# A dot in the printed trees is represented by None.
A1 = ("12", ("12", None, None), None)
A2 = ("13", A1, None)
TREES = {
    (0, 0): ("12", A2, None),
    (0, 1): ("12", ("03", None, A2), ("03", None, None)),
    (0, 2): ("23", None, ("03", None, ("13", None, None))),
    (1, 0): ("12", ("13", ("01", None, None), None), None),
    (1, 1): ("23", ("12", None, None), None),
}


def leaves(tree):
    """Compose the parent substitution with each child's parameterization."""
    if tree is None:
        yield VARIABLES[:4]
        return
    pair, left, right = tree
    i, j = map(int, pair)
    for target, source, child in [(i, j, left), (j, i, right)]:
        for point in leaves(child):
            point[target] = point[target] + point[source]
            yield point


def substitute(level, j, a, b, v, u):
    """Return x, y, s, z, Z₀ from the table in §8."""
    if level == 0:
        return [
            (a+b+v, v+u+a, a+b, v+u, Poly()),
            (a+b+v, v+u, b, a+v+u, a),
            (a+b+v, u, a+b, a+v+u, a+v),
        ][j]
    return [
        (a+b, v+u, a, v, Poly()),
        (a+b+v, u, a+b, a+u, a),
        (a+b+v, u, a, a+b+u, a+b),
    ][j]


def phi(level, E, x, y, s, z, Z):
    """Expand Φ(E) for each of the three choices of A in §7."""
    m = level if level < 3 else 3*ONE + VARIABLES[4]
    S = x+y
    T = m*S+s+z
    J, W, U = T*T, z*T+x*Z, S*T+x*y
    M, D = S*T+x*x, (T+x)*(T+y)
    if level == 0:
        N, L = W, J
    elif level == 1:
        N, L = M*J+D*W, J*J
    elif level == 2:
        N, L = M*(J+D)*J+D*D*W, J*J*J
    else:
        B, G = (2*T+x)*(2*T+y), 4*m*U
        P, Q = E*(B+G), 3*B-G
        N, L = M*(P-Q)*J+P*W*U, Q*U*J
    c = E-1
    first = (T+y)*N*S*(T+x)
    offset = (E*s-c*T)*S*(T+x)-c*x*y*(T+x)-c*x*x*s
    return [first + (offset+S*A)*L for A in (x*(T+x-s), y*(T+x), y*T+x*(x-s))]


def main():
    regions = checks = terms = 0
    for level in range(4):
        for j in range(3):
            for i, point in enumerate(leaves(TREES.get((level, j)))):
                regions += 1
                args = substitute(level, j, *point)
                for side, (p, q) in enumerate(zip(phi(level, 1, *args), phi(level, 0, *args))):
                    for n in (27182, 27183):
                        checks += 1
                        polynomial = n*p - (n-10000)*q  # Equation (13)
                        for powers, value in polynomial.items():
                            if value < 0:
                                raise ValueError(f"{level=} {j=} leaf={i} {side=} {n=} "
                                                 f"{powers=} coefficient={value}")
                            terms += value != 0
    if (regions, checks) != (30, 180):
        raise ValueError(f"Unexpected certificate size: {regions=} {checks=}")
    print(f"{regions} regions, {checks} checks, {terms} nonzero coefficients, none negative.")


if __name__ == "__main__":
    main()
