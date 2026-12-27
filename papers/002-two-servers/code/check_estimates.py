"""Compare finite-depth intervals with independently solved small work graphs.

Run python3 code/check_estimates.py. Uses only exact rational arithmetic.
The line calculation tests the selected policy without claiming optimality.
"""

from fractions import Fraction as Q
from itertools import product

from marginals import estimate
from probe import SITES, graph, probe, solve


def line_law(w):
    """On a line an epoch always visits the center first. Solve the
    average-increment equation on the finite graph with this substitution.
    """
    center = w.index(0)
    legs = [r for r in SITES if r != center]
    edges = graph(w)
    idx = {v: i for i, v in enumerate(edges)}
    rows = []
    for v in edges:
        u, dc = edges[v][center]
        row = [Q(0)] * (len(idx) + 2)
        for r in legs:
            t, d = edges[u][r]
            row[idx[v]] += Q(1, w[r])
            row[idx[t]] -= Q(1, w[r])
            row[-1] += Q(dc + d, w[r])
        row[-2] = Q(1)
        rows.append(row)
    rows.append([Q(1)] + [Q(0)] * (len(idx) + 1))
    *h, drift = solve(rows)
    potential = dict(zip(idx, h))
    law = {}
    for v in edges:
        p = [Q(0)] * 3
        for j in legs:
            t, d = edges[v][j]
            p[j] = (potential[t] + d - potential[v]) / (w[j] * drift)
        p[center] = 1 - sum(p)
        assert min(p) >= 0
        law[v] = p
    return edges, law


def check(w):
    c, a, b = sorted(w)
    if c == 0:
        edges, law = line_law(w)
        ratio = None
    else:
        edges, _, law, drift = probe(w)
        ratio = 1 / drift

    # Compute the contraction factor independently of the estimator.
    rho = 1 - Q(a*a*b, (a*b + c*(a+b))*(a+b))**2
    n = 1
    while Q(16 * sum(w), a) * rho**n > Q(1, 10**6):
        n *= 2

    # One representative prefix per reachable normalized work vector.
    stack = [(tuple(0 if j == i else w[i] for j in SITES), i, []) for i in SITES]
    seen = set()
    while stack:
        v, i, h = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        # A most likely miss has mass at least 1/3, so the interval must resolve.
        r = max(SITES, key=lambda j: law[v][j])
        ans = estimate(w, i, h, n, next_request=r)
        assert ans.radius == Q(16 * sum(w), a) * rho**n
        if ratio is None:
            assert ans.ratio is None
        else:
            assert ans.ratio[0] <= ratio <= ans.ratio[1]
        t, _ = edges[v][r]
        for j in SITES:
            assert ans.bounds[j][0] <= law[v][j] <= ans.bounds[j][1]
            prob = 0 if j == r else (law[t][j] - law[v][j]) / law[v][r]
            assert ans.on_miss[j][0] <= prob <= ans.on_miss[j][1]
            stack.append((edges[v][j][0], i, h + [j]))
    assert seen == set(edges)
    return len(seen)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled")
    for zeros in (0, 1):
        triples = [w for w in product(range(4), repeat=3) if w.count(0) == zeros]
        states = sum(check(w) for w in triples)
        print(f"{len(triples)} triples with {zeros} zero legs, {states} states verified.")
