"""Exact finite tests of a potential for the three-point two-server problem.

Positive integral star weights only. All equations use Fraction, including
the independent policy checks after the linear system is solved.
"""

import sys
from fractions import Fraction as Q
from itertools import combinations_with_replacement

SITES = range(3)


def update(w, v, r):
    """Lift the cost for hole r, then subtract a common offset."""
    u = list(v)
    u[r] = min(v[i] + w[i] for i in SITES if i != r)
    offset = min(u)
    return tuple(x - offset for x in u), offset


def graph(w):
    # Include all three choices of initial hole and close under requests.
    pending = [tuple(0 if i == j else w[j] for i in SITES) for j in SITES]
    edges = {}
    while pending:
        v = pending.pop()
        if v in edges:
            continue
        edges[v] = [update(w, v, r) for r in SITES]
        pending.extend(t for t, _ in edges[v])
    return edges


def solve(rows):
    """Gauss-Jordan elimination on an augmented square system."""
    for col in range(len(rows)):
        pivot = next(i for i in range(col, len(rows)) if rows[i][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        row = rows[col] = [v / rows[col][col] for v in rows[col]]
        active = [(j, y) for j, y in enumerate(row) if y]
        for i, other in enumerate(rows):
            if i != col and (factor := other[col]):
                for j, y in active:
                    other[j] -= factor * y
    return [row[-1] for row in rows]


def potential(w, edges):
    # sum_r [offset + H(next) - H(v)] / w[r] = speed
    idx = {v: i for i, v in enumerate(edges)}
    rows = []
    for v, moves in edges.items():
        row = [Q(0)] * (len(idx) + 2)
        for r, (t, offset) in enumerate(moves):
            row[idx[v]] += Q(1, w[r])
            row[idx[t]] -= Q(1, w[r])
            row[-1] += Q(offset, w[r])
        row[-2] = Q(1)
        rows.append(row)
    rows.append([Q(1)] + [Q(0)] * (len(idx) + 1))  # H(first) = 0
    *h, speed = solve(rows)
    return dict(zip(idx, h)), speed


def probe(w):
    if len(w) != 3 or any(not isinstance(x, int) or x <= 0 for x in w):
        raise ValueError("expected three positive integer weights")
    edges = graph(w)
    h, speed = potential(w, edges)
    assert speed > 0
    p = {v: [(offset + h[t] - h[v]) / (speed * w[r])
             for r, (t, offset) in enumerate(moves)]
         for v, moves in edges.items()}

    for j in SITES:
        start = tuple(0 if i == j else w[j] for i in SITES)
        assert p[start][j] == 1

    def distance(i, j):
        return 0 if i == j else w[i] + w[j]

    credit = {v: [2 * (v[i] - h[v]) + w[i] - speed * sum(
        p[v][k] * w[k] for k in SITES) for i in SITES] for v in edges}
    for v, moves in edges.items():
        assert min(v) == 0 and max(v) <= min(v[i] + w[i] for i in SITES)
        assert sum(p[v]) == 1 and min(p[v]) >= 0
        for r, (t, _) in enumerate(moves):
            assert p[t][r] == 0
            assert all(p[t][i] >= p[v][i] for i in SITES if i != r)
            # Check the actual metric cost against every comparator move.
            flow = [max(0, p[t][j] - p[v][j]) for j in SITES]
            assert sum(flow) == p[v][r]
            step = sum(flow[j] * distance(r, j) for j in SITES)
            for i in SITES:
                for j in SITES:
                    if j != r:
                        assert speed * step + credit[t][j] <= distance(i, j) + credit[v][i]
    return edges, credit, p, speed


def lean_rows():
    """Clear denominators and convert charged costs back to metric costs."""
    w = (1, 2, 3)
    edges, potentials, p, speed = probe(w)
    idx = {v: i for i, v in enumerate(edges)}
    den, num = 3207, 4956
    assert Q(den, num) == speed
    for v, moves in edges.items():
        mass = [den * x for x in p[v]]
        credit = [num * x for x in potentials[v]]
        assert all(x.denominator == 1 and x >= 0 for x in mass + credit)
        dest = [idx[t] for t, _ in moves]
        fields = ["triple " + " ".join(map(str, xs)) for xs in (dest, mass, credit)]
        print(f"  | {idx[v]} => ⟨{', '.join(fields)}⟩")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are enabled.")
    if sys.argv[1:] == ["--lean"]:
        lean_rows()
        sys.exit(0)
    trials = list(combinations_with_replacement(range(1, 11), 3))
    trials.extend([(1, 1, 99), (1, 2, 100)])
    results = {}
    for w in trials:
        edges, _, _, speed = probe(w)
        results[w] = len(edges), 1 / speed
    print(f"{len(results)} triples, {sum(n for n, _ in results.values())} states")
    for w in [(1, 1, 1), (1, 2, 3), (1, 1, 99), (1, 2, 100)]:
        n, ratio = results[w]
        exact = f" ({ratio})" if n < 20 else ""
        print(f"{w}: {n} states, ratio {float(ratio):.12f}{exact}")
    worst = max(results, key=lambda w: results[w][1])
    print(f"Largest ratio in sample: {worst}, {float(results[worst][1]):.12f}")
