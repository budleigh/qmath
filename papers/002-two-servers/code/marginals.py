"""Exact rational marginal estimates and an online two-server sampler.

Run this example from the paper directory.
    python3 code/marginals.py --weights 1 2 3 --hole 0 --prefix 0 1 --next 2 -n 600

One depth step uses two averaging epochs. Sampler refines intervals until one random
draw determines a move. The Lean proof concerns the mathematical formulas.
This Python implementation is a reference, outside the proof.
"""

import argparse
from fractions import Fraction as Q
from math import ceil, floor, lcm
from random import SystemRandom
from typing import NamedTuple

SITES = range(3)


class Estimate(NamedTuple):
    values: tuple      # Approximate hole probabilities in site order.
    radius: Q          # Common absolute error bound.
    scale: Q           # The clamped estimate D_n in Theorem 18.
    bounds: tuple      # Marginal intervals clipped to [0,1].
    on_miss: tuple | None  # New-hole intervals, conditional on a supported miss.
    ratio: tuple | None    # Optimal ratio enclosure, for positive legs only.


def _update(w, v, r):
    u = list(v)
    u[r] = min(v[i] + w[i] for i in SITES if i != r)
    return tuple(u)


def _center(v):
    offset = min(v)
    return tuple(x - offset for x in v), offset


def _averages(w, roots, ticks, outcomes):
    """Compute E[V_0 after ticks] at all roots by backward dynamic programming."""
    # The common probability denominator lets each layer use integer arithmetic.
    den = lcm(*(q.denominator for q, _ in outcomes))
    moves = [(int(q * den), path) for q, path in outcomes if q]
    edges, levels = {}, [{_center(v)[0] for v in roots}]
    for _ in range(ticks):
        # Only expand previously unseen normalized states, up to the horizon.
        for v in levels[-1]:
            edges[v] = []
            for mass, path in moves:
                u = v
                for r in path:
                    u = _update(w, u, r)
                edges[v].append((mass, *_center(u)))
        unseen = {u for v in levels[-1] for _, u, _ in edges[v] if u not in edges}
        if not unseen:
            break
        levels.append(unseen)

    # Values have denominator unit. A common offset passes through every tick.
    f = {v: v[0] for layer in levels for v in layer}
    unit = 1
    for depth in reversed(range(ticks)):
        if depth + 1 < len(levels):
            for v in levels[depth + 1]:
                edges.pop(v, None)  # No longer needed for the shorter paths.
        f = {v: sum(mass * (f[u] + offset * unit) for mass, u, offset in row)
             for v, row in edges.items()}
        unit *= den

    def value(v):
        state, shift = _center(v)
        return Q(f[state], unit) + shift

    return {v: value(v) for v in roots}


def _conditional(before, after, r):
    """Enclose (p'_j - p_j) / p_r only when the denominator is provably positive."""
    lo, hi = before[r]
    if not lo:
        return None
    row = []
    for j in SITES:
        if j == r:
            row.append((Q(0), Q(0)))
        else:
            row.append((max(Q(0), (after[j][0] - before[j][1]) / hi),
                        min(Q(1), (after[j][1] - before[j][0]) / lo)))
    return tuple(row)


def _weights(weights):
    weights = tuple(weights)
    if len(weights) != 3 or any(type(x) not in (int, str, Q) for x in weights):
        raise ValueError("expected three rational weights, e.g. 0 1/2 1")
    try:
        w = tuple(Q(x) for x in weights)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid rational weight") from exc
    if min(w) < 0 or w.count(0) > 1:
        raise ValueError("weights must be nonnegative with at least two positive")
    # Scaling all weights and work coordinates equally preserves gains.
    factor = lcm(*(x.denominator for x in w))
    return tuple(int(x * factor) for x in w)


def _check_site(i):
    if type(i) is not int or i not in SITES:
        raise ValueError("hole and requests must be site indices 0, 1 or 2")


def estimate(weights, hole, requests, n, *, next_request=None):
    """Estimate the law after a chronological prefix. Sites are 0, 1, 2.

    Supply three integer, Fraction or rational-string star weights. If a
    next_request is given, on_miss is None when its support is unresolved or
    zero. On a hit the hole stays put.
    """
    w = _weights(weights)
    _check_site(hole)
    if next_request is not None:
        _check_site(next_request)
    if type(n) is not int or n < 0:
        raise ValueError("depth must be a nonnegative integer")

    c, a, b = sorted(SITES, key=lambda i: (w[i], i))
    y = Q(1, w[a]) + Q(1, w[b])
    beta, p = Q(1, w[b]) / y, 1 / (1 + w[c] * y)
    outcomes = [(p * beta, (c, b)), (p * (1 - beta), (c, a)),
                ((1 - p) * beta, (b,)), ((1 - p) * (1 - beta), (a,))]
    radius = Q(16 * sum(w), w[a]) * (1 - (p * beta) ** 2) ** n

    def start(i):
        return tuple(0 if j == i else w[i] for j in SITES)

    v = start(hole)
    for r in requests:
        _check_site(r)
        v = _center(_update(w, v, r))[0]
    states = [v] if next_request is None else [v, _update(w, v, next_request)]
    roots = {start(a), _update(w, start(a), a)}
    for state in states:
        roots.update((state, _update(w, state, a), _update(w, state, b)))
    f = _averages(w, roots, 2 * n, outcomes)

    def gain(state, j):
        return (f[_update(w, state, j)] - f[state]) / w[j]

    scale = max(Q(1, 2), gain(start(a), a))

    def values(state):
        q = [Q(0)] * 3
        q[a], q[b] = gain(state, a) / scale, gain(state, b) / scale
        q[c] = 1 - q[a] - q[b]
        return tuple(q)

    def bounds(q):
        return tuple((max(Q(0), x - radius), min(Q(1), x + radius)) for x in q)

    q = values(v)
    intervals = bounds(q)
    row = None
    if next_request is not None:
        row = _conditional(intervals, bounds(values(states[1])), next_request)
    ratio = None
    if w[c] > 0:
        # Theorem 18 bounds the reciprocal error by half the marginal radius.
        ratio = (max(Q(0), 1 / scale - radius / 2), 1 / scale + radius / 2)
    return Estimate(q, radius, scale, intervals, row, ratio)


class Sampler:
    """Serve requests in order, starting from a specified hole and empty prefix.

    getrandbits(k) must return k independent fair bits packed as an integer.
    A draw exactly equal to the conditional probability would refine forever.
    This has probability zero for ideal fair bits. There is no depth cutoff.
    """

    def __init__(self, weights, hole, *, getrandbits=None):
        self._weights = _weights(weights)
        _check_site(hole)
        self._initial_hole = self._hole = hole
        self._prefix = []
        self._draw = SystemRandom().getrandbits if getrandbits is None else getrandbits
        if not callable(self._draw):
            raise TypeError("getrandbits must be callable")

    @property
    def initial_hole(self):
        return self._initial_hole

    @property
    def hole(self):
        return self._hole

    @property
    def prefix(self):
        return tuple(self._prefix)

    def serve(self, request):
        """Return the resulting hole. On a miss this is the site moved from."""
        _check_site(request)
        if request == self._hole:
            self._hole = self._sample_miss()
        self._prefix.append(request)
        return self._hole

    def _sample_miss(self):
        j, k = (i for i in SITES if i != self._hole)
        bits = used = 0
        n = 1
        while True:
            # Extend the same binary expansion as the depth doubles.
            extra = n - used
            chunk = self._draw(extra)
            if type(chunk) is not int or chunk < 0 or chunk.bit_length() > extra:
                raise ValueError("getrandbits returned an invalid bit string")
            bits = (bits << extra) | chunk
            used = n
            row = estimate(self._weights, self._initial_hole, self._prefix, n,
                           next_request=self._hole).on_miss
            if row is not None:
                lo, hi = row[j]
                if Q(bits + 1, 1 << n) < lo:
                    return j
                if Q(bits, 1 << n) > hi:
                    return k
            n *= 2


def _interval(lo, hi):
    # Round outwards to ten decimal places without a float conversion.
    unit = 10**10
    left, right = floor(lo * unit), ceil(hi * unit)
    return f"[{left // unit}.{left % unit:010d}, {right // unit}.{right % unit:010d}]"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Enclose hole probabilities in site order 0, 1, 2.")
    parser.add_argument("--weights", nargs=3, required=True)
    parser.add_argument("--hole", type=int, required=True)
    parser.add_argument("--prefix", nargs="*", type=int, default=[])
    parser.add_argument("--next", type=int, help="also enclose the new hole conditional on a miss")
    parser.add_argument("-n", type=int, required=True, help="number of pairs of epochs")
    args = parser.parse_args()
    try:
        result = estimate(args.weights, args.hole, args.prefix, args.n, next_request=args.next)
    except ValueError as exc:
        parser.error(str(exc))
    if result.ratio is not None:
        print("Optimal ratio:", _interval(*result.ratio))
    print("Hole:", *(_interval(*pair) for pair in result.bounds))
    if args.next is not None:
        if result.on_miss is None:
            print("Miss probability is zero or unresolved at this depth.")
        else:
            print("On miss:", *(_interval(*pair) for pair in result.on_miss))
