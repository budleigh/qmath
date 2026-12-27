"""Run with python3 -B -m unittest discover -s code from the paper directory."""

import unittest
from fractions import Fraction as Q
from itertools import permutations
from unittest.mock import patch

from marginals import Sampler, estimate
from probe import probe


class MarginalsTest(unittest.TestCase):
    def check_intervals(self, bounds, truth):
        self.assertEqual(len(bounds), 3)
        for (lo, hi), value in zip(bounds, truth):
            self.assertTrue(0 <= lo <= value <= hi <= 1)

    def test_triangle345(self):
        w = (1, 2, 3)
        edges, _, law, speed = probe(w)
        self.assertEqual(1 / speed, Q(1652, 1069))
        # Find a prefix reaching each state of the independently solved graph.
        pending = [(tuple(0 if i == h else w[h] for i in range(3)), h, [])
                   for h in range(3)]
        seen = set()
        while pending:
            v, h, prefix = pending.pop()
            if v in seen:
                continue
            seen.add(v)
            for r, (u, _) in enumerate(edges[v]):
                pending.append((u, h, prefix + [r]))
                ans = estimate(w, h, prefix, 600, next_request=r)
                self.assertLess(ans.radius, Q(1, 10**11))
                self.assertLess(abs(ans.scale - speed), Q(1, 10**11))
                self.assertLessEqual(ans.ratio[0], Q(1652, 1069))
                self.assertGreaterEqual(ans.ratio[1], Q(1652, 1069))
                self.assertEqual(ans.ratio[1] - ans.ratio[0], ans.radius)
                self.check_intervals(ans.bounds, law[v])
                if law[v][r]:
                    row = [(law[u][j] - law[v][j]) / law[v][r] if j != r else 0
                           for j in range(3)]
                    self.check_intervals(ans.on_miss, row)
                else:
                    self.assertIsNone(ans.on_miss)
        self.assertEqual(seen, set(edges))

    def test_line(self):
        w = (0, "1/2", Q(1, 2))
        ans = estimate(w, 0, [0], 120, next_request=1)
        self.assertIsNone(ans.ratio)
        self.assertLess(ans.radius, Q(1, 10**12))
        self.check_intervals(ans.bounds, (0, Q(1, 2), Q(1, 2)))
        self.check_intervals(ans.on_miss, (0, 0, 1))
        self.assertEqual(ans, estimate((0, 1, 1), 0, [0, 0, 0], 120, next_request=1))
        self.assertIsNone(estimate(w, 0, [0], 120, next_request=0).on_miss)

    def test_asymmetric_line_permutations(self):
        # The finite work graph for weights (3,0,1) gives 27/148 at the
        # long leg after requests 2,0,1 from hole 2. Change which site is
        # the terminal coordinate V_0 and which carries the residual mass.
        for long, center, short in permutations(range(3)):
            weights = [0] * 3
            weights[long], weights[short] = 3, 1
            ans = estimate(weights, short, [short, long], 320, next_request=center)
            expected = [Q(0)] * 3
            expected[long], expected[short] = Q(27, 148), Q(121, 148)
            self.check_intervals(ans.on_miss, expected)
            lo, hi = ans.on_miss[long]
            self.assertLess(hi - lo, Q(1, 10**6))

    def test_small_depth(self):
        # Site zero is the largest leg. Inexact residuals may be negative.
        ans = estimate((3, 2, 1), 0, [0, 2], 1, next_request=1)
        self.assertEqual(ans.scale, Q(1763, 3025))
        self.assertEqual(ans.values, tuple(Q(x, 1763) for x in (363, 1565, -165)))
        self.assertIsNone(ans.on_miss)
        self.assertEqual(estimate((1, 2, 3), 1, [], 0).scale, Q(1, 2))

    def test_invalid_inputs(self):
        for w in [(0, 0, 1), (-1, 2, 3), (1, 2), (1, "2/0", 3), (1, 2, 3.0)]:
            with self.assertRaises(ValueError):
                estimate(w, 0, [], 2)
        for args in [(-1, [], 1), (0, [3], 1), (0, [], -1), (0, [], 1.5)]:
            with self.assertRaises(ValueError):
                estimate((1, 2, 3), *args)
        with self.assertRaises(ValueError):
            estimate((1, 2, 3), 0, [], 1, next_request=3)


class SamplerTest(unittest.TestCase):
    def test_triangle345_threshold(self):
        # Starting with hole 0, the exact chance of choosing 1 is 698/1069.
        threshold = Q(698, 1069)
        for u, expected in [(threshold - Q(1, 1024), 1), (threshold + Q(1, 1024), 2)]:
            used = 0

            def read(k):
                nonlocal used
                self.assertEqual(k, used or 1)  # Obtain 1, 1, 2, 4, ... new bits.
                used += k
                self.assertLessEqual(used, 1024)
                return int(u * (1 << used)) % (1 << k)

            s = Sampler((1, 2, 3), 0, getrandbits=read)
            self.assertEqual([s.serve(r) for r in (2, 1, 1)], [0, 0, 0])
            self.assertEqual(used, 0)
            self.assertEqual(s.serve(0), expected)
            consumed = used
            self.assertGreater(consumed, 1)
            self.assertEqual(s.serve(0), expected)
            self.assertEqual(used, consumed)
            self.assertEqual((s.initial_hole, s.hole, s.prefix), (0, expected, (2, 1, 1, 0, 0)))

    def test_line_multiple_misses(self):
        # A symmetric first choice, then a forced move on the next miss.
        s = Sampler((0, 1, 1), 0, getrandbits=lambda k: 0 if k == 1 else 1)
        self.assertEqual([s.serve(r) for r in (0, 0, 1, 1)], [1, 1, 2, 2])

    def test_strict_endpoints(self):
        # At depths 1 and 2 one endpoint still touches 1/2. Only depth 4 decides.
        half = Q(1, 2)
        with patch("marginals.estimate") as approximation:
            approximation.return_value.on_miss = ((0, 0), (half, half), (half, half))
            for chunks, expected in [([0, 1, 0], 1), ([1, 0, 3], 2)]:
                source = iter(chunks)
                s = Sampler((0, 1, 1), 0, getrandbits=lambda k: next(source))
                self.assertEqual(s.serve(0), expected)
                self.assertEqual(list(source), [])

    def test_invalid_state_or_source(self):
        s = Sampler((1, 2, 3), 0, getrandbits=lambda k: 1 << k)
        with self.assertRaises(AttributeError):
            s.hole = 1
        with self.assertRaises(ValueError):
            s.serve(3)
        with self.assertRaises(ValueError):
            s.serve(0)
        self.assertEqual((s.hole, s.prefix), (0, ()))


if __name__ == "__main__":
    unittest.main()
