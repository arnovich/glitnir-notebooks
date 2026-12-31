"""Boundary checks for the exact palmitate comparison."""

import argparse
import unittest
from fractions import Fraction

from read_timing import Sample
from timing import compatible, contrast_at, cutoffs, parse_fraction, retention_ceiling


class TestTiming(unittest.TestCase):
    """Use rational numbers, including at the strict decision boundary."""

    def test_strict_boundary(self) -> None:
        """At D=H=2 the combined factor is exactly 5/4."""
        tie = Fraction(5, 4) ** 4
        low = tie - Fraction(1, 10**80)
        self.assertFalse(compatible(tie, Fraction(), Fraction(2), Fraction(2)))
        self.assertTrue(compatible(low, Fraction(), Fraction(2), Fraction(2)))
        self.assertTrue(compatible(tie, Fraction("0.03"), Fraction(2), Fraction(2)))

    def test_symmetric_endpoints(self) -> None:
        """Check endpoints for the limiting case of a tie."""
        q, ceiling = cutoffs(Fraction(5, 4) ** 4, Fraction())
        self.assertEqual(q, 1.25)
        self.assertEqual(ceiling, 2.0)

    def test_calibration(self) -> None:
        """Normalize the two classes independently within one sample."""
        row = Sample(7, 2, (2, 4, 9, 6), (3, 5, 8, 8))
        more = Sample(7, 2, (4, 8, 18, 12), (9, 15, 24, 24))
        self.assertEqual(contrast_at(row), Fraction(15, 16))
        self.assertEqual(contrast_at(row), contrast_at(more))

    def test_input(self) -> None:
        """Reject undefined rational inputs cleanly."""
        self.assertEqual(parse_fraction("3/2"), Fraction(3, 2))
        with self.assertRaises(argparse.ArgumentTypeError):
            parse_fraction("1/0")

    def test_aggregate(self) -> None:
        """Bound the recorded-sum example with exact rational arithmetic."""
        for digits, limit in [(0, "0.325"), (1, "0.419"), (2, "0.531")]:
            ceiling = retention_ceiling(Fraction(digits, 100), Fraction(10))
            self.assertLess(ceiling, Fraction(limit))
            self.assertGreater(ceiling, Fraction(limit) - Fraction("0.001"))
        self.assertLess(retention_ceiling(Fraction(0), Fraction(38)), Fraction("0.5"))

    def test_parameter_rejection(self) -> None:
        """The sharp equivalence covers a bounded stress range."""
        for err, timing, source in (
            ("-1", "2", "2"),
            ("0.0301", "2", "2"),
            ("0", "0.999", "2"),
            ("0", "2", "0"),
        ):
            with self.assertRaises(ValueError):
                compatible(
                    Fraction(4), Fraction(err), Fraction(timing), Fraction(source)
                )


if __name__ == "__main__":
    unittest.main()
