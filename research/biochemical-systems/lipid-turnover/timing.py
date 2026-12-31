"""Test one pair of timing and source limits on the first palmitate series.

Recompute the observed contrast after verifying all six source tables.
Inputs can be decimals or rational numbers. The final strict comparison
uses fractions, independently of the rounded thresholds printed for reading.
"""

import argparse
from fractions import Fraction
from math import sqrt
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import BadZipFile

from read_timing import AGGREGATE, MEASURED, ROWS, Sample, check, check_lean, read_table


def parse_fraction(text: str) -> Fraction:
    """Parse a finite rational supplied on the command line."""
    try:
        return Fraction(text)
    except (ValueError, ZeroDivisionError) as error:
        raise argparse.ArgumentTypeError(
            f"Expected a finite fraction, got {text!r}"
        ) from error


def retention_ceiling(error: Fraction, spread: Fraction) -> Fraction:
    """Additional conditional upper bound from the first aggregate PG reading."""
    check(0 <= error < 1 and spread > 0, "Invalid error or response spread")
    k = (1 + error) / (1 - error)
    return (
        Fraction("0.263") * k**5 * (1 + spread * (k * AGGREGATE - MEASURED) / MEASURED)
    )


def contrast_at(sample: Sample) -> Fraction:
    """Compare 16:0/16:0 to 14:0/17:1 within PE, then divide by the PG ratio."""
    return Fraction(sample.pe[3] * sample.pg[1], sample.pe[1] * sample.pg[3])


def compatible(
    contrast: Fraction, error: Fraction, timing: Fraction, source: Fraction
) -> bool:
    """Evaluate the strict fourth-power test in Palm.sharp on this series."""
    check(0 <= error <= Fraction("0.03"), "The proved range is 0 through 0.03")
    check(timing >= 1 and source >= 1, "Both factors must be at least one")
    factor = (1 + error) / (1 - error)
    combined = (timing * source + 1) / (timing + source)
    return contrast < (factor * combined) ** 4


def cutoffs(contrast: Fraction, error: Fraction) -> tuple[float, float]:
    """Approximate the one-factor and common-factor infima for this series."""
    one = sqrt(sqrt(float(contrast))) * float((1 - error) / (1 + error))
    return one, one + sqrt(one * one - 1)


def main() -> None:
    """Run the verified-table calculation for the chosen sensitivity limits."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="Original source data ZIP")
    parser.add_argument(
        "--error", type=parse_fraction, default=Fraction(), help="0 to 0.03"
    )
    parser.add_argument(
        "--timing",
        type=parse_fraction,
        default=Fraction(2),
        help="Inflow density limit D",
    )
    parser.add_argument(
        "--source",
        type=parse_fraction,
        default=Fraction(2),
        help="Incoming range limit H",
    )
    parser.add_argument(
        "--spread",
        type=parse_fraction,
        help="Separate bound with measured/remaining mean response ratio at most J",
        metavar="J",
    )
    args = parser.parse_args()
    try:
        table = read_table(args.archive)
        check_lean(table, ROWS.read_bytes())
        early, late = table["palmA"][1], table["palmA"][5]
        contrast = contrast_at(early) / contrast_at(late)
        fits = compatible(contrast, args.error, args.timing, args.source)
        one, both = cutoffs(contrast, args.error)
        ceiling = (
            retention_ceiling(args.error, args.spread)
            if args.spread is not None
            else None
        )
    except (OSError, ValueError, KeyError, BadZipFile, ET.ParseError) as error:
        parser.error(str(error))
    print("First palmitate series, ten labels, six samples")
    for row in (early, late):
        print(f"  Minute {row.minute}  PE / PG contrast {float(contrast_at(row)):.9f}")
    print(f"  Exact contrast ratio {contrast}")
    other = table["palmB"]
    print(
        "  Descriptive contrast in series B",
        f"{float(contrast_at(other[1]) / contrast_at(other[5])):.6f}",
    )
    for name in ("palmA", "palmB"):
        row = table[name][1]
        print(f"  {name} minute 2, PG 14:0/17:1 share {row.pg[1]/sum(row.pg):.6%}")
    print(f"  Relative radius {args.error}, D = {args.timing}, H = {args.source}")
    print(f"  Infimum with one limit and the other free  ~{one:.6f}")
    print(f"  Infimum for D = H                         ~{both:.6f}")
    print("  The exact boundary is excluded.")
    print("  Verdict for the specified pair", "COMPATIBLE" if fits else "EXCLUDED")
    print(
        "Under the stated model with unknown gains and unrestricted hidden remainder."
    )
    print("Retention is common within each gap and strictly between zero and one.")
    if ceiling is not None:
        print(
            "Additional necessary bound only, assuming CL6 covers the entire PG class."
        )
        if ceiling >= 1:
            print("The additional bound is at least one and gives no restriction.")
            return
        print("Maximum average response ratio J", args.spread)
        print(
            "Minute 1 to 20 retention no higher than",
            str(ceiling),
            f"(~{float(ceiling):.4f})",
        )


if __name__ == "__main__":
    main()
