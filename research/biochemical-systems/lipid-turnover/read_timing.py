"""Reproduce the six integer tables in both Rows.lean files from Figure 3B.

Gregory Bokinsky and Stefan van den Berg, Figshare version 1 (CC BY 4.0),
https://doi.org/10.6084/m9.figshare.27302661.v1.
Run python3.12 read_timing.py ARCHIVE.zip [--json] on the original download.
This offline check reads the archive and both Lean files without writing files.
"""

import argparse
import hashlib
import io
import json
import math
import re
import xml.etree.ElementTree as ET
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from zipfile import BadZipFile, ZipFile

ARCHIVE_SHA256 = "3a0e258ca8195bcd7abd664ccaca74aec7880b30fce3c9056a8798837c77b066"
BOOK_SHA256 = "34ae43f5595754c469357db3f490b68f6f6699e1d3fd77a1214a7d4d4430cb0c"
ROWS_SHA256 = "d24557cdd52bcc31e5ab06a20202a3b9006befba1ecb6099ac93172e7c831ea9"
ROWS = Path(__file__).resolve().parent / "LipidTiming" / "Rows.lean"
WORKBOOK = "Source Data/Figure 3.xlsx"
# Totals in the same integer unit as the ten PG labels in the first row.
MEASURED = 56828490987700001213
AGGREGATE = 58152035388599997000

# Keep the three sheet names exactly as deposited, including "palmitoylate".
SHEETS = {
    "palm": ("palmitate PL", "palmitate feeding (20200217)"),
    "ole": ("palmitoylate PL", "palmitoylate feeding (20210916)"),
    "cis": ("cisvaccenate PL", "cis-vaccenate feeding (20220131)"),
}
MINUTES = {
    "palmA": (-3, -1, 0, 1, 2, 5, 10, 15, 20),
    "palmB": (-5, -3, -1, 0, 1, 2, 5, 10, 15, 20),
    "oleA": (-13, -9, -3, 2, 3, 7, 12, 20, 31, 50),
    "oleB": (-20, -15, -8, 1, 3, 5, 16, 41),
    "cisA": (-23, -13, -9, 3, 5, 9, 13, 18, 30, 41),
    "cisB": (-23, -13, -9, 3, 4, 9, 13, 18, 30, 41),
}
FEATURES = (
    "14:0/16:1",
    "14:0/17:1",
    "14:0/18:1",
    "16:0/16:0",
    "16:0/16:1",
    "16:0/17:1",
    "16:0/18:1",
    "18:1/16:1",
    "18:1/17:1",
    "18:1/18:1",
)
PE_ONLY = ("16:0/19:1", "18:1/19:1")
WITHOUT_SECOND_CHAIN = ("14:0", "16:0", "16:1", "17:1", "18:1", "19:1")
ONE_CHAIN = tuple(
    name for chain in WITHOUT_SECOND_CHAIN for name in (f"{chain}/0:0", f"0:0/{chain}")
)
PANELS = {
    "ten": FEATURES,
    "nine": tuple(f for f in FEATURES if f != "14:0/17:1"),
    "five": tuple(FEATURES[i] for i in (3, 4, 6, 7, 9)),
}

type Row = dict[str, str]
type Vector = tuple[int, ...]


@dataclass(frozen=True)
class Sample:
    """One positive-time sample with independent units removed from PE and PG."""

    row: int
    minute: int
    pe: Vector
    pg: Vector


type Table = dict[str, list[Sample]]


def check(ok: bool, message: str) -> None:
    """Keep checks active under optimized Python."""
    if not ok:
        raise ValueError(message)


def verify_digest(data: bytes, digest: str, name: str) -> None:
    """Verify one input against its known SHA-256 digest."""
    actual = hashlib.sha256(data).hexdigest()
    check(actual == digest, f"{name} SHA-256 mismatch (got {actual})")


def read_sheet(content: bytes, strings: list[str]) -> dict[int, Row]:
    """Resolve shared strings and preserve numeric decimals exactly as stored."""
    result: dict[int, Row] = {}
    for row in ET.fromstring(content).findall("{*}sheetData/{*}row"):
        number = int(row.attrib["r"])
        check(number not in result, f"Duplicate row {number}")
        fields: Row = {}
        for cell in row.findall("{*}c"):
            raw = cell.findtext("{*}v")
            if raw is None:
                continue
            address = cell.attrib["r"]
            column = address.rstrip("0123456789")
            check(address == f"{column}{number}" and column not in fields, address)
            kind = cell.get("t", "n")
            check(kind in ("s", "n"), f"Unexpected cell type at {address}")
            fields[column] = strings[int(raw)] if kind == "s" else raw
        result[number] = fields
    return result


def columns(header: Row, group: str) -> tuple[str, ...]:
    """Match complete diacyl labels, excluding either orientation containing 0:0."""
    found: dict[str, str] = {}
    one_chain: list[str] = []
    for column, label in header.items():
        if not label.startswith(f"{group}("):
            continue
        match = re.fullmatch(r"P[EG]\((\d+:\d+)/(\d+:\d+)\)", label)
        if match is None:
            raise ValueError(f"Unrecognized feature {label}")
        if "0:0" in match.groups():
            one_chain.append("/".join(match.groups()))
            continue
        feature = "/".join(match.groups())
        check(feature not in found, f"Duplicate feature {label}")
        found[feature] = column
    check(sorted(one_chain) == sorted(ONE_CHAIN), f"Unexpected 0:0 labels for {group}")
    expected = (*FEATURES, *PE_ONLY) if group == "PE" else FEATURES
    check(set(found) == set(expected), f"Unexpected diacyl panel for {group}")
    return tuple(found[f] for f in FEATURES)


def canonical(row: Row, labels: tuple[str, ...]) -> Vector:
    """Clear decimal places, then divide by the GCD within this class and row."""
    scaled = [Fraction(row[c]) * 10**13 for c in labels]
    check(all(v > 0 and v.denominator == 1 for v in scaled), "Invalid signal")
    integers = [v.numerator for v in scaled]
    unit = math.gcd(*integers)
    return tuple(n // unit for n in integers)


def read_table(path: Path) -> Table:
    """Verify all control and time labels. Use only strictly positive minutes."""
    data = path.read_bytes()
    verify_digest(data, ARCHIVE_SHA256, "Figshare v1 ZIP")
    with ZipFile(io.BytesIO(data)) as archive:
        content = archive.read(WORKBOOK)
    verify_digest(content, BOOK_SHA256, WORKBOOK)
    table: Table = {}
    with ZipFile(io.BytesIO(content)) as book:
        strings = [
            "".join(item.itertext())
            for item in ET.fromstring(book.read("xl/sharedStrings.xml")).findall(
                "{*}si"
            )
        ]
        sheets = ET.fromstring(book.read("xl/workbook.xml")).findall(
            "{*}sheets/{*}sheet"
        )
        names = [s.attrib["name"] for s in sheets]
        check(names == [s[0] for s in SHEETS.values()], "Unexpected sheet order")
        for index, (prefix, (sheet, label)) in enumerate(SHEETS.items(), 1):
            rows = read_sheet(book.read(f"xl/worksheets/sheet{index}.xml"), strings)
            title = "Figure 3B. Phospholipid pools after " + label
            check(rows[1]["A"] == title, f"Unexpected title for {sheet}")
            check((rows[2]["A"], rows[2]["B"]) == ("sample name MH", "time"), sheet)
            pe, pg = columns(rows[2], "PE"), columns(rows[2], "PG")
            if prefix == "palm":
                check(rows[2]["CL"] == "PG", "Unexpected aggregate label in CL2")
                total = Fraction(rows[6]["CL"]) * 10**13
                signals = sum(Fraction(rows[6][col]) for col in pg) * 10**13
                other_pg = [
                    c
                    for c, name in rows[2].items()
                    if name.startswith("PG(") and c not in pg
                ]
                check(len(other_pg) == 12, "Unexpected number of other PG labels")
                others = sum(Fraction(rows[6][col]) for col in other_pg) * 10**13
                check(abs(total - signals - others) < 5000, "CL6 differs from PG sum")
                check(total == AGGREGATE, "PG aggregate mismatch in CL6")
                check(signals == MEASURED, "PG matched sum mismatch in row 6")
            number = 3
            for letter in "AB":
                name = prefix + letter
                table[name] = []
                first = 2 if name == "palmA" else 1
                for j, minute in enumerate(MINUTES[name], first):
                    row = rows[number]
                    sample = (
                        f"GB {letter}{j:02}"
                        if prefix == "palm"
                        else f"PL-{letter}-{j:02}"
                    )
                    check(row["A"] == sample, f"Unexpected sample at {sheet} A{number}")
                    check(
                        Fraction(row["B"]) == minute,
                        f"Time mismatch at {sheet} B{number}",
                    )
                    if minute > 0:
                        table[name].append(
                            Sample(
                                number, minute, canonical(row, pe), canonical(row, pg)
                            )
                        )
                    number += 1
            check(set(rows) == set(range(1, number)), f"Unexpected row set for {sheet}")
    return table


def literal(vector: Vector) -> str:
    """Render a ten-entry Lean vector in groups of three."""
    chunks = [", ".join(map(str, vector[i : i + 3])) for i in range(0, len(vector), 3)]
    return "![" + ",\n         ".join(chunks) + "]"


def check_lean(table: Table, data: bytes) -> None:
    """Compare every definition including sample order, minutes and fallback."""
    data = data.replace(b"\r\n", b"\n")
    text = data.decode("utf-8")
    for name, samples in table.items():
        sheet = SHEETS[name[:-1]][0]
        rows = f"{samples[0].row}–{samples[-1].row}"
        times = ", ".join(str(s.minute) for s in samples)
        lines = [
            f"/-- {sheet}, rows {rows}, minutes {times}. -/",
            f"def {name}Ints : ℕ → Integers",
        ]
        for i, s in enumerate(samples):
            lines.extend(
                [f"  | {i} =>", f"    ⟨{literal(s.pe)},", f"     {literal(s.pg)}⟩"]
            )
        lines.extend(
            [
                "  | _ => ⟨fun _ => 0, fun _ => 0⟩",
                "",
                f"def {name} (t : ℕ) : Row (Fin 10) := ({name}Ints t).read",
            ]
        )
        check(
            text.count("\n".join(lines)) == 1,
            f"Rows.lean data block mismatch for {name}",
        )
    verify_digest(data, ROWS_SHA256, "Rows.lean (LF)")
    other = ROWS.parent.parent / "LipidPanel" / "Rows.lean"
    check(
        other.read_bytes().replace(b"LipidPanel", b"LipidTiming") == data,
        "Mismatch between the two Rows.lean files",
    )
    check(sum(table["palmA"][0].pg) == MEASURED, "PG first-row unit mismatch")
    aggregate = ROWS.with_name("Aggregate.lean").read_text(encoding="utf-8")
    for term, value in (("measuredPG", MEASURED), ("aggregatePG", AGGREGATE)):
        check(
            aggregate.splitlines().count(f"def {term} : ℝ := {value}") == 1,
            f"Aggregate.lean mismatch for {term}",
        )


def shares(vectors: list[Vector]) -> dict[str, int | str]:
    """Summarize the signal share of the label omitted from the nine-feature panel."""
    i = FEATURES.index("14:0/17:1")
    ratios = [Fraction(v[i], sum(v)) for v in vectors]
    return {
        "minimum": str(min(ratios)),
        "maximum": str(max(ratios)),
        "smallest_count": sum(v[i] == min(v) for v in vectors),
        "rows": len(vectors),
    }


def report(table: Table, as_json: bool) -> None:
    """Give exact fractions in JSON and rounded percentages for reading."""
    samples = [s for series in table.values() for s in series]
    minutes = [t for series in MINUTES.values() for t in series]
    negative, zero = sum(t < 0 for t in minutes), minutes.count(0)
    check((negative, zero, len(samples)) == (17, 2, 38), "Sample count mismatch")
    cells = {key: 2 * len(samples) * len(features) for key, features in PANELS.items()}
    groups = {
        sheet: table[prefix + "A"] + table[prefix + "B"]
        for prefix, (sheet, _) in SHEETS.items()
    }
    groups["all"] = samples
    ranges = {
        group: {"PE": shares([s.pe for s in rows]), "PG": shares([s.pg for s in rows])}
        for group, rows in groups.items()
    }
    series = {
        name: {
            "sheet": SHEETS[name[:-1]][0],
            "rows": [s.row for s in rows],
            "minutes": [s.minute for s in rows],
            "excluded_minutes": [t for t in MINUTES[name] if t <= 0],
        }
        for name, rows in table.items()
    }
    definition = (
        "14:0/17:1 signal / sum of ten matched diacyl signals per class and sample"
    )
    if as_json:
        print(
            json.dumps(
                {
                    "archive_sha256": ARCHIVE_SHA256,
                    "workbook_sha256": BOOK_SHA256,
                    "rows_lf_sha256": ROWS_SHA256,
                    "negative_rows": negative,
                    "zero_rows": zero,
                    "positive_rows": len(samples),
                    "series": series,
                    "pe_only": PE_ONLY,
                    "excluded_paired_labels": ONE_CHAIN,
                    "panels": PANELS,
                    "cells": cells,
                    "share_definition": definition,
                    "shares": ranges,
                    "palmA_minute_one_pg_sum_over_CL6": str(
                        Fraction(MEASURED, AGGREGATE)
                    ),
                },
                indent=2,
            )
        )
        return
    print(
        "Verified the Figshare v1 ZIP, Figure 3.xlsx "
        f"and {len(table)} complete Rows.lean blocks."
    )
    print(f"Checked and excluded {negative} negative-time and {zero} time-zero rows.")
    print(f"Excluded {len(ONE_CHAIN)} further matched labels containing 0:0.")
    print("PE-only labels without a matching PG column", ", ".join(PE_ONLY))
    for name, details in series.items():
        print(f"{name} ({details['sheet']}) minutes {details['minutes']}")
    print(f"{len(samples)} positive-time rows. Matched diacyl cells by panel", cells)
    print("Palmitate A, minute 1, matched PG sum / CL6", f"{MEASURED/AGGREGATE:.6%}")
    print(definition)
    print("  Sheet and class | share range | rows with smallest signal")
    for group, by_class in ranges.items():
        for label, stats in by_class.items():
            low, high = Fraction(stats["minimum"]), Fraction(stats["maximum"])
            print(
                f"  {group} {label}  {low:.6%}–{high:.6%}"
                f"  {stats['smallest_count']}/{stats['rows']}"
            )


def main() -> None:
    """Check all sources before emitting any report."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="Original source data ZIP")
    parser.add_argument(
        "--json", action="store_true", help="Print exact machine-readable results"
    )
    args = parser.parse_args()
    try:
        table = read_table(args.archive)
        check_lean(table, ROWS.read_bytes())
        report(table, args.json)
    except (OSError, ValueError, KeyError, BadZipFile, ET.ParseError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
