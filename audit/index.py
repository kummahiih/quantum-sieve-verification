"""Reproduce the local theorem index and proposed manuscript links.

Run from the root with the stdout of a successful Inventory.lean invocation.
This checks structural links only. Review the types against COVERAGE.md.
"""
import argparse
import hashlib
import json
from pathlib import Path

MAPPED = {
    "period-ranges": (6847, "QS.Paper.period_ranges"),
    "equality-cases": (6848, "QS.Paper.equality_cases"),
    "crossing-lattice": (6849, "QS.Paper.crossing_lattice"),
    "unit-errors": (6850, "QS.Primes.unit_errors"),
    "alternating-selection": (6851, "QS.Paper.alternating_selection"),
    "optional-periods": (6852, "QS.optional_periods"),
    "orthogonal-price": (6853, "QS.orthogonal_price"),
    "overlap-classification": (6854, "QS.overlap_classification"),
    "compulsory-phase-overlap": (6855, "QS.compulsory_phase_overlap"),
    "orthogonal-lower-bound": (6856, "QS.orthogonal_lower_bound"),
    "three-period-example": (6857, "QS.three_period_example"),
}
# The v3 TeX file is immutable. First and last lines below are inclusive.
EXTRA = [
    ("integer-minimum", 179, 180, "QS.Paper.integer_minimum",
     "All five entries are nonzero integers with zero cyclic lag-one correlation. The least squared length is 11."),
    ("seven-obstruction", 255, 256, "QS.Primes.seven_obstruction",
     "Under full occupancy at q = 7, A = B = 1 and L = 2, recovery implies that the +2 crossing ratio field contains √5."),
    ("levels-150-180", 52, 70, "QS.levels_150_180",
     "For the optional 3 and 5 masks, 7 ≤ A ≤ 9 and B = 1, the least dimensions are 150 for recovery and 180 for orthogonal original images."),
    ("quantitative-overlap", 508, 514, "QS.Quantitative.quantitative_overlap",
     "For optional masks, 7 ≤ A ≤ 9, B ≥ 1 and a correctable positive L < 2w, the maximum positive-frequency overlap satisfies (10)."),
    ("reference-channel", 101, 101, "QS.General.channel_identity",
     "For any positive cyclic register and correctable pair, a single decoder corrects every trace-preserving Kraus family in the Weyl span on joint inputs with arbitrary finite reference."),
    ("coherent-recovery", 99, 99, "QS.General.recovery_iff",
     "For complex periodic words on a positive cyclic register, coherent recovery is equivalent to the mixed zeros and diagonal equalities throughout the difference rectangle."),
]


def require(test, message):
    if not test:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("--write", action="store_true", help="regenerate both tracked outputs")
    args = parser.parse_args()
    header, *rows = args.inventory.read_text(encoding="utf-8").splitlines()
    require(header.split() == ["declaration", "source", "line", "visibility", "axioms", "type"],
            "Unexpected Lean output")
    public = {}
    for row in rows:
        name, path, line, vis, axioms, signature = row.split("\t")
        require(vis in {"public", "private"} and signature and Path(path).is_file(), name)
        require(not axioms or set(axioms.split(",")) <= {"propext", "Classical.choice", "Quot.sound"}, name)
        if vis == "public":
            require(name not in public, f"Duplicate {name}")
            public[name] = {"source": path, "line": int(line)}
    for row in Path("DECLARATIONS.tsv").read_text().splitlines()[1:]:
        name, path = row.split("\t")
        require(public[name]["source"] == path, f"Missing legacy theorem {name}")

    tex = Path("paper/quantum-sieve.tex").read_bytes()
    lines = tex.splitlines(keepends=True)
    old = json.loads(Path("claims.json").read_bytes())
    require({c["claim_key"] for c in old["claims"]} == MAPPED.keys(), "Mapping key mismatch")
    claims = []

    def add(key, key_id, declaration, passage, statement, legacy=None, original=None):
        require(passage and tex.count(passage) == 1, f"Missing or ambiguous passage for {key}")
        start = tex.index(passage)
        original = original or {}
        claims.append(dict(claim_key=key, v3_registry_id=key_id, v3_declaration=legacy,
                           statement=statement, v3_assumptions=original.get("assumptions"),
                           v3_prerequisites=original.get("prerequisites"),
                           v3_references=original.get("supporting_references"),
                           start_byte=start, end_byte=start+len(passage),
                           passage=passage.decode(), lean_declaration=declaration, **public[declaration]))

    for c in old["claims"]:
        key = c["claim_key"]
        add(key, *MAPPED[key], c["passage"].encode(), c["statement"], c["lean_declaration"], c)
    for key, first, last, name, statement in EXTRA:
        add(key, None, name, b"".join(lines[first-1:last]).strip(), statement)
    index = dict(title=old["title"], source_edition=3,
                 manuscript_sha256=hashlib.sha256(tex).hexdigest(),
                 status="Local declaration targets. No new hosted checks asserted.",
                 claims=claims)
    outputs = {"DECLARATIONS.tsv": "\n".join([header, *sorted(rows)]) + "\n",
               "claims.json": json.dumps(index, ensure_ascii=False, indent=2) + "\n"}
    for filename, body in outputs.items():
        path = Path("audit") / filename
        if args.write:
            path.write_bytes(body.encode())
        require(path.read_bytes() == body.encode(), f"Stale {path}")
    print(f"{len(rows)} named theorem entries, {len(MAPPED)} v3 author mappings, "
          f"{len(EXTRA)} additional passages. All targets public.")


if __name__ == "__main__":
    main()
