# Quantum Error Correction on Least-Prime-Factor Supports

Pauli Rikula • [Published v3](https://certxiv.org/abs/certxiv:2612.00131v3) • [Paper](paper/quantum-sieve.pdf) • [TeX](paper/quantum-sieve.tex) • [Public record audit](audit/REGISTRY.md)

[Verification draft](revision/quantum-sieve.pdf) • [Draft TeX](revision/quantum-sieve.tex) • [Draft claim targets](revision/claims.json) • [Local replay record](audit/REPLAY.md)

[Coverage and remaining scope](audit/COVERAGE.md) • [Targets for v3 passages](audit/claims.json) • [Signatures, locations and axioms](audit/DECLARATIONS.tsv)

This branch extends [the published proofs](https://github.com/kummahiih/quantum-sieve-verification/tree/1baefa89b7eceb79ac48fecfc4ed6476cc73d911) with a Lean 4.34.0 and Mathlib verification of the numbered results. It has **no new certXiv grade or hosted replay**. The historical article, claim inventory and replay are recorded separately.

For example, [`QS.levels_150_180`](lean/Upgrade/Minima.lean) proves both exact minima for every position radius from 7 to 9 at phase radius 1. On the specified optional masks, recovery needs 150 levels. Mutually orthogonal images of all the original Weyl errors need 180. The proof quantifies over complex words, including nonuniform amplitudes. The independent [Lean enumeration](lean/Upgrade/Counts.lean) and [signed minors](lean/Upgrade/Certificate.lean) check the certificate separately. The original [Python enumeration](certificate.py) supplies no input to Lean.

## Read the formal statements

| Claim | Lean entry point |
|---|---|
| Full occupancy and the integer minimum | [QS.Paper.period_ranges and QS.Paper.integer_minimum](lean/Upgrade/Statements.lean) |
| Full equality classification and obstruction | [QS.Paper.equality_cases](lean/Upgrade/Statements.lean) |
| Unit errors for all primes and the square root obstruction | [QS.Primes.unit_errors and QS.Primes.seven_obstruction](lean/Upgrade/UnitErrors.lean) |
| Integer crossing lattice | [QS.Paper.crossing_lattice](lean/Upgrade/Statements.lean) |
| Alternating selections for arbitrary masks | [QS.Paper.alternating_selection](lean/Upgrade/Statements.lean) |
| Optional minima, cost of orthogonality and Gram rank | [QS.optional_periods and QS.orthogonal_price](lean/Upgrade/Minima.lean) |
| Overlap at the minimum and the quantitative bound | [QS.overlap_classification](lean/Upgrade/Classification.lean) and [QS.Quantitative.quantitative_overlap](lean/Upgrade/Quantitative.lean) |

[Recovery](lean/Upgrade/Weyl.lean) means a linear isometry on the corrupted span that returns the logical bit coherently and sends the error label to a syndrome independent of that bit. [The extension](lean/Upgrade/Decoder.lean) proves the equivalent whole-register formulation and handles arbitrary finite reference systems. Orthogonality of the original labels is a separate predicate. [QS.General.channel_identity](lean/Upgrade/CyclicChannel.lean) and [QS.code_channel](lean/Upgrade/Physical.lean) prove that a fixed decoder recovers every joint logical/reference matrix for trace-preserving Kraus families in the prescribed span. [The converse](lean/Upgrade/Necessity.lean) derives the comparisons from any common trace-preserving decoder correcting each error on the four logical matrix units.

## Reproduce the checks

Use the pinned Lean toolchain with Lake and leanchecker, Python 3.10 or later and Git. From the project root, fetch the Mathlib cache to reduce the build time. Lake resolves the dependency commits from the tracked manifest.

```sh
lake exe cache get
bash check-upgrade.sh
```

[The script](check-upgrade.sh) checks the v3 evidence, the four Python programs and the expected transcripts, builds the default target, runs both axiom audits and replays every local proof module in the Lean kernel. It compares the source list with the imported and replayed modules and checks the tracked type index and passage links against Lean and the manuscript. For only the proof checks, use the following commands.

```sh
lake build
lake env lean -DwarningAsError=true AuditUpgrade.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v LatticeFiltration Upgrade
```

[AuditUpgrade.lean](AuditUpgrade.lean) checks every local theorem constant, including private and generated ones. It rejects local axioms and transitive dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. Kernel replay above covers the two local libraries with the pinned Lean and Mathlib imports.

To regenerate the two local indexes after changing the proofs, first run `lake build`. These commands leave the published inventory untouched.

```sh
lake env lean -DwarningAsError=true audit/Inventory.lean > /tmp/quantum-sieve-types.tsv
python3 -I -S -B audit/index.py /tmp/quantum-sieve-types.tsv --write
```

## Manuscript draft

The revision keeps the theorem statements and updates the proof coverage in §14. It also expands the 40/50 gap argument and the one-lag Parseval pairing. The draft identifies the [tested proof commit](https://github.com/kummahiih/quantum-sieve-verification/tree/723a530f8e72829809d457c7481656d7cbb1c451). To check its passage offsets and build the PDF from the repository root, use the commands below. The TeX file contains its figure and bibliography.

```sh
python3 -I -S -B revision/claims.py
(cd revision && pdflatex -halt-on-error quantum-sieve.tex && pdflatex -halt-on-error quantum-sieve.tex)
```

## Published evidence

The root [claim map](CLAIM_MAP.md), [scope](LEAN_SCOPE.md), [claims](claims.json), [declaration list](DECLARATIONS.tsv), manuscript, scripts and `lean/LatticeFiltration` describe v3. They remain unchanged. The original README and Lake files are in [published-v3](published-v3). Run `python3 -I -S -B audit/check_v3.py` to verify the original manifest against those files and the unchanged sources. To run the original commands in their original directory layout, check out the published commit separately.

```sh
git worktree add --detach ../paper-v3 1baefa89b7eceb79ac48fecfc4ed6476cc73d911
(cd ../paper-v3 && sha256sum -c EVIDENCE.sha256 && bash check-lean.sh)
```

See the [published README](published-v3/README.md) for provenance, acknowledgments and the prior editions. OpenAI Codex contributed to this extension and audit. [Code license](LICENSE-CODE)
