# Quantum Error Correction on Least-Prime-Factor Supports

Pauli Rikula · Version 2 · 19 December 2026

[Paper](paper/quantum-sieve.pdf) · [LaTeX](paper/quantum-sieve.tex) · [BibTeX](paper/references.bib) · [Claim map](CLAIM_MAP.md) · [Lean declaration index](DECLARATIONS.tsv)

One logical qubit occupies two disjoint classes on a circle. Each period has 30 sites for the classes of 3 and 5. At shift radii 7–9 and phase radius B, optional occupancy allows exact recovery in 3B+2 periods. Requiring orthogonal images of the original Weyl errors takes 4B+2 periods. The error Gram matrix has full rank in both cases. This package accompanies a mathematical paper and includes no hardware claims.

## Reproduce the result

Use Python 3.10 or later and the pinned Lean 4.34.0 toolchain including Lake and leanchecker. There are no external packages. Run at this directory level.

```sh
sha256sum -c EVIDENCE.sha256
python -I -S -B verify.py > original.log
diff -u expected-output.txt original.log
python -I -S -B run_unit_checks.py
python -I -S -B check_optional.py > optional.log
diff -u expected-optional.txt optional.log
bash check-lean.sh
```

The Python scripts also run directly without redirection. The three entries in certxiv.json correspond to the full-occupancy checks, the seven independent unit tests, and the optional-occupancy checks. The Lean script builds the project and replays all 14 local modules including the import root. It also runs audit.lean to list the logical dependencies of all 241 public theorems. This is a count of declarations, including helpers. It does not measure how many complete paper theorems are formalized.

For the strongest new statement start with SupportPrice.raw_compulsory_overlap in [SupportPrice.lean](lean/LatticeFiltration/SupportPrice.lean). See [CLAIM_MAP.md](CLAIM_MAP.md) for all assumptions, including the elementary facts used to specialize to the complex circle. The recovery interpretation and portions of the analytic proofs are written mathematics.

The manifest covers the evidence independently of the paper, which quotes its digest. To rebuild the PDF, run pdfLaTeX twice on paper/quantum-sieve.tex with a TeX Live installation including Palatino and Latin Modern fonts. All citations are inline in the source.

## Provenance

[Version 1](https://doi.org/10.5281/zenodo.25420109) studied full occupancy. The [original companion](https://github.com/kummahiih/quantum-sieve-verification/tree/0b5d03830f61150fe61dc1db9d5adef9e6e79433) preserves that evidence. The first-divisor rule comes from [Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements, version 3](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d). The four original Lean modules and the original Python verifier are unchanged. Version 2 adds the optional-support results, nine proof modules, a separate exact verifier, an isolated unit-test launcher and the declaration index.

The author proposed studying quantum error correction using ordered prime-sieve reduction. OpenAI’s ChatGPT and Codex contributed substantially to the mathematics, proofs, writing, literature review, code and formalization. The code license remains in [LICENSE-CODE](LICENSE-CODE).
