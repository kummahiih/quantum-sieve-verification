# Quantum Error Correction on Least-Prime-Factor Supports

Pauli Rikula · Version 3 · 19 December 2026

[Paper](paper/quantum-sieve.pdf) · [LaTeX](paper/quantum-sieve.tex) · [References](paper/references.bib) · [Source passages](SOURCES.md) · [Claim map](CLAIM_MAP.md) · [Claim statements](claims.json)

For position radii 7–9 and phase radius B ≥ 1, exact recovery on the two prescribed supports with vacancies takes 3B+2 periods of 30 levels. Distinguishing every original Weyl error requires 4B+2 periods. At B = 1 this is the difference between 150 and 180 levels. The comparison keeps the two least-prime-factor classes fixed. Section 1 gives an unrestricted code for comparison.

## Check the limits of the claim

The two statements in Section 14 repeat every hypothesis so either can be read independently. In the formal development, [SupportPrice](lean/LatticeFiltration/SupportPrice.lean) gives the underlying implications. [SupportScope](lean/LatticeFiltration/SupportScope.lean) specializes them to the position radii where the minima differ and checks a small-radius example.

| Start here | What to look for |
| --- | --- |
| [Scope and formal inputs](LEAN_SCOPE.md) | Exact Lean types, the two masks, comparison equations and the angular inequality for complex numbers |
| [Three-period example](lean/LatticeFiltration/SupportScope.lean) | At A = B = 1, three periods suffice with zero nonconstant phase moments. This explains the radius restriction. |
| [150-level table](certificate-150.txt) | All 15 candidate supports, position-dependent counts, row selections and nonzero residues of their minors |
| [Independent calculation](certificate.py) | Gap counts, explicit determinant expansion and the three-period example |
| [Optional occupancy](check_optional.py) · [Expected output](expected-optional.txt) | Support enumeration, 1,274 packing tests, example overlaps and ranks |
| [Declaration index](DECLARATIONS.tsv) | Fully qualified names and source paths for all 244 public theorems, including helper lemmas |

## Reproduce the results

Use Python 3.10 or later and the pinned Lean 4.34.0 toolchain including Lake and leanchecker. No third-party Python packages or external Lean libraries are required. Run the following in the extracted project root.

```sh
sha256sum -c EVIDENCE.sha256
python -I -S -B verify.py > original.log
diff -u expected-output.txt original.log
python -I -S -B run_unit_checks.py
python -I -S -B check_optional.py > optional.log
diff -u expected-optional.txt optional.log
python -I -S -B certificate.py > table.log
diff -u certificate-150.txt table.log
bash check-lean.sh
```

The four entries of certxiv.json run the Python programs. The test launcher runs nine unit tests. The Lean script performs a build, replays all 15 modules including the import root, and emits the axiom dependencies of each declaration. The count of declarations includes intermediate lemmas. The quantum recovery argument, complex specialization and parts of the general proofs remain written mathematics.

The manifest covers the evidence independently of the paper. Its SHA-256 prefix appears in Section 14. The claim list records exact excerpts from the manuscript. It is an index for readers, with no external verification status implied. To rebuild the PDF, run pdfLaTeX twice on paper/quantum-sieve.tex from the paper directory using the local filename. Use a TeX Live installation including TikZ, Palatino and Latin Modern fonts. All citations and the diagram are included in the source.

## Provenance

[Version 1](https://doi.org/10.5281/zenodo.25420109) studied full occupancy. [Version 2](https://certxiv.org/abs/certxiv:2612.00131v2) introduced the optional-support results. Its [verification project](https://github.com/kummahiih/quantum-sieve-verification/tree/99fe650c9f5c9729621451a9b3afc3edd923639c) preserves those proofs. Version 3 makes the scope explicit in the standalone statements, adds the normalized counterexample and two conditional corollaries in Lean, and makes the 150-level calculation independently inspectable. The first-divisor rule comes from [Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements, version 3](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d).

The author proposed studying quantum error correction using ordered prime-sieve reduction. OpenAI’s ChatGPT and Codex contributed substantially to the mathematics, proofs, writing, literature review, code and formalization. See [the code license](LICENSE-CODE).
