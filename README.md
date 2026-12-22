# Quantum Error Correction on Least-Prime-Factor Supports

Pauli Rikula · 19 December 2026

**Version 3** · [certXiv:2612.00131v3](https://certxiv.org/abs/certxiv:2612.00131v3) · [Zenodo v3](https://doi.org/10.5281/zenodo.25516976) · [Verification project at `1baefa89b7`](https://github.com/kummahiih/quantum-sieve-verification/tree/1baefa89b7eceb79ac48fecfc4ed6476cc73d911)

The files and replay instructions below cover [version 1](https://doi.org/10.5281/zenodo.25420109), which assumes full occupancy. For the results with vacancies, use the [v3 claim map](https://github.com/kummahiih/quantum-sieve-verification/blob/1baefa89b7eceb79ac48fecfc4ed6476cc73d911/CLAIM_MAP.md) and the verification project linked above.

[Paper](paper/quantum-sieve.pdf) · [LaTeX](paper/quantum-sieve.tex) · [BibTeX](paper/references.bib) · [Chapter CXC](https://github.com/kummahiih/python-lattice-filtration-equations/blob/da67d071801196b5401a5ee95983370b460fcaac/doc/sieve-radius.md)

The [fixed evidence snapshot](https://github.com/kummahiih/python-lattice-filtration-equations/blob/5b76b8ed9bb0b372ec05fbcd1114051938f7e5fe/paper/quantum-sieve/quantum-sieve-validation.zip) cited in Section 9 has exactly the same files covered by EVIDENCE.sha256. This repository adds the manuscript and its source. The paper has an inline bibliography and builds with two runs of pdfLaTeX. The separate BibTeX file is for indexing.

This directory is a complete standalone project. At the repository root, run

```sh
python -I -S -B verify.py
python -I -S -B -m unittest discover -s . -p test_verify.py -v
bash check-lean.sh
sha256sum -c EVIDENCE.sha256
```

The first two commands use Python 3.10 or later and its standard library. The check in [certxiv.json](certxiv.json) runs the first script. Compare with [expected-output.txt](expected-output.txt). The last lines report the controls and a successful run. Any failure raises an exception. All tests are deterministic. No network, data files or Python package installation is needed for either computational check.

The Lean project uses the toolchain pinned in [lean-toolchain](lean-toolchain) and has no external Lean packages. With Lean 4.34.0 and Lake installed, the script builds the project and replays all five local modules, including the import root, with `leanchecker`. The [claim map](CLAIM_MAP.md) lists the hypotheses and the limits of each check. The general theorems are mathematical arguments in the paper.

## What is checked?

A block contains one full cycle of the divisibility tests through a prime q. Each logical word occupies every site whose least prime factor is its specified prime, 3 or q. The verifier marks sites by trial division and compares them with the constructed supports. It tests occupied amplitudes and the vanishing moments of shifted and phase-modulated pairs. It also checks the lattice of crossing products and a six-block recovery lookup. Deliberately changed amplitudes and insufficient period counts provide negative controls.

The examples at q = 5, 7, 11 and 13 use integer combinations of roots of unity. The verifier eliminates redundant powers separately at each prime power. Its tests independently sum traces over conjugates. Neither floating-point tolerances nor random trials enter the decision.

## Provenance

The support rule comes from [Reconstructing Ordered Prime Sieves from Stationary Random-Walk Agreements, version 3](https://github.com/kummahiih/prime-sieve-functions/tree/99f171f802abaf054b9f870d349d0d259cf5821d), Sections 1 and 5. The first two Lean modules come from [chapters CLXXXVIII and CLXXXIX](https://github.com/kummahiih/python-lattice-filtration-equations/tree/d81ac0227174c435a5ac022e2bb5f63692ff391a/lean/LatticeFiltration). The radius and band files accompany chapter CXC. OpenAI's ChatGPT and Codex assisted substantially with the research, proofs, writing and code. Code is distributed under [LICENSE-CODE](LICENSE-CODE). The evidence manifest covers the proof sources, build configuration, verifier, tests, expected output and claim map.
