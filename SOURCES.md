# Source passages for Quantum Error Correction on Least-Prime-Factor Supports

The keys below match [the bibliography](paper/references.bib). Page numbers refer to the editions specified next to the PDF links. Each entry identifies what the source supplies and where the sieve argument begins.

## What recovery requires

**`kl` · Knill and Laflamme.** [Theorem 3.2, p. 13, equations (19)–(20)](https://arxiv.org/pdf/quant-ph/9604034#page=13) (arXiv:quant-ph/9604034v1). For each pair of errors, the two logical diagonal entries of the error product agree, and the cross entries vanish. The common diagonal value can be nonzero. Section 2 applies these conditions to the differences of the original Weyl operators.

**`god` · Gottesman.** [Pages 2–3, paragraphs after equations (2) and (3)](https://arxiv.org/pdf/quant-ph/9604038#page=2) (arXiv:quant-ph/9604038v2). Page 2 defines nondegeneracy through injectivity of the error-to-ancilla map. Page 3 explicitly allows two errors acting on the same logical word to yield nonorthogonal states even for a nondegenerate code. This is the distinction between an invertible Gram matrix and an orthogonal family in Section 11.

**`ckz` · Choi, Kribs and Życzkowski.** [Page 4, equations (15)–(18) and Theorem 3(ii)(a)](https://arxiv.org/pdf/quant-ph/0511101#page=4) (arXiv:quant-ph/0511101v2). For two unitary errors one can reduce to the identity and a relative unitary W. For W on four dimensions with four distinct eigenvalues, the only scalar λ admitting a rank-two compression PWP = λP is where the two diagonals of the spectral quadrilateral meet.

The Gram conclusion in Section 13 follows directly. The intersection is interior to the disk, and it is zero exactly when both diagonals are diameters. Otherwise the two unweighted error images have a Gram matrix with unit diagonal, nonzero off-diagonal entries λ and its conjugate, and determinant 1 − |λ|² > 0. This example already forces overlap for a fixed pair of operators.

**`li` · Li and coauthors.** The journal article is [*Phase-engineered bosonic quantum codes*](https://doi.org/10.1103/PhysRevA.103.062427), Physical Review A **103**, 062427 (2021). The [preprint abstract](https://arxiv.org/pdf/1901.05358#page=1) (arXiv:1901.05358v1, p. 1) appears under the title *Designing good bosonic quantum codes via creating destructive interference*. The authors adjust phases to reduce overlaps between error states. Section 13 cites this as a design precedent.

## Separation, moments and alternating signs

**`klv` · Knill, Laflamme and Viola.** [Page 3, proof of Theorem 4 around equation (5)](https://arxiv.org/pdf/quant-ph/9908066#page=3) (arXiv:quant-ph/9908066v1). The authors partition a classical code basis into disjoint groups. They use square roots of convex weights as amplitudes so the groups agree on diagonal error data. In Section 9 the two allowed residue sets are fixed in advance.

**`mo` · Movassagh and Ouyang.** [Page 7, Lemmas 1 and 2](https://arxiv.org/pdf/2012.01453#page=7) (arXiv:2012.01453v3). Lemma 1 uses a nonzero real kernel vector to match expectations of diagonal Pauli operators. Lemma 2 combines this with a classical minimum-distance condition and a size bound. Section 9 derives cyclic separation for short registers from a unique-crossing hypothesis.

**`os` · Olarte and Santos.** [Page 5, Section 2.3, first two paragraphs](https://arxiv.org/pdf/1906.05764#page=5) (arXiv:1906.05764v1). For equally spaced points on the trigonometric moment curve in dimension d, the signed circuits split any d + 2 ordered vertices into odd and even positions, up to reversing all signs. Take the ambient vertices to be the N register sites and d = 2w − 2 with w > 1. The selected 2w vertices need not themselves be equally spaced. Section 9 derives the signs and weights by interpolation.

## Finite codes and arithmetic

**`pir` · Pirandola and coauthors.** [Pages 2–3, Sections II.B–C, equations (15)–(16)](https://arxiv.org/pdf/0705.1099#page=2) (arXiv:0705.1099v3). Equation (15) gives the six uniform and alternating amplitudes used across blocks. Equation (16) concerns shifts of one kind at a time.

**`gkp` · Gottesman, Kitaev and Preskill.** [Page 3, equation (17)](https://arxiv.org/pdf/quant-ph/0008040#page=3) (arXiv:quant-ph/0008040v3). The finite code with logical dimension 2 and spacings 2A + 1 and 2B + 1 uses 2(2A + 1)(2B + 1) levels. Its supports are unrestricted, so this is a comparison outside the sieve optimization.

**`conrad` · Keith Conrad.** [*Linear independence of characters*, Section 3, p. 2, footnote 1 to Example 3.2](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf#page=2), undated online notes, 16-page edition consulted 19 December 2026. The footnote states the normal-basis criterion for primitive roots of unity of squarefree order and points elsewhere for a proof. Section 8 supplies its own spanning and dimension argument for the direction used here.
