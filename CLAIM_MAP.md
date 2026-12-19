# Evidence for Quantum Error Correction on Least-Prime-Factor Supports

Sections 2–8 use the full prescribed supports of equation (1). Sections 9–12 allow sites to be vacant. Both models normalize the two words separately. Theorems 5–8 below refer to the new sections. The word “orthogonal” refers to the images of the specified original errors, with no change of error basis.

## Scope of the two lower-bound statements

Take q = 5, integer radii 7 ≤ A ≤ 9 and B ≥ 1 and a positive integer L. On 30L cyclic sites, normalized U and V may leave vacancies within classes 3 and 5 respectively. They satisfy all the Knill–Laflamme comparisons for the joint Weyl rectangle. Under these assumptions the first two rows are implications. Each precise statement repeats its own domain in [claims.json](claims.json) and Section 14. See [the complete hypotheses and the complex specialization](LEAN_SCOPE.md).

| Result | Declaration in [SupportScope.lean](lean/LatticeFiltration/SupportScope.lean) | Underlying argument |
| --- | --- | --- |
| With L < 4B + 2, some phase difference d with 0 < ∣d∣ ≤ 2B gives equal nonzero self overlaps. | `SupportScope.compulsory_phase_overlap` | `SupportPrice.raw_compulsory_overlap` with radius and length bounds specialized. |
| If all tested nonconstant phase moments of V vanish, L ≥ 4B + 2. | `SupportScope.orthogonal_lower_bound` | `SupportPrice.raw_orthogonal_bound` under the same specialization. The lemma supplies a lower bound. Section 10 gives a construction. |
| At A = B = 1, three periods give mutually orthogonal images with gaps allowed. | `SupportScope.three_period_example` | `SupportFourier.sparse_orthogonal`, the circle on 90 sites, and a scale c with 3c times its conjugate equal to one. The example falls outside the range of the first two rows. |

## Full occupancy

| Claim | Lean 4.34.0 declarations in `lean/LatticeFiltration/` | Exact finite checks in `verify.py` | Written argument |
| --- | --- | --- | --- |
| Section 2, recovery | `QuantumSieve.sieve_sites`, `QuantumSieve.stays_in_cell`, `QuantumSieve.separated` | `decoder` and `six_periods` check all 63 occupied residue and frequency pairs at 6, 7 and 11 periods. | The correction criterion, the Fourier transform, the coherent isometry and the application to a reference system. |
| Theorem 1, lower bounds | `SieveBands.first_bound` assumes a periodic transform, some nonzero coefficient and the tested zeros. `SieveRadius.differences`, `SieveRadius.obstruction_sites` and `SieveRadius.cell_indices` give the lags. | `radius_checks` enumerates the three decisive pairs for six periods. | Fourier inversion supplies the hypotheses. Orthogonality of three modulation spaces gives the second bound. |
| Six-period obstruction | `SieveRadius.alternating_iff`, `SieveRadius.proportional` and `SieveRadius.forced_overlap` over a characteristic-zero field. | `six_periods` computes six ranks and the alternating generator. | See the specialization below. |
| Theorem 1, upper bounds | `SieveBands.band_slot`, `SieveBands.chirp`, `SieveBands.unique_cross`, `SieveBands.second_shift` and `SieveRadius.short_shifts`, `SieveRadius.carry`, `SieveRadius.block_sums` | `radius_checks` tests radii (4,1), (14,0), (14,1), (14,2), including nonflat modulated cases. | The factorization by block and the complex sums over characters. |
| Proposition 1 | `SieveRadius.row_lattice`, `SieveRadius.row_norm`, `SieveRadius.row_minimum` and `SieveRadius.row_attains` | Enumeration below 11 and an attaining integer row. | The cost is for a repeated integer row before normalization. |
| Theorem 2 | `SieveBands.stabilizer` for translations of the frequency interval. `SieveBands.saturation_lags` gives a selection of lags in the radius-14 case. | `radius_checks` tests the constructed words, including unequal diagonal overlaps at lag 30. | The classification, its converse, all orthogonal-complement arguments and the general impossibility result. |
| Theorem 3 and Proposition 2 | `SievePeriods.crossings`, `SievePeriods.two_cubics`, `SievePeriods.cross_seven`, `SievePeriods.diagonal_factors`, `SievePeriods.full_support` | `sample`, `check_supports` and `failures` test primes 5, 7, 11 and 13. `negative_controls` includes flat codes that fail. | Vandermonde bound, quadratic field necessity, character sums and all-prime constructions. |
| Theorem 4 and its metric consequences | `SievePeriods.two_blocks`, `SievePeriods.three_blocks`, `SievePeriods.repeated_root_lattice` and `SievePeriods.root_gram` for the supplied equations or forms. `SievePeriods.full_cost` and `SievePeriods.signs_attain` hold for arbitrary row lengths. | `crossing_lattice` computes nullities, difference bases, Gram entries, determinants and balanced rows at 7, 11 and 13. | The squarefree basis, derivation of the equations, general lattice identification and determinant recurrence. |

## How to apply the field lemma

For six blocks, let `u` be the complex conjugate of the class-3 vector at residue 3, `x` the class-5 vector at 5, `y` the class-5 vector at 25 one block earlier, and `z` the conjugate of `x`. Take the sixth root of unity with positive imaginary part. Its square is that root minus one. The two conjugated product rows meet the five polynomial equations because the tested frequencies occur with both signs. The hypotheses require `u` nowhere zero, `y` nonzero at zero and the pairing of `z` and `x` nonzero. Full occupancy and a positive squared norm give these hypotheses. The resulting nonzero pairing of `z` and `y` contradicts the lag-10 test.

## Optional occupancy

The imports in lean/LatticeFiltration.lean include every proof module. DECLARATIONS.tsv lists all public theorem names and source paths. An entry certifies its Lean type with the hypotheses shown there. The paper's eight theorem statements include additional mathematical reasoning. The following table identifies the strongest starting points for inspection.

| Claim | Kernel-checked declarations | Inputs and scope |
| --- | --- | --- |
| Theorem 5, short separation | SupportFourier.short_cross, five_separation, five_ten | The field, weight conjugation, support rule, frequency interval, period length and tested sums are explicit. The first result uses unique crossings. For the two masks the residue arithmetic is checked. |
| Theorem 5, alternation | SupportAlternation.changes_of_moments, packing_of_moments | Signed masses, their moments, ordered lifted sites, separation and local half-angle sign facts enter as hypotheses. Lean proves the sign product, frequency count and extraction of an alternating sublist including its closing gap. |
| Theorem 5, sufficiency | SupportInterpolation.signed_moments, first_omitted, product_moments, alternating_weight, normalized_moments | The algebraic interpolation identity holds for any distinct nonzero field nodes. The factorization and sine signs enter explicitly for the geometric specialization. Splitting the signed coefficients and taking the physical square roots are interpreted in the text. |
| Theorem 6, lower bounds | SupportAlternation.period_bounds_of_moments, SubsetGaps.cycle_bounds | The first result derives all three bounds from moments and separation on ordered lifted sites. The second uses a separated chain directly. The short-length and long-length cases are joined in prose. |
| Theorem 6, constructions | SubsetGaps.first_placement, middle_placement, SupportFourier.sparse_orthogonal, orthogonal | The placements are exact integer chains for every B. The last two theorems check the complete unnormalized overlap rectangles for L=w through A=6 and L=2w through A=14. The middle placement uses the separate interpolation argument. |
| Theorem 7, compulsory overlap | SupportPrice.raw_compulsory_overlap, minimum_overlap | Start with normalized periodic words on the prescribed masks, the mixed sums and matching diagonal sums. The result gives a nonzero signed phase difference with equal nonzero diagonal overlaps. See the field assumptions below. |
| Theorem 7, orthogonal lower bound | SupportPrice.raw_orthogonal_bound, zero_phase_bound | For A at least 7, vanishing of the tested nonzero phase moments forces L at least 2w. The separate B=0 result uses no angle endpoint assumption. The upper bound is SupportFourier.orthogonal. |
| Theorem 7, geometry | SupportQuadrature.covering_bound, SupportObstruction.periodic_pattern, forced_moment | A positive quadrature rule cannot miss the closed angular interval specified in the theorem. The period pattern and both-sign moment contradiction are then derived on the lifted integer register. |
| Theorem 7, rank | SupportGram.off_shift, phase_kernel, SupportInterpolation.band_independent | The first lemma derives vanishing for all nonzero tested shift differences from the two masks and equality. The second derives a trivial kernel from positive masses on at least w distinct sites. The third handles the character columns. Counting the sites and assembling the Gram blocks are explained in the paper. |
| Theorem 8, equality | SupportFourier.rigid_cross, SupportRigidity.separated_layout, offset_moments, alternating_products, two_carries, single_carry | Fourier rigidity at 2w, both shift arithmetic and the paired sign argument are formal. The last theorem assumes the paired real Parseval identity and positivity of its coefficients. The case split, Parseval and actual cosine estimates remain written arguments. |

### How to read the main Lean result

Use the field of complex numbers, its ray of nonnegative real elements and complex conjugation. In SupportPrice.Circle use the character exp(2πij/(30L)). For B at least one take the two endpoints exp(±iπ/w). The Endpoint structure records their inverse and conjugation identities and the strict cosine comparison when a site lies outside the closed central arc. The elementary analytic facts that these objects meet the structures are supplied in the paper. Lean derives the mesh bound and the obstruction from these local data. Neither bound is postulated in raw_compulsory_overlap.

The formal covering proof uses the equivalent endpoint polynomial with coefficients proportional to sin(kπ/w). Its recurrence puts the mass on roots of minus one under the closed-gap hypothesis. Exact moments then require every such root. The paper uses a slightly enlarged test angle in order to give the quantitative bound in equation (10). The explicit numerical lower bound on the overlap, the equivalence to physical recovery, and the general Hilbert-space argument remain written proofs.

### Exact finite replay

check_optional.py exhausts the 1,274 triples with 1 ≤ A ≤ 14, 0 ≤ B ≤ 6 and 1 ≤ L < 2w. Its dynamic program tests the alternating criterion, including the cyclic closing gap. This relies on Theorem 5 to interpret packing as feasibility. The construction checks clear a Vandermonde denominator, sum integer polynomials and test the individual moments modulo the relevant cyclotomic polynomial. The two irregular examples of Theorem 8 are tested for B from 1 to 4.

An independent obstruction at N = 150 counts all supports passing three necessary conditions. It then rules out every candidate for orthogonality using nonzero minors in a finite field. Reduction is applied only to roots of unity and integer coefficients. The program checks primality, the multiplicative order and the cyclotomic equation. It also checks the phase-block ranks of the middle construction for B from 0 to 6.

The full-occupancy checks remain in verify.py. The independent small examples in test_verify.py use Ramanujan traces and explicit error images. run_unit_checks.py runs nine tests with isolated Python, including the full-occupancy radius-two boundary and an optional-support small-radius control. These are local tests.

[certificate.py](certificate.py) independently counts candidate supports by occupied gaps and expands the selected minors as signed sums of products. [The full table](certificate-150.txt) gives the frequency rows, each set of columns, counts at three radii and residues modulo 151. It also checks the two norms and all 98 required zeros at A = B = 1, L = 3. No external replay of this edition is asserted.
