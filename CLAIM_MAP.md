# Evidence for Quantum Error Correction on Least-Prime-Factor Supports

All claims refer to the full prescribed supports in equation (1) of the paper. Each word is normalized separately. The lower bounds allow degenerate codes. The examples satisfy the stronger orthogonal-image condition.

## Correspondence with the paper

| Claim | Lean 4.34.0 declarations in `lean/LatticeFiltration/` | Exact finite checks in `verify.py` | Written argument |
| --- | --- | --- | --- |
| Section 2, recovery | `QuantumSieve.sieve_sites`, `stays_in_cell`, `separated` | `decoder` and `six_periods` check all 63 occupied residue and frequency pairs at 6, 7 and 11 periods. | The correction criterion, the Fourier transform, the coherent isometry and the application to a reference system. |
| Theorem 1, lower bounds | `SieveBands.first_bound` assumes a periodic transform, some nonzero coefficient and the tested zeros. `SieveRadius.differences`, `obstruction_sites` and `cell_indices` give the lags. | `radius_checks` enumerates the three decisive pairs for six periods. | Fourier inversion supplies the hypotheses. Orthogonality of three modulation spaces gives the second bound. |
| Six-period obstruction | `SieveRadius.alternating_iff`, `proportional` and `forced_overlap` over a characteristic-zero field. | `six_periods` computes six ranks and the alternating generator. | See the specialization below. |
| Theorem 1, upper bounds | `SieveBands.band_slot`, `chirp`, `unique_cross`, `second_shift` and `SieveRadius.short_shifts`, `carry`, `block_sums` | `radius_checks` tests radii (4,1), (14,0), (14,1), (14,2), including nonflat modulated cases. | The factorization by block and the complex sums over characters. |
| Proposition 1 | `SieveRadius.row_lattice`, `row_norm`, `row_minimum` and `row_attains` | Enumeration below 11 and an attaining integer row. | The cost is for a repeated integer row before normalization. |
| Theorem 2 | `SieveBands.stabilizer` for translations of the frequency interval. `saturation_lags` gives a selection of lags in the radius-14 case. | `radius_checks` tests the constructed words, including unequal diagonal overlaps at lag 30. | The classification, its converse, all orthogonal-complement arguments and the general impossibility result. |
| Theorem 3 and Proposition 2 | `SievePeriods.crossings`, `two_cubics`, `cross_seven`, `diagonal_factors`, `full_support` | `sample`, `check_supports` and `failures` test primes 5, 7, 11 and 13. `negative_controls` includes flat codes that fail. | Vandermonde bound, quadratic field necessity, character sums and all-prime constructions. |
| Theorem 4 and its metric consequences | `SievePeriods.two_blocks`, `three_blocks`, `repeated_root_lattice` and `root_gram` for the supplied equations or forms. `full_cost` and `signs_attain` hold for arbitrary row lengths. | `crossing_lattice` computes nullities, difference bases, Gram entries, determinants and balanced rows at 7, 11 and 13. | The squarefree basis, derivation of the equations, general lattice identification and determinant recurrence. |

## How to apply the field lemma

For six blocks, let `u` be the complex conjugate of the class-3 vector at residue 3, `x` the class-5 vector at 5, `y` the class-5 vector at 25 one block earlier, and `z` the conjugate of `x`. Take the sixth root of unity with positive imaginary part. Its square is that root minus one. The two conjugated product rows meet the five polynomial equations because the tested frequencies occur with both signs. The hypotheses require `u` nowhere zero, `y` nonzero at zero and the pairing of `z` and `x` nonzero. Full occupancy and a positive squared norm give these hypotheses. The resulting nonzero pairing of `z` and `y` contradicts the lag-10 test.

## Scope of replay

The proof modules use Lean's standard library. The Python verifier evaluates integer coordinates of cyclotomic sums. The separate tests use Ramanujan traces and explicit error images for small examples. Neither implementation calls the other. The full Hilbert-space argument and the general theorems are written proofs. No implementation of a physical recovery circuit is implied.
