# certXiv evidence for the published third edition

Pauli Rikula, *Quantum Error Correction on Least-Prime-Factor Supports*. Reviewed on 27 December 2026 against the [v3 article and AI review](https://certxiv.org/abs/certxiv:2612.00131v3), [edition evidence](https://certxiv.org/api/v1/papers/certxiv:2612.00131/editions/3/evidence), [article JSON](https://certxiv.org/api/v1/papers/certxiv:2612.00131v3), [Lean replay report](https://certxiv.org/objects/verifications/job-3bc7e07e1fdb/NDVZKV3UCAAM73XNRG6LSSZG7D/report.json) and [pinned source tree](https://github.com/kummahiih/quantum-sieve-verification/tree/1baefa89b7eceb79ac48fecfc4ed6476cc73d911).

**None of the eight numbered theorems has a direct certXiv claim check.** All 15 standing checks refer to helper names. The other 11 records describe the manuscript and include all eight numbered theorems, two conditional implications and one small example. No direct check is recorded for any of the 11. An absent check says nothing about whether an individual proof would pass.

## What was replayed

| Record | Observed value |
|---|---|
| Edition and declared grade | `certxiv:2612.00131v3` • `tcb_grade` and `declared_tcb` both TCB-2 |
| Published SHA | `1baefa89b7eceb79ac48fecfc4ed6476cc73d911` |
| Manuscript SHA-256 | `af2bd25eafabdcfc3e08d3208c5b2e869771b5a11c9563629ed9eca96763ecc0` • matches repository TeX |
| PDF SHA-256 | `5c8e764b1f1cb660722eee77ea78ccbce70821aae87bc3020eb09feab709489a` • matches repository PDF |
| Repository root recorded by certXiv | `9ae2d0e36e08b3136546055eaf330de224dcf16ac9c494511da927013a6863c5` • 40 files |
| [GitHub Actions replay](https://certxiv.org/api/v1/jobs/job-3bc7e07e1fdb) | Earned TCB-0 on 19 December 2026. Lean 4.34.0. Build and `leanchecker` both exited 0 on all 14 proof modules plus the import root. |
| [Container replay](https://certxiv.org/api/v1/jobs/job-a4ba2f56870b) | Earned TCB-2 on the same SHA. Four Python checks. Lean source scan only on this runner. |

The report inventories 16 Lean files. The extra file, `audit.lean`, is a separate axiom query script. The job summary counts 50 theorems. Its `inspection.lean_theorems` array agrees exactly with the first 50 **distinct unqualified names** in `DECLARATIONS.tsv` order. Its `claims` array agrees with the first 15. The repository lists 244 distinct **qualified** names and 240 unqualified names. Three suffixes repeat, namely `alternating_iff` (three occurrences), `vandermonde` (two) and `conjugate_zero` (two). This comparison describes the observed report. It establishes neither a permanent service limit nor a reason to disregard the rest of the compiled modules.

## Fifteen standing declaration checks

All rows below have `verifier_kind = lean4-kernel` and `verified = true`. The public names omit namespaces. The candidates are reconstructed from the pinned declaration index. No manuscript passage or prerequisites accompany these records. In this table, “small” means an integer between −1 and 1, inclusive.

| ID | Registered key | Source declaration | Hypotheses and scope |
|---|---|---|---|
| 6807 | `sieve_sites` | `QuantumSieve.sieve_sites` | For 0 ≤ r < 30 the two enumerated residue sets agree with the odd divisibility tests for labels 0 and 1. |
| 6808 | `single_overlap` | `QuantumSieve.single_overlap` | For integer r, membership in the first list together with r+2 in the second is equivalent to r = 3. |
| 6809 | `stays_in_cell` | `QuantumSieve.stays_in_cell` | An allowed r plus a small shift remains in [0,30). |
| 6810 | `error_differences` | `QuantumSieve.error_differences` | Every integer d in [−2,2] is a difference of two small phase labels. |
| 6811 | `six_required` | `QuantumSieve.six_required` | An L-periodic function with some nonzero value in [0,L) and zeros on [−2,2] forces L ≥ 6. The Fourier hypotheses are inputs. |
| 6812 | `band` | `QuantumSieve.band` | For L ≥ 6, an allowed site and small b, the bin 3j+b+1 is unchanged modulo L. |
| 6813 | `separated` | `QuantumSieve.separated` | Under those bounds, equal bins and equal shifted positions identify both input and error labels. Recovery as a quantum channel is a further step. |
| 6814 | `alternating_iff` | Likely `QuantumSieve.alternating_iff` by order | The integer six-entry kernel equations characterize an alternating row. Other suffix matches are `SieveRadius.alternating_iff` for six field entries and `SupportFourier.alternating_iff` for 2w roots. No suffix match states Theorem 5. |
| 6815 | `gram` | `QuantumSieve.gram` | A six-entry alternating integer row has squared norm 6a². The error Gram rank requires a separate argument. |
| 6816 | `first_bound` | `SieveBands.first_bound` | Periodicity, a nonzero value in [0,L) and zeros on [−2B,2B] imply L ≥ 2(2B+1). |
| 6817 | `band_slot` | `SieveBands.band_slot` | B ≥ 0, centers in {0,w,2w}, shifts in [−B,B] and both translated bands fitting below L give unique labels at equal slots. |
| 6818 | `stabilizer` | `SieveBands.stabilizer` | For 0 < 2w ≤ L, a translation modulo L preserving [0,w) has representative 0 in [0,L). Passing from band equality to translations needs proof. |
| 6819 | `chirp` | `SieveBands.chirp` | For nonzero k in [−4,4], 2k is nonzero modulo 5. The character sum is a further step. |
| 6820 | `unique_cross` | `SieveBands.unique_cross` | With the two prescribed masks, the same integer displacement determines the cross-residue pair and its carry uniquely when they exist. |
| 6821 | `second_shift` | `SieveBands.second_shift` | For a nonzero lag in [−29,29] connecting two residues of the second mask, the only possibilities are 5→25 at −10 or 20 and the reverse at 10 or −20. |

## Eleven author mappings

All rows have `verifier_kind = author-mapping`, `verified = false` and `evidence_scope = paper_only`. Their keys, statements, passages, reference keys, declared Lean names and prerequisite keys agree with the published `claims.json`. All 11 exact UTF-8 byte ranges match `paper/quantum-sieve.tex`, with the end byte excluded. A dash in the mapping column means `lean_declaration` is null. For the first eight rows the last column highlights differences in what the two assumption lists spell out. For the last three the lists match exactly.

| ID | Registered key | Passage bytes | v3 mapping | Scope and assumption reconciliation |
|---|---|---|---|---|
| 6847 | `period-ranges` | [9377,9888) | — | Theorem 1. The registry names the two classes, 30L and B ≥ 0. Keep normalization, full support and the joint error rectangle from the source. |
| 6848 | `equality-cases` | [15275,15772) | — | Theorem 2. Registry specifies q = 5, w = 2B+1 and L = 3w. Distinguish classification for A = 10–14 from exclusion for A ≥ 15. |
| 6849 | `crossing-lattice` | [25689,25769) | — | Theorem 4. Registry specifies h = 2, the §8 index set and five tested frequencies. Integer products for this one direction suffice for this statement. |
| 6850 | `unit-errors` | [18875,19467) | — | Theorem 3. Registry specifies A = B = 1, prime q > 3, whole periods and separate flatness and rationality variants on both words. |
| 6851 | `alternating-selection` | [28297,28703) | — | Theorem 5. Registry highlights disjoint masks and uniqueness per displacement. The source also emphasizes integer radii, allowed vacancies and the closing gap. Necessity uses L < 2w. |
| 6852 | `optional-periods` | [31127,31455) | — | Theorem 6. Registry adds q, period size, B ≥ 0 and w. Retain all comparisons of (2) and the separate normalizations. |
| 6853 | `orthogonal-price` | [34408,34777) | — | Theorem 7. Registry requires the original error labels. The cost and full rank are separate conclusions. |
| 6854 | `overlap-classification` | [38018,38682) | — | Theorem 8. Registry fixes the minimum recovery length and original errors. Retain the distinct B = 0 clause. |
| 6855 | `compulsory-phase-overlap` | [50342,50642) | `SupportScope.compulsory_phase_overlap` | §14. For 7 ≤ A ≤ 9, B ≥ 1 and 0 < L < 4B+2, `Circle`, `Endpoint` and `Tests` give an equal nonzero self moment at a nonzero tested d. |
| 6856 | `orthogonal-lower-bound` | [50644,50931) | `SupportScope.orthogonal_lower_bound` | §14. Same radius bounds and L > 0. Under the same scalar data and comparisons, vanishing of the tested nonconstant V moments implies L ≥ 4B+2. |
| 6857 | `three-period-example` | [32661,33088) | `SupportScope.three_period_example` | §10. A = B = 1, L = 3, a circle on 90 sites and 3c·conj(c) = 1 give normalized comparison identities. No endpoint is required. |

The two propositions, the explicit 150/180 comparison, the quantitative overlap estimate and the full physical recovery argument have no independent author claim keys in v3. To track them in a later edition, give each a precise manuscript passage and a declaration only when its type covers the asserted result.

## Implications for an upgrade

The AI review scored v3 **79/100**. Its formal concerns are testable. Inspect the types of `SupportGram.off_shift` and `SupportGram.phase_kernel` before claiming the complete matrix rank. Separate the strict predicate `SupportAlternation.Positive`, which excludes zero, from `SupportQuadrature.Ray`, which includes it. Only occupied sites support strictly positive squared magnitudes. The review also called for additional detail on the 40/50 gap pattern, the one-lag Parseval pairing and the omitted source material. The citation audit left the `conrad` reference unresolved. Citation status and Lean coverage are independent.

The [submission instructions](https://certxiv.org/submit) reviewed on 27 December 2026 call for a default Lake build containing every claimed module, kernel replay and an axiom check including private results. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. Avoid compiler-trusted decision procedures, in particular `native_decide` and `bv_decide`. Ensure every listed script remains runnable. A [published Mathlib replay on Lean 4.34.1](https://certxiv.org/abs/certxiv:2612.00126v3) demonstrates that Mathlib can be compatible. It does not certify any particular 4.34.0 dependency lock or its resource use. Pin the toolchain and dependency revisions and replay the actual project. The next commit needs its own hosted evidence. Use the resulting claim records to check which statements the journal has associated with a named declaration.
