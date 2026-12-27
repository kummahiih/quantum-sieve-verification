# Local verification record

Pauli Rikula, *Quantum Error Correction on Least-Prime-Factor Supports*
27 December 2026 · [Proof snapshot](https://github.com/kummahiih/quantum-sieve-verification/tree/723a530f8e72829809d457c7481656d7cbb1c451) · [Local transcript](replay.txt) · [Scope](COVERAGE.md)

This is a local verification report. The journal's [published replay and AI review](https://certxiv.org/abs/certxiv:2612.00131v3) apply to the historical commit. The verification draft has no new certXiv decision. Review [the service requirements](https://certxiv.org/submit) when preparing an edition.

## Identities and checks

| Item | Recorded value |
|---|---|
| Repository | `kummahiih/quantum-sieve-verification` |
| Verification branch | `verification/quantum-sieve-tcb0-v3` |
| Tested proof commit | `723a530f8e72829809d457c7481656d7cbb1c451` |
| Tested repository tree | `cea8ff36f7294851de2980036e9eafab78559604` |
| Proof source tree at `lean/` | `f8e9625ca51fc1417d16ca687e9fc4cbe1f092a6` |
| Published paper branch and commit | `paper/quantum-sieve-v3` at `1baefa89b7eceb79ac48fecfc4ed6476cc73d911` |
| Main at inspection | `7ea4f79b1dfb94f2bba1ab053fb141a31e3f980a` |
| Lean | 4.34.0, x86_64 Linux, `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b` |
| Mathlib | v4.34.0, `5ed2965256430c3649e86755f9576b54eca72435`. The local package revisions were compared to [the Lake lock](../lake-manifest.json). |
| Published manifest | Original manifest SHA-256 `f56e48e09934a88c5073f414eeef778cce5a4472fc25e9a2d463762c5593e345` and 36 file checks passed. |
| Python | Python 3.12.16 with isolated mode, site disabled and bytecode disabled. All nine tests passed. The outputs of verify.py, check_optional.py and certificate.py matched their published transcripts exactly. |
| Build | Default Lake target `Upgrade` imports the original library and every new module. The build used pinned dependencies and cached Mathlib artifacts. |
| Axioms | 2,731 local theorem constants across 69 modules, including private and generated declarations. No local axioms. Transitive theorem dependencies confined to `propext`, `Classical.choice` and `Quot.sound`. |
| Signature inventory | 814 named entries with locations, of which 796 are public and 18 private. Includes generated named projection theorems where Lean records a source range. All 244 qualified v3 names are present. |
| Manuscript mappings | The 11 registered author passages and six additional passages resolve to public declarations. These are local targets. Fifteen historical helper checks have separate IDs, listed in [REGISTRY.md](REGISTRY.md). |
| Kernel | Both local libraries replayed using Lean's `leanchecker`. Imported, replayed and expected source module names agree. The check relies on the pinned Lean and Mathlib imports. |

The initial verification branch and the published paper branch pointed to the same commit when inspected. Main had diverged. The research repository's shared proof files matched the published versions. The work here extends the published version. The original paper, claim files, formal modules and checks remain intact. Three root files required by the updated project are retained verbatim under [published-v3](../published-v3).

## Reproduce the result

Run the following inside a clone with the pinned toolchain available. A Mathlib cache is optional. The runner needs access to fetch the locked packages before checking the local proofs.

```sh
git worktree add --detach ../sieve-replay 723a530f8e72829809d457c7481656d7cbb1c451
cd ../sieve-replay
lake exe cache get
LEAN_NUM_THREADS=3 bash check-upgrade.sh
```

The [script](../check-upgrade.sh) uses one thread for kernel replay to reduce peak memory. Job counts, timing and order can vary between runs. Compare module sets and successful exit status. The [axiom audit](../AuditUpgrade.lean) visits theorem constants from imported module data, including constants omitted from the human-facing [signature index](DECLARATIONS.tsv). The [index check](index.py) tests source links and offsets. Matching names alone cannot determine mathematical coverage, which is the purpose of the [statement audit](COVERAGE.md).

For independent reconciliation of the published records, save the [edition evidence](https://certxiv.org/api/v1/papers/certxiv:2612.00131/editions/3/evidence) and [hosted job report](https://certxiv.org/objects/verifications/job-3bc7e07e1fdb/NDVZKV3UCAAM73XNRG6LSSZG7D/report.json) as JSON. In a clone containing the original commit, run the following with the downloaded paths.

```sh
python3 -I -S -B audit/reconcile_v3.py . edition.json report.json
```

## Edition boundary

[The verification draft](../revision/quantum-sieve.pdf) links directly to the proof commit above. Its [source offsets](../revision/claims.json) are distinct from [v3 offsets](claims.json). Use `python3 -I -S -B revision/claims.py` from the revision tree to verify the draft links. Both files describe candidate manuscript mappings. The published edition and hosted claim checks can change only through the journal's own process.
