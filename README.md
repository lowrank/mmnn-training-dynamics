# MMNN training dynamics formalization

Lean formalization of the deterministic and probabilistic closure of the
finite-width first-hitting theorem. The original manuscript `MMNN_GD.tex`
is preserved in Git history; its mathematical statements are written out in
the theorem–Lean correspondence below.

The canonical entry is `MMNNTrain.Paper.FiniteWidthFirstHitting`, proving
`MMNNTrain.finiteWidthFirstHitting`. See
[PAPER_THEOREM_INDEX.md](PAPER_THEOREM_INDEX.md) for the mathematical statement
and manuscript-to-declaration correspondence.

[PROOF_BLUEPRINT.md](blueprint/PROOF_BLUEPRINT.md) gives the whole-project blueprint and
a two-column proof outline: mathematical reasoning on the left, owning Lean
file and full theorem statement on the right, without tactic implementations.
Typeset versions: [PDF](blueprint/PROOF_BLUEPRINT.pdf) and
[LaTeX source](blueprint/PROOF_BLUEPRINT.tex).

The full mathematical proof, with a Lean source link at every numbered result,
is in [paper/FULL_PROOF.md](paper/FULL_PROOF.md).
Typeset editions: [PDF](paper/FULL_PROOF.pdf) and
[LaTeX source](paper/FULL_PROOF.tex).

## Source organization

The 1,695 modules are organized into 47 subject folders, each with a module index:

| Group | Purpose | Modules |
| --- | --- | ---: |
| `Model/` | Network, initialization law, target, calculus and operators | 174 |
| `Dynamics/` | Deterministic descent, stopped paths and schedules | 56 |
| `Initialization/` | Random fields, conditioning, compression, covariance, entry and tails | 1,382 |
| `Scaffold/` | Reusable analysis, linear algebra, operator theory and probability | 57 |
| `Paper/` | Paper-facing exact-kick, regularity, renewal and first-hitting proofs | 26 |

Public theorem names and statements are unchanged. Three small companion modules
were merged into their Hoeffding/Gaussian small-ball owners. The complete
[ownership manifest](docs/LEAN_MODULE_MANIFEST.json) records old/new paths and
declarations. Helpers whose imports still depend on MMNN stay outside Scaffold.

## Verification

Verify only modified Lean targets and necessary dependencies, for example:

```sh
taskset -c 0 lake env lean -j 1 MMNNTrain/Paper/FiniteWidthFirstHitting.lean
```

Cross-file changes require checking dependencies first. The source/import and
mechanical-integrity audits pass; 60 of 1,696 relocated-route file gates passed,
including all 57 scaffolds and the three merges. The remaining 1,636 are pending.
This is not a fully verified post-relocation build.

```sh
node scripts/audit_lean_sources.mjs --strict
node scripts/audit_lean_reorganization.mjs
taskset -c 0 node scripts/verify_lean_reorganization.mjs
```

The verifier resumes from the [file-gate report](docs/LEAN_REORGANIZATION_VERIFICATION.json),
checks dependency order with `lean -j 1`, and does not launch a project-wide Lake build.
