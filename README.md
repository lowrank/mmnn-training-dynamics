# MMNN training dynamics formalization

Lean formalization of the deterministic and probabilistic closure of the
finite-width first-hitting theorem in `MMNN_GD.tex`.

Verify only modified Lean targets, for example:

```sh
lake build MMNNTrain.ChangedModule
```

`MMNNTrain/AxiomAudit.lean` is checked only when that file is modified.

Start with [PROOF_ARCHITECTURE.md](PROOF_ARCHITECTURE.md) for the current
critical path and file-consolidation policy. Use
[PAPER_STATEMENT_MAP.md](PAPER_STATEMENT_MAP.md) to track each LaTeX statement.
[FORMALIZATION_ROADMAP.md](FORMALIZATION_ROADMAP.md)
and [FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md) retain historical
work records; some older gap descriptions have since been superseded.

## Publication policy

The private GitHub `origin` is intentionally not pushed incrementally.  Run
`scripts/push_gate.sh`; it permits publication only after 20 local commits
are ahead of `origin/main`, preserving CI quota for substantial milestones.
