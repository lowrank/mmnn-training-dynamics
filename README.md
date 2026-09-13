# MMNN training dynamics formalization

Lean formalization of the deterministic and probabilistic closure of the
finite-width first-hitting theorem in `MMNN_GD.tex`.

Verify only modified Lean targets, for example:

```sh
lake build MMNNTrain.ChangedModule
```

`MMNNTrain/AxiomAudit.lean` is checked only when that file is modified.

See [FORMALIZATION_ROADMAP.md](FORMALIZATION_ROADMAP.md) for the source
boundary, dependency order, and verification policy.  The exact completed
and remaining boundary is in [FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md).

## Publication policy

The private GitHub `origin` is intentionally not pushed incrementally.  Run
`scripts/push_gate.sh`; it permits publication only after 20 local commits
are ahead of `origin/main`, preserving CI quota for substantial milestones.
