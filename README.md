# MMNN training dynamics formalization

Lean formalization of the deterministic and probabilistic closure of the
finite-width first-hitting theorem in `MMNN_GD.tex`.

```sh
lake build
lake env lean MMNNTrain/AxiomAudit.lean
```

See [FORMALIZATION_ROADMAP.md](FORMALIZATION_ROADMAP.md) for the source
boundary, dependency order, and verification policy.  The exact completed
and remaining boundary is in [FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md).

## Publication policy

The private GitHub `origin` is intentionally not pushed incrementally.  Run
`scripts/push_gate.sh`; it permits publication only after 20 local commits
are ahead of `origin/main`, preserving CI quota for substantial milestones.
