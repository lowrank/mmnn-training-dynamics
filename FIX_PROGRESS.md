# Conditional-fiber fix progress

Date: 2026-09-21

## Completed in this fix

- Moved the strict-complement covariance-resolvent fiber Chernoff and trace
  bounds out of the deterministic spectral module.
- Added a standalone measurable preimage transport lemma for the exposed
  environment/high conditional kernel.
- Verified the fiber module with Lean 4.34.0-rc2:
  `lake build MMNNTrain.InitializationActualStrictComplementCovarianceResolventFiber`.
- Repaired and verified the two immediate consumers:
  `MMNNTrain.InitializationActualStrictComplementRidgeEnergyGlobalTail` and
  `MMNNTrain.InitializationPostKickStrictReferenceCandidateProjectedEnergyTail`.

## Boundary

The fix removes the deterministic `whnf` timeout and proves the conditional
fiber transport.  It does not close the remaining analytic shell/event tail,
the common ridge comparison, or the final stopped-dynamics theorem.  Those
interfaces remain explicit rather than being promoted to an unconditional
main theorem.

## Verification policy

Only the changed/dependency slices above were built.  No project-wide build
was run.  The worktree remains mixed; only the files belonging to this
milestone should be staged.
