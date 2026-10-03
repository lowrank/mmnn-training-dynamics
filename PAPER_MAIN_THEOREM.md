# Verified manuscript main theorem

The direct proof entry point is
[`MMNNTrain/Paper/FiniteWidthFirstHitting.lean`](MMNNTrain/Paper/FiniteWidthFirstHitting.lean).
Import `MMNNTrain.Paper.FiniteWidthFirstHitting` and use
`MMNNTrain.finiteWidthFirstHitting`.

For the written-out manuscript statements, Lean declaration names, and
owning files, see [PAPER_THEOREM_INDEX.md](PAPER_THEOREM_INDEX.md). It explicitly
distinguishes complete paper-facing results from partial support estimates.

This theorem has no analytic certificate or trajectory estimate among its
assumptions. It selects explicit positive exponents from `D,zeta` before
quantifying the unit-norm real trigonometric polynomial target, then gives
a target-dependent width threshold. It uses the actual finite product
initialization and recursively defined simultaneous population-gradient GD.

| Manuscript conclusion | Formal result |
| --- | --- |
| Positive exponents independent of the target | `finiteWidthFirstHitting` |
| Width threshold depending on the target | `finiteWidthFirstHitting` |
| Failure at most `c_g * (log n)^(-D)` | `finiteWidthFirstHitting`, with `c_g = 19` |
| Absolute first-update loss cap | `sourceFiniteWidthFirstHittingEvent`, with cap `2` |
| Least source hit after the first update, within the logarithmic horizon | `sourceFiniteWidthFirstHittingEvent` |
| Exponential decay up to that hit | `sourceFiniteWidthFirstHittingEvent` |
| Explicit ceiling bound on that hit | `sourceFiniteWidthFirstHittingEvent` |
| Minimum over source indices zero through the horizon | `sourceFiniteWidthLossMinimum_le_of_mem` |
| Measurability of the complete probability event | `measurableSet_sourceFiniteWidthFirstHittingEvent` |

The inverse-log form of `mu` is the manuscript's literal `q / Lambda`, by
the existing `manuscriptRidgeScale_eq_inverseLogPower` on the positive-log
region. The selected threshold is at least two. `paperHorizon` is converted
to the displayed `ceil(4/(etaInfinity*n*mu)*log(2E/epsilon))` in the source
index adapter. Decay is not asserted after the first hit.

The proof reuses the existing actual initialization common event, selected
scalar calibration, net/TA1 regularity, readable-shell stopped descent, and
scalar exponential bound. `InitializedRunScalarContinuity.lean` proves
continuity of the actual loss variables by induction on the exact recurrence;
the measurable-event proof then uses Mathlib's ceiling measurability and
countable unions/intersections. There is no surrogate dynamics or resampling.

## Targeted verification

For a clean checkout, build the paper route directly:

```sh
lake build MMNNTrain/Paper/FiniteWidthFirstHitting.lean:olean
```

Local checks used Lean 4.34.0-rc2, one worker pinned to CPU zero, and only
changed owners plus necessary prerequisites. The committed route was also
checked in an isolated artifact layer to exclude three unrelated dirty
dependencies. All printed headline/adapter axioms are limited to `propext`,
`Classical.choice`, and `Quot.sound`; the new owners contain no `sorry`.

`MMNNTrain.lean` now imports this main-theorem route directly. Unreachable
alternative modules have been removed from the project and preserved in a
local archive; see `CLEANUP_SOURCE_INVENTORY.md`. All transitive main-theorem
and scaffold imports remain. This cleanup does not claim that the retained
modules have already been consolidated or minimized declaration by declaration.

Detailed per-commit evidence is recorded in
[`FORMALIZATION_FINITE_RANK_SHELL_CHECKPOINT.md`](FORMALIZATION_FINITE_RANK_SHELL_CHECKPOINT.md).
Hosted CI for the final theorem publication, commit `546cfc2`, passed in
[run 37081266505](https://github.com/lowrank/mmnn-training-dynamics/actions/runs/37081266505).
The subsequent source cleanup and module reorganization were checked locally;
their hosted CI result must be checked separately.
