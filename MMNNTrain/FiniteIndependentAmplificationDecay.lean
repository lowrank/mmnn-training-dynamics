import MMNNTrain.FiniteIndependentAmplification
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Decay of the finite independent-event amplification charge.

This is deliberately a fixed-width conclusion.  A bound `q < 1` makes a
finite independent block family arbitrarily reliable after enough blocks, but
it says nothing about choosing that block count uniformly across a parameter
family for which `q` may approach one.
-/

namespace MMNNTrain

open Filter
open scoped ENNReal

/-- Eventually every sufficiently large finite block count makes a strict
failure charge smaller than a given positive extended-nonnegative tolerance. -/
theorem eventually_block_charge_lt_of_lt_one {q epsilon : ℝ≥0∞}
    (hepsilon : 0 < epsilon) (hq : q < 1) :
    ∀ᶠ m in atTop, q ^ m < epsilon := by
  exact (tendsto_order.1
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)).2 epsilon hepsilon

/-- A strict finite-block failure charge can be made smaller than any positive
extended-nonnegative tolerance. -/
theorem exists_block_count_pow_lt_of_lt_one {q epsilon : ℝ≥0∞}
    (hepsilon : 0 < epsilon) (hq : q < 1) :
    ∃ m : ℕ, q ^ m < epsilon := by
  exact (eventually_block_charge_lt_of_lt_one hepsilon hq).exists

end MMNNTrain
