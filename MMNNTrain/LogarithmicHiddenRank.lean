import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Floor

/-!
The manuscript's polylogarithmic hidden-rank schedule and its elementary
cofinality consequence.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The manuscript second-layer width `ceil((log n)^R)`. -/
noncomputable def logarithmicHiddenRank (R : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil ((Real.log (n : ℝ)) ^ R)

/-- Every positive logarithmic rank exponent gives a rank tending to infinity
with the input width. -/
theorem tendsto_logarithmicHiddenRank_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (logarithmicHiddenRank R) atTop atTop := by
  unfold logarithmicHiddenRank
  exact tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop hR).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- If the rank exponent is at least two, the logarithmic hidden rank is
eventually at least the square of the input logarithm. -/
theorem eventually_logarithmicHiddenRank_cast_ge_log_sq {R : ℝ} (hR : 2 ≤ R) :
    ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ 2 ≤ (logarithmicHiddenRank R n : ℝ) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hlog] with n hn
  unfold logarithmicHiddenRank
  calc
    (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ (2 : ℝ) := (Real.rpow_two _).symm
    _ ≤ (Real.log (n : ℝ)) ^ R := Real.rpow_le_rpow_of_exponent_le hn hR
    _ ≤ (Nat.ceil ((Real.log (n : ℝ)) ^ R) : ℝ) := Nat.le_ceil _

end

end MMNNTrain
