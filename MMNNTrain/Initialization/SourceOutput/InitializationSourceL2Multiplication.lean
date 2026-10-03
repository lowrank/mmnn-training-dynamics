import MMNNTrain.Model.Calculus.PopulationLoss
import Mathlib.MeasureTheory.Function.Holder

/-!
Bounded multiplication on the normalized source `L²` space.

This is the middle operator `M_v` in the limiting composition from the
manuscript.  The construction uses Mathlib's heterogeneous `L∞`--`L²`
Holder multiplication, so its norm estimate and injectivity require no
bespoke integration argument.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Multiplication by an `L∞` source function as a continuous endomorphism
of the normalized source `L²` space. -/
def sourceL2Multiplication
    (v : Lp ℝ ∞ normalizedIntervalMeasure) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ v • f
      map_add' := fun f g ↦ Lp.add_smul v f g
      map_smul' := fun c f ↦ by
        rw [← Lp.smul_comm c v f]
        rfl }
    ‖v‖
    (Lp.norm_smul_le v)

@[simp]
theorem sourceL2Multiplication_apply
    (v : Lp ℝ ∞ normalizedIntervalMeasure)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    sourceL2Multiplication v f = v • f := rfl

/-- The multiplication operator has norm at most the `L∞` norm of its
multiplier. -/
theorem sourceL2Multiplication_norm_le
    (v : Lp ℝ ∞ normalizedIntervalMeasure) :
    ‖sourceL2Multiplication v‖ ≤ ‖v‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg v) (Lp.norm_smul_le v)

/-- Multiplication is injective when its multiplier is nonzero almost
everywhere.  This is the exact operator-theoretic consequence needed from
the manuscript's analytic zero-set argument. -/
theorem sourceL2Multiplication_injective_of_ae_ne_zero
    (v : Lp ℝ ∞ normalizedIntervalMeasure)
    (hv : ∀ᵐ x ∂normalizedIntervalMeasure, v x ≠ 0) :
    Function.Injective (sourceL2Multiplication v) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Lp.ext
  have hproductZero : (v • f : Lp ℝ 2 normalizedIntervalMeasure) =ᵐ[
      normalizedIntervalMeasure] 0 := by
    rw [← sourceL2Multiplication_apply, hf]
    exact Lp.coeFn_zero ℝ 2 normalizedIntervalMeasure
  have hmul : (v • f : Lp ℝ 2 normalizedIntervalMeasure) =ᵐ[
      normalizedIntervalMeasure] ⇑v • f :=
    Lp.coeFn_lpSMul v f
  filter_upwards [hv, hmul, hproductZero,
    Lp.coeFn_zero ℝ 2 normalizedIntervalMeasure] with x hvx hmul hzero hzero'
  rw [hmul, Pi.smul_apply', smul_eq_mul] at hzero
  simp only [Pi.zero_apply] at hzero
  rw [hzero']
  exact (mul_eq_zero.mp hzero).resolve_left hvx

end

end MMNNTrain
