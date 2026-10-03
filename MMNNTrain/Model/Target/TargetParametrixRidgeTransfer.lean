import MMNNTrain.Model.Target.TargetL2Subspace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
An abstract target-parametrix interface for a covariance or tangent operator.
The quantitative analytic input remains explicit: a parametrix defect and a
dual energy-domination estimate.  The result is deterministic operator
algebra; it supplies neither a population parametrix nor an empirical
comparison.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- An approximate right inverse on a subspace, together with its explicit
dual energy domination, yields a quadratic ridge on that subspace.  In the
intended application `Q` is a target parametrix or regularized resolvent;
constructing the two hypotheses is the remaining analytic step. -/
theorem quadratic_lower_on_subspace_of_parametrix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C Q : E →L[ℝ] E) (V : Submodule ℝ E) {ε A : ℝ} (hA : 0 < A)
    (hdefect : ∀ f : E, f ∈ V → ‖f - C (Q f)‖ ≤ ε * ‖f‖)
    (henergy : ∀ f : E, f ∈ V →
      inner ℝ (C (Q f)) f ≤ A * inner ℝ (C f) f)
    (f : E) (hf : f ∈ V) :
    ((1 - ε) / A) * ‖f‖ ^ 2 ≤ inner ℝ (C f) f := by
  have herror : inner ℝ (f - C (Q f)) f ≤ ε * ‖f‖ ^ 2 := by
    calc
      inner ℝ (f - C (Q f)) f ≤ ‖f - C (Q f)‖ * ‖f‖ :=
        real_inner_le_norm _ _
      _ ≤ (ε * ‖f‖) * ‖f‖ := by
        gcongr
        exact hdefect f hf
      _ = ε * ‖f‖ ^ 2 := by ring
  have hparam : (1 - ε) * ‖f‖ ^ 2 ≤ inner ℝ (C (Q f)) f := by
    calc
      (1 - ε) * ‖f‖ ^ 2 = inner ℝ f f - ε * ‖f‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
        ring
      _ ≤ inner ℝ f f - inner ℝ (f - C (Q f)) f :=
        sub_le_sub_left herror _
      _ = inner ℝ (C (Q f)) f := by
        have hsplit : f = C (Q f) + (f - C (Q f)) := by module
        have hintermediate :
            inner ℝ f f = inner ℝ (C (Q f)) f + inner ℝ (f - C (Q f)) f := by
          calc
            inner ℝ f f = inner ℝ (C (Q f) + (f - C (Q f))) f :=
              congrArg (fun x => inner ℝ x f) hsplit
            _ = _ := by rw [inner_add_left]
        rw [hintermediate]
        ring
  have hridge : (1 - ε) * ‖f‖ ^ 2 ≤ A * inner ℝ (C f) f :=
    hparam.trans (henergy f hf)
  calc
    ((1 - ε) / A) * ‖f‖ ^ 2 = A⁻¹ * ((1 - ε) * ‖f‖ ^ 2) := by ring
    _ ≤ A⁻¹ * (A * inner ℝ (C f) f) := by
      apply mul_le_mul_of_nonneg_left hridge
      exact inv_nonneg.mpr hA.le
    _ = inner ℝ (C f) f := by
      field_simp

namespace RealTrigPolynomial

/-- The generic parametrix ridge, specialized to the two-generator target
subspace in normalized `L²`.  It does not assert that the displayed
parametrix hypotheses hold for an MMNN covariance. -/
theorem quadratic_lower_on_targetL2Subspace_of_parametrix
    (target : RealTrigPolynomial)
    (C Q : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {ε A : ℝ} (hA : 0 < A)
    (hdefect : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
      ‖f - C (Q f)‖ ≤ ε * ‖f‖)
    (henergy : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
      inner ℝ (C (Q f)) f ≤ A * inner ℝ (C f) f)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - ε) / A) * ‖f‖ ^ 2 ≤ inner ℝ (C f) f := by
  exact quadratic_lower_on_subspace_of_parametrix C Q target.targetL2Subspace hA
    hdefect henergy f hf

end RealTrigPolynomial

end

end MMNNTrain
