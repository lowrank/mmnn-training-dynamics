import MMNNTrain.Scaffold.Probability.SmallBall.GaussianScalarSmallBall
import Mathlib.Probability.Independence.Basic

/-!
An explicit independent five-coordinate Gaussian small-ball estimate.

This module has no multivariate covariance claim: callers must separately provide
the individual Gaussian laws, joint independence, and the variance lower bounds.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- Five independent scalar Gaussian coordinates, each with variance at least `s²`, stay in
the coordinate box `[-u, u]^5` with probability at most the fifth power of the scalar bound.
The individual Gaussian-law hypotheses supply the a.e.-measurability needed by the scalar
estimate; the measurable target interval is supplied explicitly below for `iIndepFun`. -/
theorem measure_finFive_abs_le_of_iIndepFun_of_sq_le_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin 5 → Ω → ℝ}
    (hGaussian : ∀ i, HasGaussianLaw (X i) P) (hIndependent : iIndepFun X P) {s u : ℝ}
    (hs : 0 < s) (hvariance : ∀ i, s ^ 2 ≤ Var[X i; P]) :
    P {ω | ∀ i, |X i ω| ≤ u} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let C : ENNReal := ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * u)
  let I : Set ℝ := {x | |x| ≤ u}
  have hI : MeasurableSet I := measurableSet_le continuous_abs.measurable measurable_const
  have hbox : {ω | ∀ i, |X i ω| ≤ u} = ⋂ i ∈ (Finset.univ : Finset (Fin 5)), X i ⁻¹' I := by
    ext ω
    simp [I]
  have hproduct_eq :
      P (⋂ i ∈ (Finset.univ : Finset (Fin 5)), X i ⁻¹' I) = ∏ i : Fin 5, P (X i ⁻¹' I) := by
    simpa using hIndependent.measure_inter_preimage_eq_mul (Finset.univ : Finset (Fin 5))
      (sets := fun _ ↦ I) (fun i _ ↦ hI)
  calc
    P {ω | ∀ i, |X i ω| ≤ u} = ∏ i : Fin 5, P (X i ⁻¹' I) := by rw [hbox, hproduct_eq]
    _ ≤ ∏ _ : Fin 5, C := by
      refine Finset.prod_le_prod (fun _ _ ↦ bot_le) ?_
      intro i _
      change P {ω | |X i ω| ≤ u} ≤ C
      simpa [C] using
        measure_abs_le_of_hasGaussianLaw_of_sq_le_variance (hGaussian i) hs (hvariance i)
    _ = C ^ 5 := by simp
    _ = (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := rfl

end

end MMNNTrain
