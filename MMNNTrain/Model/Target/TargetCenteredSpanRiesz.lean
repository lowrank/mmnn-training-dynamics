import MMNNTrain.Model.Target.TargetCenteredCoordinateFunctional

/-!
Exact synthesis and Riesz-coordinate algebra for the actual two-generator
target space after centering.  No population or empirical covariance, ridge,
or spectral assertion occurs here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- Synthesis in the constant and centered-target coordinates. -/
def centeredTargetL2Synthesis (target : RealTrigPolynomial) (a b : ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  a • oneL2 + b • target.centeredTargetL2

/-- Centered-coordinate synthesis lies in the manuscript's actual target
subspace. -/
theorem centeredTargetL2Synthesis_mem_targetL2Subspace
    (target : RealTrigPolynomial) (a b : ℝ) :
    target.centeredTargetL2Synthesis a b ∈ target.targetL2Subspace := by
  unfold centeredTargetL2Synthesis centeredTargetL2
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ target.oneL2_mem_targetL2Subspace)
    (Submodule.smul_mem _ _
      (Submodule.sub_mem _ target.evalL2_mem_targetL2Subspace
        (Submodule.smul_mem _ _ target.oneL2_mem_targetL2Subspace)))

/-- The original target is the centered-coordinate synthesis with coefficients
`(cosine 0, 1)`. -/
theorem evalL2_eq_centeredTargetL2Synthesis (target : RealTrigPolynomial) :
    target.evalL2 = target.centeredTargetL2Synthesis (target.cosine 0) 1 := by
  unfold centeredTargetL2Synthesis centeredTargetL2
  simp only [one_smul]
  abel

/-- The actual manuscript target space has exactly the same span after
replacing `g` by its centered version. -/
theorem targetL2Subspace_eq_span_oneL2_centeredTargetL2
    (target : RealTrigPolynomial) :
    target.targetL2Subspace =
      Submodule.span ℝ {oneL2, target.centeredTargetL2} := by
  apply le_antisymm
  · rw [targetL2Subspace]
    apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span (by simp)
    · rw [target.evalL2_eq_centeredTargetL2Synthesis]
      unfold centeredTargetL2Synthesis
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact target.oneL2_mem_targetL2Subspace
    · unfold centeredTargetL2
      exact Submodule.sub_mem _ target.evalL2_mem_targetL2Subspace
        (Submodule.smul_mem _ _ target.oneL2_mem_targetL2Subspace)

/-- The centered Riesz coordinate exactly recovers the centered synthesis
coefficient whenever its energy is nonzero. -/
theorem centeredTargetL2Coordinate_synthesis
    (target : RealTrigPolynomial) {a b : ℝ}
    (henergy : target.centeredTargetL2Energy ≠ 0) :
    target.centeredTargetL2Coordinate (target.centeredTargetL2Synthesis a b) = b := by
  rw [centeredTargetL2Coordinate, centeredTargetL2Synthesis,
    smul_apply, innerSL_apply_apply, inner_add_right, inner_smul_right,
    target.inner_centeredTargetL2_oneL2_eq_zero]
  rw [inner_smul_right]
  change target.centeredTargetL2Energy⁻¹ *
      (a * 0 + b * target.centeredTargetL2Energy) = b
  calc
    target.centeredTargetL2Energy⁻¹ *
        (a * 0 + b * target.centeredTargetL2Energy) =
        b * (target.centeredTargetL2Energy⁻¹ * target.centeredTargetL2Energy) := by ring
    _ = b * 1 := by rw [inv_mul_cancel₀ henergy]
    _ = b := mul_one _

/-- The original target has centered Riesz coordinate one whenever the
centered energy is nonzero. -/
theorem centeredTargetL2Coordinate_evalL2
    (target : RealTrigPolynomial) (henergy : target.centeredTargetL2Energy ≠ 0) :
    target.centeredTargetL2Coordinate target.evalL2 = 1 := by
  rw [target.evalL2_eq_centeredTargetL2Synthesis]
  exact target.centeredTargetL2Coordinate_synthesis henergy

end RealTrigPolynomial

end

end MMNNTrain
