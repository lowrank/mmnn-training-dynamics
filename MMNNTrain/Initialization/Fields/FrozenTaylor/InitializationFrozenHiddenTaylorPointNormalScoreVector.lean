import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorNormalScoreIntegrable
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorScoreSplit
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateTrace

/-!
# Point-score vector split for a frozen hidden-Taylor candidate

The full coordinate score vector is the coefficient-weighted outer-weight
row. Its orthogonal projection onto the unused normal directions is therefore
bounded by the full score norm, without a shift or covariance assumption.
-/

namespace MMNNTrain

noncomputable section

/-- The coordinate covector selecting one output component. -/
def frozenHiddenTaylorCoordinateCovector (r : ℕ) (i : Fin r) : Fin r → ℝ :=
  fun j ↦ if j = i then 1 else 0

/-- The frozen candidate score at one section, collected as an output vector. -/
noncomputable def outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) : OuterWeightRowEuclideanSpace r :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm
    (fun i ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A target v
      (frozenHiddenTaylorCoordinateCovector r i))

/-- The row coefficient vector before the phase-normal projection. -/
noncomputable def outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientVector
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) : OuterWeightRowEuclideanSpace r :=
  ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k •
    (EuclideanSpace.equiv (Fin r) ℝ).symm (A k)

/-- Collecting all coordinate tests recovers the coefficient-weighted raw
outer-weight row. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector_eq_coefficientVector
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector n r M e A target v =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientVector n r M e A target v := by
  have hscore (i : Fin r) :
      outerWeightMatrixEnvironmentFrozenHiddenTaylorScore n r M e A target v
        (frozenHiddenTaylorCoordinateCovector r i) =
        ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k * A k i := by
    rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorScore,
      outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalScore_eq_response_of_continuous
        n r M e A A htarget hv (frozenHiddenTaylorCoordinateCovector r i)]
    simp [outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse,
      frozenHiddenTaylorCoordinateCovector]
  have hcoord (i : Fin r) :
      (EuclideanSpace.equiv (Fin r) ℝ)
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientVector n r M e A target v) i =
        ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k * A k i := by
    simp [outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientVector]
  apply (EuclideanSpace.equiv (Fin r) ℝ).injective
  ext i
  simp only [outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector,
    (EuclideanSpace.equiv (Fin r) ℝ).apply_symm_apply]
  rw [hscore i, ← hcoord i]

/-- The unused outer-weight projection cannot have larger norm than the full
frozen point-score vector. -/
theorem norm_outerWeightNormalProjection_frozenHiddenTaylorScoreVector_le
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v) :
    ‖outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector n r M e A target v)‖ ≤
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector n r M e A target v‖ := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorScoreVector_eq_coefficientVector
    n r M e A htarget hv]
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  let _ : CompleteSpace (Vᗮ) := FiniteDimensional.complete ℝ (Vᗮ)
  change ‖Vᗮ.starProjection
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientVector n r M e A target v)‖ ≤ _
  exact Vᗮ.norm_starProjection_apply_le _

end

end MMNNTrain
