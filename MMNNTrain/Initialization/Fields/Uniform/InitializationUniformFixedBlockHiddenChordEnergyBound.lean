import MMNNTrain.Initialization.Covariance.InitializationPopulationCovarianceFixedBlockQuadraticProfile
import MMNNTrain.Model.Operators.InnerFeatureLipschitz

/-!
Deterministic local energy control for a fixed-block hidden chord.  This is
only a pointwise consequence of the unit inner-frequency condition; it makes
no covariance, product, shell, empirical, or adaptive-dynamics assertion.
-/

namespace MMNNTrain

noncomputable section

/-- Unit-bounded fixed-block inner frequencies bound the squared energy of
their sine-chord coefficient vector. -/
theorem sum_sq_uniformFixedBlockHiddenChordCoefficient_le
    {n : ℕ} (x y : ℝ) (u : UniformFixedBlock n)
    (hfrequency : ∀ j, |u.1 j| ≤ 1) :
    ∑ j, (uniformFixedBlockHiddenChordCoefficient n x y u j) ^ 2 ≤
      (n : ℝ) * (x - y) ^ 2 := by
  let fixed : FixedParameters n 0 := fixedParametersOfUniformFixedBlock u
  have hfrequencyFixed (j : Fin n) : |fixed.innerFrequency j| ≤ 1 := by
    simpa [fixed, fixedParametersOfUniformFixedBlock] using hfrequency j
  have hcoefficient (j : Fin n) :
      uniformFixedBlockHiddenChordCoefficient n x y u j =
        innerFeature fixed j x - innerFeature fixed j y := by
    simp [uniformFixedBlockHiddenChordCoefficient, fixed,
      fixedParametersOfUniformFixedBlock, innerFeature]
  have hsq (j : Fin n) :
      (uniformFixedBlockHiddenChordCoefficient n x y u j) ^ 2 ≤ (x - y) ^ 2 := by
    apply sq_le_sq.mpr
    rw [hcoefficient]
    exact abs_innerFeature_sub_le_of_abs_innerFrequency_le_one fixed j x y
      (hfrequencyFixed j)
  calc
    ∑ j, (uniformFixedBlockHiddenChordCoefficient n x y u j) ^ 2 ≤
        ∑ _ : Fin n, (x - y) ^ 2 :=
      Finset.sum_le_sum fun j _ => hsq j
    _ = (n : ℝ) * (x - y) ^ 2 := by simp [nsmul_eq_mul]

end

end MMNNTrain
