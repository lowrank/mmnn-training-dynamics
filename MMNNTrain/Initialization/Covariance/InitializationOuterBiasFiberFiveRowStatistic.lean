import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveCoefficient
import MMNNTrain.Initialization.SourceOutput.InitializationSourceNormalizationCancellation
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveCoefficientBounds

/-!
Bounded row statistics for the five-mode Gram on an outer-bias fiber.

The `n`-rescaling makes every individual product lie in `[-1, 1]`, the exact
interval required by the finite empirical Hoeffding bridge.
-/

namespace MMNNTrain

noncomputable section

/-- The width-rescaled contribution of row `k` to a five-mode Gram entry on a
fixed outer-bias fiber. -/
def sourceTrigonometricFiveNormalizedRowProduct {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (b : Fin n → ℝ) (i j : Fin 5) (k : Fin n) : ℝ :=
  (n : ℝ) *
    sourceTrigonometricFiveAnalysisCoefficient
      (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) i k *
    sourceTrigonometricFiveAnalysisCoefficient
      (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) j k

/-- Every normalized five-mode row product lies in the Hoeffding interval
`[-1, 1]`. -/
theorem abs_sourceTrigonometricFiveNormalizedRowProduct_le_one
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (b : Fin n → ℝ) (i j : Fin 5) (k : Fin n) :
    |sourceTrigonometricFiveNormalizedRowProduct e b i j k| ≤ 1 := by
  let E := nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)
  let q : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hleft : |sourceTrigonometricFiveAnalysisCoefficient E i k| ≤ q := by
    exact RealTrigPolynomial.abs_sourceTrigonometricFiveAnalysisCoefficient_le_inv_sqrt E i k
  have hright : |sourceTrigonometricFiveAnalysisCoefficient E j k| ≤ q := by
    exact RealTrigPolynomial.abs_sourceTrigonometricFiveAnalysisCoefficient_le_inv_sqrt E j k
  have hproduct :
      |sourceTrigonometricFiveAnalysisCoefficient E i k| *
        |sourceTrigonometricFiveAnalysisCoefficient E j k| ≤ q * q :=
    mul_le_mul hleft hright (abs_nonneg _) hq
  unfold sourceTrigonometricFiveNormalizedRowProduct
  change |(n : ℝ) *
      sourceTrigonometricFiveAnalysisCoefficient E i k *
        sourceTrigonometricFiveAnalysisCoefficient E j k| ≤ 1
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  calc
    (n : ℝ) * |sourceTrigonometricFiveAnalysisCoefficient E i k| *
        |sourceTrigonometricFiveAnalysisCoefficient E j k| ≤
        (n : ℝ) * (q * q) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hproduct (Nat.cast_nonneg n)
    _ = (n : ℝ) * |(Real.sqrt (n : ℝ))⁻¹| ^ 2 := by
      dsimp [q]
      rw [abs_of_nonneg hq]
      ring
    _ = 1 := sourceNormalization_sq_eq_one n hn

/-- The normalized row product is in the exact `[-1, 1]` interval used by
Hoeffding concentration. -/
theorem sourceTrigonometricFiveNormalizedRowProduct_mem_Icc_neg_one_one
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (b : Fin n → ℝ) (i j : Fin 5) (k : Fin n) :
    sourceTrigonometricFiveNormalizedRowProduct e b i j k ∈ Set.Icc (-1) 1 :=
  (abs_le.mp (abs_sourceTrigonometricFiveNormalizedRowProduct_le_one hn e b i j k))

end

end MMNNTrain
