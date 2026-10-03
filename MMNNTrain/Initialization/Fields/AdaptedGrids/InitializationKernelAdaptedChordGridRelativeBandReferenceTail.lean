import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineImageReferenceGoodEventTail
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelopeMesh

/-!
# Relative-band calibration of the adapted grid's cosine-reference charge

The cosine-image good event in the adapted determinant ledger uses the
literal compactified Gaussian-chord reference tail. Its older absolute-tail
charge is replaced here by the rank-calibrated relative-band charge, while
retaining the factorial, all-row energy, and Hilbert-image failures.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The literal cosine-image reference event is controlled by the relative-
band rank charge at its canonical profile-mesh deviation. -/
theorem measure_initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent_compl_le_relativeBand
    {n r N M : ℕ} (k : Fin n) (B A W H delta eta tau epsilon : ℝ)
    (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau) (hepsilon : 0 < epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
        n r N M B A W H
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            n delta eta) tau epsilon)ᶜ ≤
      ENNReal.ofReal
        (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
      ENNReal.ofReal
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
      ENNReal.ofReal (20 / ((n : ℝ) * epsilon ^ 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let deviation :=
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
      n delta eta
  let F := initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H
  let C := initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
    n r N deviation tau
  have hfull : μ Fᶜ ≤ ENNReal.ofReal
      (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) := by
    simpa only [μ, F] using
      initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
        n r B A W H hn hB hA hW hH
  have hrelative : μ C ≤ ENNReal.ofReal
      (((N + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
    have hreal : μ.real C ≤
        ((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
      simpa only [μ, C, deviation] using
        (relativeBandReferenceTail_compactified_measureReal_le_of_profileRadiusEnvelope
          k hn hr hN delta eta tau hdelta hdelta_lt_one hdelta_rank heta htau)
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  have href : μ (initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
      n r N B A W H deviation tau)ᶜ ≤
      ENNReal.ofReal
        (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
      ENNReal.ofReal
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
    change μ (F ∩ Cᶜ)ᶜ ≤ _
    rw [compl_inter, compl_compl]
    exact (measure_union_le _ _).trans (add_le_add hfull hrelative)
  have hcosine :=
    measure_initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent_compl_le
      (n := n) (r := r) (N := N) (M := M)
      B A W H deviation tau hn hepsilon
  exact hcosine.trans (add_le_add href le_rfl)

end

end MMNNTrain
