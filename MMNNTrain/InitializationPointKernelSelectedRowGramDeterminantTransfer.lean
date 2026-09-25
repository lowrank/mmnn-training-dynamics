import MMNNTrain.InitializationPointKernelSelectedRowGramConditionalLaw
import MMNNTrain.FiniteFiveMatrixDeterminantLipschitz

/-!
# Determinant transfer for the sample-selected point kernel

The conditional row-Gram tail can use a numerical determinant floor for its
actual truncated fiber mean. Entrywise control and the explicit five-by-five
determinant Lipschitz estimate supply the stable-margin premise.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- A determinant floor and entry bound for the selected truncated fiber mean
give the unconditional selected row-Gram determinant tail. -/
theorem measure_initializationSelectedPointKernelRowGram_det_lt_le_of_meanDet
    {n r : ℕ} (hn : n ≠ 0) (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (R W C rho d : ℝ)
    (E : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ))
    (hE : MeasurableSet E) (hW : 0 ≤ W) (hC : 0 ≤ C) (hrho : 0 ≤ rho)
    (hresidual : ∀ e ∈ E, ∀ y,
      |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hentries : ∀ e ∈ E, ∀ i j,
      |outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
        (pointKernelExposedFixed e) x a W i j| ≤ C)
    (hdet : ∀ e ∈ E,
      d + 600 * rho * (C + rho) ^ 4 ≤
        (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
          (pointKernelExposedFixed e) x a W).det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (initializationSelectedPointKernelRowGram target x a z).det < d} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r) Eᶜ +
        ENNReal.ofReal
          ((∑ _k : Fin n, ∑ _i : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
            50 * Real.exp (-rho ^ 2 /
              (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
                (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
                (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)))) := by
  apply measure_initializationSelectedPointKernelRowGram_det_lt_le_of_truncatedFiberMargin
    hn target htarget x a R W rho d E hE hW hrho hresidual
  intro e he G hclose
  let A := outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
    (pointKernelExposedFixed e) x a W
  let L := 600 * rho * (C + rho) ^ 4
  have hA : ∀ i j, |A i j| ≤ C + rho := by
    intro i j
    exact (hentries e he i j).trans (by linarith)
  have hG : ∀ i j, |G i j| ≤ C + rho := by
    intro i j
    calc
      |G i j| = |(G i j - A i j) + A i j| := by abel_nf
      _ ≤ |G i j - A i j| + |A i j| := abs_add_le _ _
      _ ≤ rho + C := add_le_add (hclose i j) (hentries e he i j)
      _ = C + rho := by ring
  have hstable : d + L - L ≤ G.det :=
    det_lower_of_entrywise_abs_le A G (add_nonneg hC hrho) hrho hA hG
      (fun i j ↦ hclose i j) (hdet e he)
  linarith only [hstable]

#print axioms measure_initializationSelectedPointKernelRowGram_det_lt_le_of_meanDet

end

end MMNNTrain
