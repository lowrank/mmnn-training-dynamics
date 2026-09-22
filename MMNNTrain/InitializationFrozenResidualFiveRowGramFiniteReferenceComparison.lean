import MMNNTrain.InitializationFrozenResidualWeightedTestPerturbation
import MMNNTrain.InitializationUniformSineFeatureWeightedFiniteFiveMatrix
import MMNNTrain.FiniteFiveMatrixDeterminantStability

/-!
The frozen residual five-row Gram compared with a finite Gaussian-chord reference.

This module isolates the deterministic splice between section approximation and
a fixed-test covariance comparison.  The covariance-to-reference estimate is
left as an explicit input, so the result can be fed directly by any later
probabilistic or deterministic covariance certificate.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- A section approximation and a fixed-test covariance comparison combine
additively into an entrywise frozen-row-Gram comparison. -/
theorem abs_frozenResidualFiveRowGram_sub_finiteReference_le
    {n r M nRef rRef : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (w : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hvunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1) (hwunit : ‖w‖ ≤ 1)
    {sectionError covarianceError : ℝ} (hsectionError : 0 ≤ sectionError)
    (hclose : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |v x - uniformSineFeatureCompactDensityExtension w x| ≤ sectionError)
    (i j : Fin 5)
    (hcovariance :
      |inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M e
            (weightedTrigonometricFiveTestL2
              (uniformSineFeatureCompactDensityExtension w)
              (continuous_uniformSineFeatureCompactDensityExtension w) i))
          (weightedTrigonometricFiveTestL2
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w) j) -
        initializationGaussianChordReferenceWeightedFiveTestMatrix nRef rRef w i j| ≤
          covarianceError) :
    |frozenResidualFiveRowGram (M := M) e v hv i j -
        initializationGaussianChordReferenceWeightedFiveTestMatrix nRef rRef w i j| ≤
      8 * sectionError + covarianceError := by
  have hwextensionUnit : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |uniformSineFeatureCompactDensityExtension w x| ≤ 1 := by
    intro x _hx
    exact (abs_uniformSineFeatureCompactDensityExtension_le_norm w x).trans hwunit
  have hsection :=
    abs_frozenHiddenTaylorConditionalSineCovariance_weightedTest_sub_le
      (M := M) hn e v (uniformSineFeatureCompactDensityExtension w) hv
      (continuous_uniformSineFeatureCompactDensityExtension w) hvunit hwextensionUnit
      hsectionError hclose i j
  rw [frozenResidualFiveRowGram_apply_eq_weightedSineCovariance (M := M) hn e v hv i j]
  exact (abs_sub_le _ _ _).trans (add_le_add hsection hcovariance)

/-- Uniform fixed-test covariance comparisons put the frozen row Gram in any
strict entrywise neighborhood wider than their combined error. -/
theorem finiteFiveMatrixEntrywiseClose_finiteReference_frozenResidualFiveRowGram
    {n r M nRef rRef : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (w : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hvunit : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1) (hwunit : ‖w‖ ≤ 1)
    {sectionError covarianceError : ℝ} (hsectionError : 0 ≤ sectionError)
    (hclose : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |v x - uniformSineFeatureCompactDensityExtension w x| ≤ sectionError)
    (hcovariance : ∀ i j : Fin 5,
      |inner ℝ
          (frozenHiddenTaylorConditionalSineCovariance n r M e
            (weightedTrigonometricFiveTestL2
              (uniformSineFeatureCompactDensityExtension w)
              (continuous_uniformSineFeatureCompactDensityExtension w) i))
          (weightedTrigonometricFiveTestL2
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w) j) -
        initializationGaussianChordReferenceWeightedFiveTestMatrix nRef rRef w i j| ≤
          covarianceError)
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hrho : ∀ i j, 8 * sectionError + covarianceError < rho i j) :
    finiteFiveMatrixEntrywiseClose
      (initializationGaussianChordReferenceWeightedFiveTestMatrix nRef rRef w)
      (frozenResidualFiveRowGram (M := M) e v hv) rho := by
  intro i j
  exact (abs_frozenResidualFiveRowGram_sub_finiteReference_le hn e v hv w hvunit hwunit
    hsectionError hclose i j (hcovariance i j)).trans_lt (hrho i j)

end

end MMNNTrain
