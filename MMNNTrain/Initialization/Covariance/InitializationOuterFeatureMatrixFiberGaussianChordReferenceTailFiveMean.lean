import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMesh
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveMean
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveMeanReferenceMargin

/-!
The reference-centered compactified Gaussian-chord tail transferred to the
complete-row five-mode population mean.  The proof spends no new concentration:
it applies the existing `4 n` weighted-integral comparison on the complement
of the already compiled compactified tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- Avoiding the compactified Gaussian-chord reference tail gives the
corresponding simultaneous 25-entry population-reference estimate. -/
theorem fiveMean_entrywise_ref_le_of_not_mem_tail
    {n r N : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    {deviation tau : ℝ} (hdeviation : 0 ≤ deviation) (htau : 0 ≤ tau)
    (hgood : z ∉ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
      n r N deviation tau) :
    ∀ i j : Fin 5,
      |initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j -
        initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
        (n : ℝ) * 4 *
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau) := by
  have hepsilon : 0 ≤
      deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N tau := by
    apply add_nonneg hdeviation
    unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    positivity
  intro i j
  change |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean
      (outerFeatureMatrixEnvironmentTuple n r z) i j -
        initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤ _
  apply abs_outerFeatureMatrixFiberFiveMean_sub_gaussianChordReference_le
    hn (outerFeatureMatrixEnvironmentTuple n r z) i j hepsilon
  intro x hx y hy
  apply le_of_not_gt
  intro hfar
  apply hgood
  exact ⟨x, hx, y, hy, hfar⟩

/-- If the `4 n` compactified-tail error lies strictly inside every entrywise
determinant-stability radius, the tail complement is a five-mode reference
entrywise event. -/
theorem referenceTail_compl_subset_fiveMeanEvent
    {n r N : ℕ} (hn : n ≠ 0) {deviation tau : ℝ}
    (hdeviation : 0 ≤ deviation) (htau : 0 ≤ tau)
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hbudget : ∀ i j : Fin 5,
      (n : ℝ) * 4 *
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau) < rho i j) :
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
      n r N deviation tau)ᶜ ⊆
      initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
        (n := n) (r := r)
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r) rho := by
  intro z hz
  unfold initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
    finiteFiveMatrixEntrywiseClose
  intro i j
  exact
    (fiveMean_entrywise_ref_le_of_not_mem_tail hn z hdeviation htau hz i j).trans_lt
      (hbudget i j)

/-- The existing finite reference-tail charge controls failure of every
five-mode reference-entrywise neighborhood satisfying the displayed mesh
budget. -/
theorem fiveMeanEvent_compl_measureReal_le_refTail
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (profileEpsilon deviation tau : ℝ) (hprofileEpsilon : 0 ≤ profileEpsilon)
    (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (htau : 0 ≤ tau) (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hbudget : ∀ i j : Fin 5,
      (n : ℝ) * 4 *
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau) < rho i j) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
        (n := n) (r := r)
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r) rho)ᶜ ≤
      ∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
          n r x y profileEpsilon deviation +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
          (n := n) (r := r)
          (initializationOuterFeatureMatrixFiberFivePopulationReference n r) rho)ᶜ ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N deviation tau) := by
          apply measureReal_mono
          · simpa only [compl_compl] using Set.compl_subset_compl.mpr
              (referenceTail_compl_subset_fiveMeanEvent hn hdeviation htau rho hbudget)
          · exact measure_ne_top _ _
    _ ≤ ∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
            n r x y profileEpsilon deviation +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) :=
        referenceAbsTail_compactified_measureReal_le
          k hn hr hN profileEpsilon deviation tau hprofileEpsilon hdeviation
          hdeviation_lt_reference htau

/-- A determinant-stable five-mode reference neighborhood converts the
compactified reference tail into an initialized finite-Gram margin ledger. -/
theorem fiveGramMargin_measureReal_le_refTail
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (profileEpsilon deviation tau : ℝ) (hprofileEpsilon : 0 ≤ profileEpsilon)
    (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (htau : 0 ≤ tau) (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hstable : ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r) B rho →
        (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2 ≤ B.det)
    (hbudget : ∀ i j : Fin 5,
      (n : ℝ) * 4 *
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau) < rho i j)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (finiteFiveGramQuadraticMarginBadEvent
        (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
        (((initializationOuterFeatureMatrixFiberFivePopulationReference n r).det / 2) /
          (5 * (n : ℝ)) ^ 4) epsilon) ≤
      50 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
            n r x y profileEpsilon deviation +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
  let reference := initializationOuterFeatureMatrixFiberFivePopulationReference n r
  let determinantEvent := initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
    (n := n) (r := r) (reference.det / 2)
  have htail_subset :
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
        n r N deviation tau)ᶜ ⊆ determinantEvent := by
    apply Set.Subset.trans (referenceTail_compl_subset_fiveMeanEvent
      hn hdeviation htau rho hbudget)
    dsimp only [reference, determinantEvent]
    exact initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent_subset_detEvent
      reference rho hstable
  have hdeterminant_compl : determinantEventᶜ ⊆
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
        n r N deviation tau := by
    simpa only [compl_compl] using Set.compl_subset_compl.mpr htail_subset
  have hmargin :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          ((reference.det / 2) / (5 * (n : ℝ)) ^ 4) epsilon) ≤
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real determinantEventᶜ := by
    apply initializationOuterFeatureMatrixFiniteFiveQuadraticMarginBadEvent_measureReal_le_add
      hn determinantEvent
    · intro z hz x
      exact quadratic_lower_initializationOuterFeatureMatrixFiberFiveMean_of_det_lower
        hn z hz x
    · exact hepsilon
  change _ ≤ _
  calc
    _ ≤ 50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real determinantEventᶜ := hmargin
    _ ≤ 50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N deviation tau) := by
          apply add_le_add_right
          exact measureReal_mono (μ := initializationProbabilitySpace n r)
            hdeterminant_compl
    _ ≤ _ := by
      gcongr
      exact referenceAbsTail_compactified_measureReal_le
        k hn hr hN profileEpsilon deviation tau hprofileEpsilon hdeviation
        hdeviation_lt_reference htau

end

end MMNNTrain
