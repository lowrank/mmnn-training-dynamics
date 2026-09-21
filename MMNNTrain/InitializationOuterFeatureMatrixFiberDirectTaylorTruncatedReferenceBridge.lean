import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestTruncation
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEvent

/-!
The deterministic-reference bridge for the row-truncated direct-Taylor fiber
mean.  It combines the factorial Taylor comparison, the explicit outer-row
truncation charge, and a common-environment Gaussian-chord approximation.
No positivity or rate calibration for the displayed population reference is
asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- On a fixed common environment, the row-truncated direct-Taylor fiber mean
is close to the deterministic bounded target-test population reference.  The
three terms respectively record the Taylor remainder, discarded outer rows,
and the supplied Gaussian-chord approximation. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorTruncatedMean_sub_populationReference_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H epsilon : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hepsilon : 0 ≤ epsilon)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberGaussianChordKernel e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon)
    (i j : Fin 2) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
        initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
      (∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j) +
        (2 * ∑ _k : Fin n,
          (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
            (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope)) *
          (∑ _k : Fin n, ∑ _l : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
          epsilon * target.centeredTargetL2BasisRepresentativeEnvelope *
            target.centeredTargetL2BasisRepresentativeEnvelope := by
  have hdirect :=
    abs_outerFeatureMatrixFiberDirectTaylorTruncatedMean_sub_targetBasisTestMean_le
      e target M hW hH hfrequency hhidden i j
  have hreference := abs_outerFeatureMatrixFiberTargetBasisTestMean_sub_gaussianChordReference_le
    hn e target i j hepsilon happrox
  calc
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
        initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| =
        |(target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
            (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
          target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j) +
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j -
            initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target n r i j)| := by
      congr 1
      ring
    _ ≤
        |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
            (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
          target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j| +
          |target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j -
            initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
              target n r i j| :=
      abs_add_le _ _
    _ ≤ _ := by
      exact add_le_add hdirect hreference

/-- The canonical direct-Taylor environment event supplies the two coordinate
bounds required by the deterministic fiber-mean reference bridge. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorTruncatedMean_sub_populationReference_le_of_mem
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H epsilon : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hepsilon : 0 ≤ epsilon)
    (henvironment : e ∈ outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)
    (happrox : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberGaussianChordKernel e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon)
    (i j : Fin 2) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean e M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j -
        initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
      (∑ _k : Fin n,
        target.outerFeatureMatrixFiberDirectTaylorGramEntrySummandConditionalErrorCap
          (n := n) (r := r) M W H i j) +
        (2 * ∑ _k : Fin n,
          (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
            (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope)) *
          (∑ _k : Fin n, ∑ _l : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
          epsilon * target.centeredTargetL2BasisRepresentativeEnvelope *
            target.centeredTargetL2BasisRepresentativeEnvelope := by
  rcases mem_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent_bounds e henvironment with
    ⟨hfrequency, hhidden⟩
  exact abs_outerFeatureMatrixFiberDirectTaylorTruncatedMean_sub_populationReference_le
    hn e target M hW hH hepsilon hfrequency hhidden happrox i j

end RealTrigPolynomial

end

end MMNNTrain
