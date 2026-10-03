import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusProfile

/-!
Reference-centered Gaussian-chord tail with the relative-band radius exception.

The conditional hidden-row tail and the independent common-block profile tail
are combined by one triangle-inequality union.  Only the explicit relative
radius event remains for the forthcoming finite-rank analytic estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The initialized Gaussian chord has a reference-centered tail controlled by
its empirical-profile radius exception, the relative Chernoff charge, and the
already available profile Hoeffding charge. -/
theorem initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_referenceTail_le
    {n r : ℕ} (k : Fin n) (hr : 0 < r) (x y delta epsilon eta : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1) (hepsilon : 0 ≤ epsilon)
    (heta : 0 ≤ eta) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | epsilon + initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius
        n r x y eta <
        |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|} ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusTailEvent
          n r x y delta epsilon) +
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta +
          2 * Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance 0 4)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let K : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    outerFeatureMatrixFiberGaussianChordKernel
      (outerFeatureMatrixEnvironmentTuple n r z) x y
  let M : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    uniformFixedBlockGaussianChordConditionalMean n r x y
      (initializationUniformFixedBlock n r z)
  let R : ℝ := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y
  let D : ℝ := initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta
  let Q : ℝ := 2 * Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
    boundedIntervalSubgaussianVariance 0 4))
  have hcentered : μ.real {z | epsilon < |K z - M z|} ≤
      μ.real (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusTailEvent
        n r x y delta epsilon) +
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta := by
    simpa only [μ, K, M] using
      initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_radiusTail_le_profile
        (n := n) hr x y delta epsilon hdelta hdelta_lt_one hepsilon
  have hmean (z : InitializationCoordinate n r → ℝ) :
      M z = initializationUniformFixedBlockGaussianChordProfile n r x y z := by
    dsimp only [M]
    rw [uniformFixedBlockGaussianChordConditionalMean_eq_integral]
    exact (initializationUniformFixedBlockGaussianChordProfile_eq_conditionalMean
      n r x y z).symm
  have hprofile : μ.real {z | D < |M z - R|} ≤ Q := by
    rw [show {z | D < |M z - R|} =
        {z | initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta <
          |initializationUniformFixedBlockGaussianChordProfile n r x y z -
            initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|} by
      ext z
      simp only [mem_ofPred_eq]
      rw [hmean z]]
    simpa only [μ, Q] using
      initializationUniformFixedBlockGaussianChordProfile_reference_absTail_measureReal_lt_le
        k x y eta heta
  have hsubset : {z | epsilon + D < |K z - R|} ⊆
      {z | epsilon < |K z - M z|} ∪ {z | D < |M z - R|} := by
    intro z hz
    simp only [mem_ofPred_eq, mem_union] at hz ⊢
    by_cases hcentered : epsilon < |K z - M z|
    · exact Or.inl hcentered
    · right
      have hcentered_le : |K z - M z| ≤ epsilon := le_of_not_gt hcentered
      by_contra hprofile
      have hprofile_le : |M z - R| ≤ D := le_of_not_gt hprofile
      have htriangle : |K z - R| ≤ |K z - M z| + |M z - R| := by
        calc
          |K z - R| = |(K z - M z) + (M z - R)| := by congr 1; ring
          _ ≤ |K z - M z| + |M z - R| := abs_add_le _ _
      linarith
  calc
    μ.real {z | epsilon + D < |K z - R|} ≤
        μ.real ({z | epsilon < |K z - M z|} ∪ {z | D < |M z - R|}) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real {z | epsilon < |K z - M z|} + μ.real {z | D < |M z - R|} :=
      measureReal_union_le _ _
    _ ≤ μ.real (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusTailEvent
        n r x y delta epsilon) +
        uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta + Q := by
      linarith

end

end MMNNTrain
