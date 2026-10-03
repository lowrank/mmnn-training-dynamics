import MMNNTrain.Scaffold.Probability.Concentration.FiniteEmpiricalMeanHoeffding
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordProfileIndependence

/-!
Hoeffding concentration for the raw uniformly initialized sine-chord profile.

The center is its literal finite population mean.  This module supplies an
unconditional profile tail; identifying that mean with a deterministic kernel
profile is a separate analytic calculation.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The literal population mean of the raw uniform-block sine-chord profile. -/
def initializationUniformFixedBlockHiddenChordProfileMean
    (n r : ℕ) (x y : ℝ) : ℝ :=
  ∑ j, (initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ))[
      initializationUniformFixedBlockHiddenChordProfileSummand n r x y j]

/-- The upper deviation of the raw uniform-block sine-chord profile has the
finite independent-summand Hoeffding bound. -/
theorem initializationUniformFixedBlockHiddenChordProfile_measureReal_sub_mean_ge_le
    (n r : ℕ) (x y ε : ℝ) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ initializationUniformFixedBlockHiddenChordProfile n r x y z -
        initializationUniformFixedBlockHiddenChordProfileMean n r x y} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ := fun j =>
    initializationUniformFixedBlockHiddenChordProfileSummand n r x y j
  have h := measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc μ X
    (initialization_uniformFixedBlockHiddenChordProfileSummand_iIndepFun n r x y)
    (fun j => (measurable_initializationUniformFixedBlockHiddenChordProfileSummand
      n r x y j).aemeasurable)
    (fun j => initializationUniformFixedBlockHiddenChordProfileSummand_mem_Icc n r x y j)
    (s := Finset.univ) hε
  simpa only [μ, X, initializationUniformFixedBlockHiddenChordProfile,
    initializationUniformFixedBlockHiddenChordProfileMean, Finset.sum_sub_distrib] using h

/-- The lower deviation of the raw uniform-block sine-chord profile has the
matching finite independent-summand Hoeffding bound. -/
theorem initializationUniformFixedBlockHiddenChordProfile_measureReal_sub_mean_le_neg_le
    (n r : ℕ) (x y ε : ℝ) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | initializationUniformFixedBlockHiddenChordProfile n r x y z -
        initializationUniformFixedBlockHiddenChordProfileMean n r x y ≤ -ε} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ := fun j =>
    initializationUniformFixedBlockHiddenChordProfileSummand n r x y j
  have h := measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc μ X
    (initialization_uniformFixedBlockHiddenChordProfileSummand_iIndepFun n r x y)
    (fun j => (measurable_initializationUniformFixedBlockHiddenChordProfileSummand
      n r x y j).aemeasurable)
    (fun j => initializationUniformFixedBlockHiddenChordProfileSummand_mem_Icc n r x y j)
    (s := Finset.univ) hε
  simpa only [μ, X, initializationUniformFixedBlockHiddenChordProfile,
    initializationUniformFixedBlockHiddenChordProfileMean, Finset.sum_sub_distrib] using h

/-- The raw uniform-block sine-chord profile has a two-sided Hoeffding tail
around its literal finite population mean. -/
theorem initializationUniformFixedBlockHiddenChordProfile_absTail_measureReal_le
    (n r : ℕ) (x y ε : ℝ) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |initializationUniformFixedBlockHiddenChordProfile n r x y z -
        initializationUniformFixedBlockHiddenChordProfileMean n r x y|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) := by
  have hPos := initializationUniformFixedBlockHiddenChordProfile_measureReal_sub_mean_ge_le
    n r x y ε hε
  have hNeg := initializationUniformFixedBlockHiddenChordProfile_measureReal_sub_mean_le_neg_le
    n r x y ε hε
  have hNeg' :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ -(initializationUniformFixedBlockHiddenChordProfile n r x y z -
          initializationUniformFixedBlockHiddenChordProfileMean n r x y)} ≤
        Real.exp (-ε ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4)) := by
    rw [show {z | ε ≤ -(initializationUniformFixedBlockHiddenChordProfile n r x y z -
        initializationUniformFixedBlockHiddenChordProfileMean n r x y)} =
        {z | initializationUniformFixedBlockHiddenChordProfile n r x y z -
          initializationUniformFixedBlockHiddenChordProfileMean n r x y ≤ -ε} by
      ext z
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro hz <;> linarith]
    exact hNeg
  have hset : {z | ε ≤ |initializationUniformFixedBlockHiddenChordProfile n r x y z -
      initializationUniformFixedBlockHiddenChordProfileMean n r x y|} =
      {z | ε ≤ initializationUniformFixedBlockHiddenChordProfile n r x y z -
        initializationUniformFixedBlockHiddenChordProfileMean n r x y} ∪
      {z | ε ≤ -(initializationUniformFixedBlockHiddenChordProfile n r x y z -
        initializationUniformFixedBlockHiddenChordProfileMean n r x y)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        ({z | ε ≤ initializationUniformFixedBlockHiddenChordProfile n r x y z -
          initializationUniformFixedBlockHiddenChordProfileMean n r x y} ∪
        {z | ε ≤ -(initializationUniformFixedBlockHiddenChordProfile n r x y z -
          initializationUniformFixedBlockHiddenChordProfileMean n r x y)}) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε ≤ initializationUniformFixedBlockHiddenChordProfile n r x y z -
            initializationUniformFixedBlockHiddenChordProfileMean n r x y} +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε ≤ -(initializationUniformFixedBlockHiddenChordProfile n r x y z -
            initializationUniformFixedBlockHiddenChordProfileMean n r x y)} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) +
      Real.exp (-ε ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance 0 4)) := by ring

end

end MMNNTrain
