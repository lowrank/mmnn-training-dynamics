import MMNNTrain.Scaffold.Probability.Concentration.FiniteEmpiricalMeanHoeffding
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordProfileMean
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitCompactifiedJoint
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChord

/-!
Pointwise Hoeffding concentration for the compactified finite inner-kernel
chord.  Each coordinate summand is defined by its removable-singularity
formula, so its `[-1,1]` bound is uniform across the diagonal.  No endpoint
or source mesh is introduced here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- One frequency/phase pair's contribution to the compactified inner-kernel
chord. -/
def initializationCompactifiedChordSummand
    (n r : ℕ) (x y z : ℝ) (j : Fin n)
    (ω : InitializationCoordinate n r → ℝ) : ℝ :=
  if x = y then
    ω (.innerFrequency j) *
      Real.cos (ω (.innerFrequency j) * x + ω (.innerPhase j)) *
        Real.sin (ω (.innerFrequency j) * z + ω (.innerPhase j))
  else
    ((Real.sin (ω (.innerFrequency j) * x + ω (.innerPhase j)) -
      Real.sin (ω (.innerFrequency j) * y + ω (.innerPhase j))) / (x - y)) *
        Real.sin (ω (.innerFrequency j) * z + ω (.innerPhase j))

theorem measurable_initializationCompactifiedChordSummand
    (n r : ℕ) (x y z : ℝ) (j : Fin n) :
    Measurable (initializationCompactifiedChordSummand n r x y z j) := by
  unfold initializationCompactifiedChordSummand
  split_ifs <;> fun_prop

theorem initialization_compactifiedChordSummand_iIndepFun
    (n r : ℕ) (x y z : ℝ) :
    iIndepFun (fun j ω ↦ initializationCompactifiedChordSummand n r x y z j ω)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  refine (initialization_uniformFixedBlockHiddenChordBlock_iIndepFun n r).comp
    (fun _ u ↦ if x = y then
      u 0 * Real.cos (u 0 * x + u 1) * Real.sin (u 0 * z + u 1)
    else ((Real.sin (u 0 * x + u 1) - Real.sin (u 0 * y + u 1)) / (x - y)) *
      Real.sin (u 0 * z + u 1)) (fun _ ↦ by split_ifs <;> fun_prop) |>.congr ?_
  intro j
  filter_upwards with ω
  simp [initializationCompactifiedChordSummand,
    initializationUniformFixedBlockChordCoordinate]

/-- The coordinate summand remains in `[-1,1]`, including at the diagonal. -/
theorem initializationCompactifiedChordSummand_mem_Icc
    (n r : ℕ) (x y z : ℝ) (j : Fin n) :
    ∀ᵐ ω ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      initializationCompactifiedChordSummand n r x y z j ω ∈ Set.Icc (-1) 1 := by
  filter_upwards [ae_mem_unitInterval_initialization_innerFrequency n r j] with ω hω
  apply abs_le.mp
  have hfrequency : |ω (.innerFrequency j)| ≤ 1 := abs_le.mpr hω
  by_cases hxy : x = y
  · unfold initializationCompactifiedChordSummand
    rw [if_pos hxy, abs_mul, abs_mul]
    exact mul_le_one₀
      (mul_le_one₀ hfrequency (abs_nonneg _) (Real.abs_cos_le_one _))
      (abs_nonneg _) (Real.abs_sin_le_one _)
  · unfold initializationCompactifiedChordSummand
    rw [if_neg hxy, abs_mul, abs_div]
    have hsine :
        |Real.sin (ω (.innerFrequency j) * x + ω (.innerPhase j)) -
          Real.sin (ω (.innerFrequency j) * y + ω (.innerPhase j))| ≤
          |ω (.innerFrequency j)| * |x - y| := by
      calc
        _ ≤ |(ω (.innerFrequency j) * x + ω (.innerPhase j)) -
            (ω (.innerFrequency j) * y + ω (.innerPhase j))| :=
          Real.abs_sin_sub_sin_le _ _
        _ = |ω (.innerFrequency j)| * |x - y| := by
          rw [show ω (.innerFrequency j) * x + ω (.innerPhase j) -
              (ω (.innerFrequency j) * y + ω (.innerPhase j)) =
              ω (.innerFrequency j) * (x - y) by ring, abs_mul]
    have hdenom : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hquot :
        |Real.sin (ω (.innerFrequency j) * x + ω (.innerPhase j)) -
          Real.sin (ω (.innerFrequency j) * y + ω (.innerPhase j))| / |x - y| ≤ 1 := by
      calc
        _ ≤ (|ω (.innerFrequency j)| * |x - y|) / |x - y| :=
          div_le_div_of_nonneg_right hsine hdenom.le
        _ = |ω (.innerFrequency j)| := by field_simp
        _ ≤ 1 := hfrequency
    change
      (|Real.sin (ω (.innerFrequency j) * x + ω (.innerPhase j)) -
          Real.sin (ω (.innerFrequency j) * y + ω (.innerPhase j))| / |x - y|) *
        |Real.sin (ω (.innerFrequency j) * z + ω (.innerPhase j))| ≤ 1
    exact mul_le_one₀ hquot (abs_nonneg _) (Real.abs_sin_le_one _)

/-- One compactified coordinate summand has the limiting compactified chord
section as its exact expectation. -/
theorem integral_initializationCompactifiedChordSummand_eq
    (n r : ℕ) (x y z : ℝ) (j : Fin n) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))[
        initializationCompactifiedChordSummand n r x y z j] =
      uniformSineFeatureLimitCompactifiedChordSection x y z := by
  let F : (Fin 2 → ℝ) → ℝ := fun u ↦ if x = y then
    u 0 * Real.cos (u 0 * x + u 1) * Real.sin (u 0 * z + u 1)
  else ((Real.sin (u 0 * x + u 1) - Real.sin (u 0 * y + u 1)) / (x - y)) *
    Real.sin (u 0 * z + u 1)
  have hF : AEStronglyMeasurable F
      (Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) := by
    apply Measurable.aestronglyMeasurable
    dsimp only [F]
    split_ifs <;> fun_prop
  have hlaw := initialization_uniformFixedBlockChordPair_hasLaw n r j
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))[
          initializationCompactifiedChordSummand n r x y z j] =
        ∫ u, F u ∂Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure) := by
      change (∫ ω, F (fun q ↦ ω (initializationUniformFixedBlockChordCoordinate n r j q))
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))) = _
      simpa only [F, Function.comp_apply] using hlaw.integral_comp hF
    _ = uniformSineFeatureLimitCompactifiedChordSection x y z := by
      by_cases hxy : x = y
      · subst y
        simp only [F, ↓reduceIte,
          uniformSineFeatureLimitCompactifiedChordSection_self,
          uniformSineFeatureLimitDiagonalChordSection]
      · rw [uniformSineFeatureLimitCompactifiedChordSection_of_ne hxy]
        simp only [F, hxy, if_false, sub_mul, div_mul_eq_mul_div]
        let ν : Measure (Fin 2 → ℝ) :=
          Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
        let _ : IsFiniteMeasure ν := by
          dsimp only [ν]
          infer_instance
        have hx : Integrable (fun u : Fin 2 → ℝ ↦
            Real.sin (u 0 * x + u 1) * Real.sin (u 0 * z + u 1))
            ν := by
          apply Integrable.of_bound (by fun_prop : Continuous (fun u : Fin 2 → ℝ ↦
            Real.sin (u 0 * x + u 1) * Real.sin (u 0 * z + u 1))).aestronglyMeasurable 1
          filter_upwards with u
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
        have hy : Integrable (fun u : Fin 2 → ℝ ↦
            Real.sin (u 0 * y + u 1) * Real.sin (u 0 * z + u 1))
            ν := by
          apply Integrable.of_bound (by fun_prop : Continuous (fun u : Fin 2 → ℝ ↦
            Real.sin (u 0 * y + u 1) * Real.sin (u 0 * z + u 1))).aestronglyMeasurable 1
          filter_upwards with u
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
        change (∫ u, (Real.sin (u 0 * x + u 1) * Real.sin (u 0 * z + u 1) -
            Real.sin (u 0 * y + u 1) * Real.sin (u 0 * z + u 1)) / (x - y) ∂ν) = _
        rw [integral_div, integral_sub hx hy]
        rfl

/-- The literal initialized compactified chord is the empirical average of
the coordinate summands. -/
theorem innerKernelCompactifiedChord_initialization_eq_average
    {n r : ℕ} (ω : InitializationCoordinate n r → ℝ) (x y z : ℝ) :
    innerKernelCompactifiedChord
      (fixedParametersOfUniformFixedBlock (r := r) (initializationUniformFixedBlock n r ω))
      x y z =
      (n : ℝ)⁻¹ * ∑ j, initializationCompactifiedChordSummand n r x y z j ω := by
  by_cases hxy : x = y
  · subst y
    rw [innerKernelCompactifiedChord_eq_derivative]
    unfold innerKernelLeftDerivative initializationCompactifiedChordSummand
      initializationUniformFixedBlock fixedParametersOfUniformFixedBlock innerFeature
    simp only [↓reduceIte, one_div]
  · rw [innerKernelCompactifiedChord_eq_quotient _ hxy]
    unfold innerKernel innerKernelNumerator initializationCompactifiedChordSummand
      initializationUniformFixedBlock fixedParametersOfUniformFixedBlock innerFeature
    simp only [hxy, if_false, one_div, mul_add]
    have hcancel :
        ((n : ℝ)⁻¹ * 1 + (n : ℝ)⁻¹ * ∑ j,
            Real.sin (ω (.innerFrequency j) * x + ω (.innerPhase j)) *
              Real.sin (ω (.innerFrequency j) * z + ω (.innerPhase j))) -
          ((n : ℝ)⁻¹ * 1 + (n : ℝ)⁻¹ * ∑ j,
            Real.sin (ω (.innerFrequency j) * y + ω (.innerPhase j)) *
              Real.sin (ω (.innerFrequency j) * z + ω (.innerPhase j))) =
        (n : ℝ)⁻¹ * ((∑ j,
            Real.sin (ω (.innerFrequency j) * x + ω (.innerPhase j)) *
              Real.sin (ω (.innerFrequency j) * z + ω (.innerPhase j))) -
          ∑ j, Real.sin (ω (.innerFrequency j) * y + ω (.innerPhase j)) *
              Real.sin (ω (.innerFrequency j) * z + ω (.innerPhase j))) := by ring
    rw [hcancel, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The raw compactified summand sum has a two-sided Hoeffding tail around
width times the limiting compactified section. -/
theorem initializationCompactifiedChordSummandSum_absTail_measureReal_le
    (n r : ℕ) (x y z ε : ℝ) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {ω | ε ≤ |(∑ j, initializationCompactifiedChordSummand n r x y z j ω) -
        (n : ℝ) * uniformSineFeatureLimitCompactifiedChordSection x y z|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-1) 1)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ := fun j ↦
    initializationCompactifiedChordSummand n r x y z j
  have hsumMean : ∑ j, μ[X j] =
      (n : ℝ) * uniformSineFeatureLimitCompactifiedChordSection x y z := by
    calc
      _ = ∑ _j : Fin n, uniformSineFeatureLimitCompactifiedChordSection x y z := by
        apply Finset.sum_congr rfl
        intro j _
        exact integral_initializationCompactifiedChordSummand_eq n r x y z j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  have hpos := measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc μ X
    (initialization_compactifiedChordSummand_iIndepFun n r x y z)
    (fun j ↦ (measurable_initializationCompactifiedChordSummand n r x y z j).aemeasurable)
    (fun j ↦ initializationCompactifiedChordSummand_mem_Icc n r x y z j)
    (s := Finset.univ) hε
  have hneg := measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc μ X
    (initialization_compactifiedChordSummand_iIndepFun n r x y z)
    (fun j ↦ (measurable_initializationCompactifiedChordSummand n r x y z j).aemeasurable)
    (fun j ↦ initializationCompactifiedChordSummand_mem_Icc n r x y z j)
    (s := Finset.univ) hε
  have hneg' : μ.real {ω | ε ≤ -(∑ j, (X j ω - μ[X j]))} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance (-1) 1)) := by
    rw [show {ω | ε ≤ -(∑ j, (X j ω - μ[X j]))} =
        {ω | ∑ j, (X j ω - μ[X j]) ≤ -ε} by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith]
    exact hneg
  have hevent : {ω | ε ≤ |(∑ j, X j ω) - ∑ j, μ[X j]|} =
      {ω | ε ≤ ∑ j, (X j ω - μ[X j])} ∪
      {ω | ε ≤ -(∑ j, (X j ω - μ[X j]))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_sub_distrib]
    exact le_abs
  change μ.real {ω | ε ≤ |(∑ j, X j ω) -
      (n : ℝ) * uniformSineFeatureLimitCompactifiedChordSection x y z|} ≤ _
  rw [← hsumMean, hevent]
  calc
    μ.real ({ω | ε ≤ ∑ j, (X j ω - μ[X j])} ∪
        {ω | ε ≤ -(∑ j, (X j ω - μ[X j]))}) ≤
      μ.real {ω | ε ≤ ∑ j, (X j ω - μ[X j])} +
        μ.real {ω | ε ≤ -(∑ j, (X j ω - μ[X j]))} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)) +
        Real.exp (-ε ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)) := add_le_add hpos hneg'
    _ = 2 * Real.exp (-ε ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)) := by ring

/-- Fixed endpoints and source point obey a direct pointwise Hoeffding law
for the compactified finite chord, with no diagonal loss. -/
theorem innerKernelCompactifiedChord_pointwise_absTail_measureReal_le
    {n r : ℕ} (hn : n ≠ 0) (x y z ε : ℝ) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {ω | ε ≤ |innerKernelCompactifiedChord
        (fixedParametersOfUniformFixedBlock (r := r) (initializationUniformFixedBlock n r ω))
        x y z - uniformSineFeatureLimitCompactifiedChordSection x y z|} ≤
      2 * Real.exp (-((n : ℝ) * ε) ^ 2 /
        (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-1) 1)) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hset :
      {ω | ε ≤ |innerKernelCompactifiedChord
        (fixedParametersOfUniformFixedBlock (r := r) (initializationUniformFixedBlock n r ω))
        x y z - uniformSineFeatureLimitCompactifiedChordSection x y z|} =
      {ω | (n : ℝ) * ε ≤
        |(∑ j, initializationCompactifiedChordSummand n r x y z j ω) -
          (n : ℝ) * uniformSineFeatureLimitCompactifiedChordSection x y z|} := by
    ext ω
    change (ε ≤ |innerKernelCompactifiedChord
      (fixedParametersOfUniformFixedBlock (r := r) (initializationUniformFixedBlock n r ω))
      x y z - uniformSineFeatureLimitCompactifiedChordSection x y z|) ↔
      (n : ℝ) * ε ≤
        |(∑ j, initializationCompactifiedChordSummand n r x y z j ω) -
          (n : ℝ) * uniformSineFeatureLimitCompactifiedChordSection x y z|
    rw [innerKernelCompactifiedChord_initialization_eq_average]
    have hrewrite :
        (n : ℝ)⁻¹ * ∑ j, initializationCompactifiedChordSummand n r x y z j ω -
            uniformSineFeatureLimitCompactifiedChordSection x y z =
          (n : ℝ)⁻¹ * ((∑ j, initializationCompactifiedChordSummand n r x y z j ω) -
            (n : ℝ) * uniformSineFeatureLimitCompactifiedChordSection x y z) := by
      field_simp
    rw [hrewrite, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
    rw [inv_mul_eq_div, le_div_iff₀ hnpos]
    rw [mul_comm ε (n : ℝ)]
  rw [hset]
  exact initializationCompactifiedChordSummandSum_absTail_measureReal_le
    n r x y z ((n : ℝ) * ε) (mul_nonneg (Nat.cast_nonneg n) hε)

end

end MMNNTrain
