import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockCompactifiedChordUniformHoeffding
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureHilbertIdentity
import MMNNTrain.Model.Operators.InnerKernelCrossBounds
import MMNNTrain.Model.Initialization.InitializationAllFrequencySupport
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedDomination
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedGram
import MMNNTrain.Model.MathematicalAdapters.CompactifiedChordFiniteGrid
import MMNNTrain.Initialization.Compression.Spectral.InitializationFiniteSourceGridUnion
import MMNNTrain.Scaffold.Analysis.Asymptotics.PolynomialExponentialNatDecay
import MMNNTrain.Scaffold.LinearAlgebra.FiniteRankFiveSingularValueCompactness
import Mathlib.LinearAlgebra.Matrix.Rank
import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramEigenvalueLowerBound
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureFiniteTripleKernelFiveMatrixUniformMargin
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureGeneralFiniteTripleKernelFiveMatrix
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitCompactSectionContinuity
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitPointChordFiveMatrix
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockHiddenChordProfileMean
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitSectionNonzero
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureTripleKernelFiveMatrix
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitPointChordAeNonzero
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitCompactifiedFiveMatrix
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureCompactSupport
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.ContinuousMap.Polynomial

/-!
## Mathematical correspondence

Role: Supporting estimates, not a claim of standalone full-lemma closure.
Mathematical content: Proves point-kernel approximation and reference five-direction margins, and a
fixed-fibre Gaussian small-ball bound given an adapted positive determinant.
Lean entry:
`exists_measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_kernelAdapted_det_pos`.
Manuscript references (secondary): `lem: surrogate five nondegeneracy`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/


/-!
# `lem: surrogate five nondegeneracy`

This canonical paper owner contains the verified point-kernel concentration,
chord-profile transfer, deterministic point-reference five-direction margin,
and finite-fibre conditional Gaussian small-ball steps. The full manuscript
lemma remains open: these results have not yet been upgraded to a uniform
fifth-singular-value margin and small-ball estimate for the actual random
compressed-phase field over the required chart.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

/-- One independent frequency--phase row of the empirical point kernel. -/
def initializationPointKernelSummand (n r : ℕ) (x y : ℝ) (j : Fin n)
    (ω : InitializationCoordinate n r → ℝ) : ℝ :=
  Real.sin (ω (.innerFrequency j) * x + ω (.innerPhase j)) *
    Real.sin (ω (.innerFrequency j) * y + ω (.innerPhase j))

theorem measurable_initializationPointKernelSummand
    (n r : ℕ) (x y : ℝ) (j : Fin n) :
    Measurable (initializationPointKernelSummand n r x y j) := by
  unfold initializationPointKernelSummand
  fun_prop

theorem initialization_pointKernelSummand_iIndepFun
    (n r : ℕ) (x y : ℝ) :
    iIndepFun (fun j ω ↦ initializationPointKernelSummand n r x y j ω)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  refine (initialization_uniformFixedBlockHiddenChordBlock_iIndepFun n r).comp
    (fun _ u ↦ Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1))
    (fun _ ↦ by fun_prop) |>.congr ?_
  intro j
  filter_upwards with ω
  simp [initializationPointKernelSummand,
    initializationUniformFixedBlockChordCoordinate]

theorem initializationPointKernelSummand_mem_Icc
    (n r : ℕ) (x y : ℝ) (j : Fin n) :
    ∀ᵐ ω ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      initializationPointKernelSummand n r x y j ω ∈ Icc (-1) 1 := by
  filter_upwards with ω
  apply abs_le.mp
  unfold initializationPointKernelSummand
  rw [abs_mul]
  exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _)
    (Real.abs_sin_le_one _)

theorem integral_initializationPointKernelSummand_eq
    (n r : ℕ) (x y : ℝ) (j : Fin n) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))[
        initializationPointKernelSummand n r x y j] =
      uniformSineFeatureInner x y := by
  let F : (Fin 2 → ℝ) → ℝ := fun u ↦
    Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1)
  have hF : AEStronglyMeasurable F
      (Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)) := by
    apply Measurable.aestronglyMeasurable
    dsimp only [F]
    fun_prop
  have hlaw := initialization_uniformFixedBlockChordPair_hasLaw n r j
  change (∫ ω, F (fun q ↦ ω (initializationUniformFixedBlockChordCoordinate n r j q))
    ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))) = _
  simpa only [F, Function.comp_apply, uniformSineFeatureInner] using
    hlaw.integral_comp hF

/-- The finite kernel is the row average plus its deterministic constant. -/
theorem innerKernel_initialization_eq_pointKernel_average
    {n r : ℕ} (ω : InitializationCoordinate n r → ℝ) (x y : ℝ) :
    innerKernel
      (fixedParametersOfUniformFixedBlock (r := r) (initializationUniformFixedBlock n r ω))
      x y =
      (n : ℝ)⁻¹ * (1 + ∑ j, initializationPointKernelSummand n r x y j ω) := by
  unfold innerKernel innerKernelNumerator initializationPointKernelSummand
    initializationUniformFixedBlock fixedParametersOfUniformFixedBlock innerFeature
  simp

/-- Two-sided Hoeffding concentration of the centered point-kernel row sum. -/
theorem initializationPointKernelSummandSum_absTail_measureReal_le
    (n r : ℕ) (x y ε : ℝ) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {ω | ε ≤ |(∑ j, initializationPointKernelSummand n r x y j ω) -
        (n : ℝ) * uniformSineFeatureInner x y|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-1) 1)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ := fun j ↦
    initializationPointKernelSummand n r x y j
  have hsumMean : ∑ j, μ[X j] =
      (n : ℝ) * uniformSineFeatureInner x y := by
    calc
      _ = ∑ _j : Fin n, uniformSineFeatureInner x y := by
        apply Finset.sum_congr rfl
        intro j _
        exact integral_initializationPointKernelSummand_eq n r x y j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
  have hpos := measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc μ X
    (initialization_pointKernelSummand_iIndepFun n r x y)
    (fun j ↦ (measurable_initializationPointKernelSummand n r x y j).aemeasurable)
    (fun j ↦ initializationPointKernelSummand_mem_Icc n r x y j)
    (s := Finset.univ) hε
  have hneg := measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc μ X
    (initialization_pointKernelSummand_iIndepFun n r x y)
    (fun j ↦ (measurable_initializationPointKernelSummand n r x y j).aemeasurable)
    (fun j ↦ initializationPointKernelSummand_mem_Icc n r x y j)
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
      (n : ℝ) * uniformSineFeatureInner x y|} ≤ _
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

/-- Pointwise concentration of the empirical sine-product kernel; the `1/n`
constant in `innerKernel` is removed before centering. -/
theorem initializationPointKernel_pointwise_absTail_measureReal_le
    {n r : ℕ} (hn : n ≠ 0) (x y ε : ℝ) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {ω | ε ≤ |innerKernel
        (fixedParametersOfUniformFixedBlock (r := r)
          (initializationUniformFixedBlock n r ω)) x y -
        (n : ℝ)⁻¹ - uniformSineFeatureInner x y|} ≤
      2 * Real.exp (-((n : ℝ) * ε) ^ 2 /
        (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-1) 1)) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hset :
      {ω | ε ≤ |innerKernel
        (fixedParametersOfUniformFixedBlock (r := r)
          (initializationUniformFixedBlock n r ω)) x y -
        (n : ℝ)⁻¹ - uniformSineFeatureInner x y|} =
      {ω | (n : ℝ) * ε ≤
        |(∑ j, initializationPointKernelSummand n r x y j ω) -
          (n : ℝ) * uniformSineFeatureInner x y|} := by
    ext ω
    change (ε ≤ |innerKernel
      (fixedParametersOfUniformFixedBlock (r := r)
        (initializationUniformFixedBlock n r ω)) x y -
      (n : ℝ)⁻¹ - uniformSineFeatureInner x y|) ↔ _
    rw [innerKernel_initialization_eq_pointKernel_average]
    have hrewrite :
        (n : ℝ)⁻¹ * (1 + ∑ j, initializationPointKernelSummand n r x y j ω) -
            (n : ℝ)⁻¹ - uniformSineFeatureInner x y =
          (n : ℝ)⁻¹ * ((∑ j, initializationPointKernelSummand n r x y j ω) -
            (n : ℝ) * uniformSineFeatureInner x y) := by
      field_simp
      ring
    rw [hrewrite, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
    rw [inv_mul_eq_div, le_div_iff₀ hnpos]
    rw [mul_comm ε (n : ℝ)]
    rfl
  rw [hset]
  exact initializationPointKernelSummandSum_absTail_measureReal_le
    n r x y ((n : ℝ) * ε) (mul_nonneg (Nat.cast_nonneg n) hε)

private abbrev pointKernelTwoCoordinateMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)

private theorem ae_pointKernel_frequency_mem_unitInterval :
    ∀ᵐ u ∂pointKernelTwoCoordinateMeasure,
      u 0 ∈ Icc (-1 : ℝ) 1 := by
  have hsource :
      ∀ᵐ w ∂normalizedIntervalMeasure, w ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
      (1 / 2 : ENNReal)
  exact Measure.tendsto_eval_ae_ae.eventually hsource

private theorem integrable_pointKernelIntegrand (x y : ℝ) :
    Integrable (fun u : Fin 2 → ℝ ↦
      Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1))
      pointKernelTwoCoordinateMeasure := by
  let f : (Fin 2 → ℝ) → ℝ := fun u ↦
    Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1)
  have _ : IsFiniteMeasure pointKernelTwoCoordinateMeasure := by
    dsimp [pointKernelTwoCoordinateMeasure]
    infer_instance
  have hmeas : Measurable f := by
    dsimp [f]
    fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _)
    (Real.abs_sin_le_one _)

/-- The population point kernel is one-Lipschitz in the two source variables
with their `ℓ¹` distance. -/
theorem abs_uniformSineFeatureInner_sub_le_sourceDistance (x y x' y' : ℝ) :
    |uniformSineFeatureInner x y - uniformSineFeatureInner x' y'| ≤
      |x - x'| + |y - y'| := by
  let f : (Fin 2 → ℝ) → ℝ := fun u ↦
    Real.sin (u 0 * x + u 1) * Real.sin (u 0 * y + u 1)
  let g : (Fin 2 → ℝ) → ℝ := fun u ↦
    Real.sin (u 0 * x' + u 1) * Real.sin (u 0 * y' + u 1)
  have hf : Integrable f pointKernelTwoCoordinateMeasure :=
    integrable_pointKernelIntegrand x y
  have hg : Integrable g pointKernelTwoCoordinateMeasure :=
    integrable_pointKernelIntegrand x' y'
  have hpoint : ∀ᵐ u ∂pointKernelTwoCoordinateMeasure,
      |f u - g u| ≤ |x - x'| + |y - y'| := by
    filter_upwards [ae_pointKernel_frequency_mem_unitInterval] with u hu
    have hw : |u 0| ≤ 1 := abs_le.mpr hu
    have hsinx :
        |Real.sin (u 0 * x + u 1) - Real.sin (u 0 * x' + u 1)| ≤
          |x - x'| := by
      calc
        _ ≤ |(u 0 * x + u 1) - (u 0 * x' + u 1)| :=
          Real.abs_sin_sub_sin_le _ _
        _ = |u 0| * |x - x'| := by
          rw [show (u 0 * x + u 1) - (u 0 * x' + u 1) =
            u 0 * (x - x') by ring, abs_mul]
        _ ≤ |x - x'| := by nlinarith [abs_nonneg (x - x')]
    have hsiny :
        |Real.sin (u 0 * y + u 1) - Real.sin (u 0 * y' + u 1)| ≤
          |y - y'| := by
      calc
        _ ≤ |(u 0 * y + u 1) - (u 0 * y' + u 1)| :=
          Real.abs_sin_sub_sin_le _ _
        _ = |u 0| * |y - y'| := by
          rw [show (u 0 * y + u 1) - (u 0 * y' + u 1) =
            u 0 * (y - y') by ring, abs_mul]
        _ ≤ |y - y'| := by nlinarith [abs_nonneg (y - y')]
    have hidentity : f u - g u =
        (Real.sin (u 0 * x + u 1) - Real.sin (u 0 * x' + u 1)) *
            Real.sin (u 0 * y + u 1) +
          Real.sin (u 0 * x' + u 1) *
            (Real.sin (u 0 * y + u 1) - Real.sin (u 0 * y' + u 1)) := by
      dsimp [f, g]
      ring
    rw [hidentity]
    have hfirst :
        |(Real.sin (u 0 * x + u 1) - Real.sin (u 0 * x' + u 1)) *
          Real.sin (u 0 * y + u 1)| ≤ |x - x'| := by
      rw [abs_mul]
      calc
        _ ≤ |x - x'| * |Real.sin (u 0 * y + u 1)| :=
          mul_le_mul_of_nonneg_right hsinx (abs_nonneg _)
        _ ≤ |x - x'| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
            (abs_nonneg (x - x'))
        _ = |x - x'| := mul_one _
    have hsecond :
        |Real.sin (u 0 * x' + u 1) *
          (Real.sin (u 0 * y + u 1) - Real.sin (u 0 * y' + u 1))| ≤
            |y - y'| := by
      rw [abs_mul, mul_comm]
      calc
        _ ≤ |y - y'| * |Real.sin (u 0 * x' + u 1)| :=
          mul_le_mul_of_nonneg_right hsiny (abs_nonneg _)
        _ ≤ |y - y'| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
            (abs_nonneg (y - y'))
        _ = |y - y'| := mul_one _
    calc
      _ ≤ |(Real.sin (u 0 * x + u 1) - Real.sin (u 0 * x' + u 1)) *
            Real.sin (u 0 * y + u 1)| +
          |Real.sin (u 0 * x' + u 1) *
            (Real.sin (u 0 * y + u 1) - Real.sin (u 0 * y' + u 1))| :=
        abs_add_le _ _
      _ ≤ |x - x'| + |y - y'| := add_le_add hfirst hsecond
  change |(∫ u, f u ∂pointKernelTwoCoordinateMeasure) -
      ∫ u, g u ∂pointKernelTwoCoordinateMeasure| ≤ _
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  calc
    ‖∫ u, f u - g u ∂pointKernelTwoCoordinateMeasure‖ ≤
        (|x - x'| + |y - y'|) *
          pointKernelTwoCoordinateMeasure.real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [hpoint] with u hu
      simpa only [Real.norm_eq_abs] using hu
    _ = |x - x'| + |y - y'| := by simp [pointKernelTwoCoordinateMeasure]

private theorem initializationPointKernel_centeredError_sub_le
    {n r : ℕ} (hn : 0 < n) (ω : InitializationCoordinate n r → ℝ)
    (hfrequency : ω ∈ allInnerFrequencyUnitEvent n r)
    (x y x' y' : ℝ) :
    |(innerKernel
        (fixedParametersOfUniformFixedBlock (r := r)
          (initializationUniformFixedBlock n r ω)) x y - (n : ℝ)⁻¹ -
        uniformSineFeatureInner x y) -
      (innerKernel
        (fixedParametersOfUniformFixedBlock (r := r)
          (initializationUniformFixedBlock n r ω)) x' y' - (n : ℝ)⁻¹ -
        uniformSineFeatureInner x' y')| ≤
      2 * (|x - x'| + |y - y'|) := by
  let fixed := fixedParametersOfUniformFixedBlock (r := r)
    (initializationUniformFixedBlock n r ω)
  have hfixed : ∀ j : Fin n, |fixed.innerFrequency j| ≤ 1 := by
    intro j
    exact hfrequency j
  have hkernel : |innerKernel fixed x y - innerKernel fixed x' y'| ≤
      |x - x'| + |y - y'| := by
    calc
      |innerKernel fixed x y - innerKernel fixed x' y'| ≤
          |innerKernel fixed x y - innerKernel fixed x' y| +
            |innerKernel fixed x' y - innerKernel fixed x' y'| :=
        abs_sub_le _ _ _
      _ ≤ |x - x'| + |y - y'| := add_le_add
        (abs_innerKernel_sub_left_le_of_abs_innerFrequency_le_one
          fixed hn x x' y hfixed)
        (abs_innerKernel_sub_right_le_of_abs_innerFrequency_le_one
          fixed hn x' y y' hfixed)
  have hpopulation := abs_uniformSineFeatureInner_sub_le_sourceDistance x y x' y'
  change |(innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y) -
      (innerKernel fixed x' y' - (n : ℝ)⁻¹ - uniformSineFeatureInner x' y')| ≤ _
  have hrewrite :
      (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y) -
        (innerKernel fixed x' y' - (n : ℝ)⁻¹ - uniformSineFeatureInner x' y') =
      (innerKernel fixed x y - innerKernel fixed x' y') -
        (uniformSineFeatureInner x y - uniformSineFeatureInner x' y') := by ring
  rw [hrewrite]
  calc
    |(innerKernel fixed x y - innerKernel fixed x' y') -
        (uniformSineFeatureInner x y - uniformSineFeatureInner x' y')| ≤
      |innerKernel fixed x y - innerKernel fixed x' y'| +
        |uniformSineFeatureInner x y - uniformSineFeatureInner x' y'| :=
      by
        simpa only [zero_sub, abs_neg, sub_zero] using
          abs_sub_le (innerKernel fixed x y - innerKernel fixed x' y') 0
            (uniformSineFeatureInner x y - uniformSineFeatureInner x' y')
    _ ≤ 2 * (|x - x'| + |y - y'|) := by
      have hpopulation' :
          |uniformSineFeatureInner x' y' - uniformSineFeatureInner x y| ≤
            |x - x'| + |y - y'| := by
        simpa only [abs_sub_comm] using hpopulation
      linarith

/-- The bad event for uniform point-kernel approximation over the source
square, with the exact finite-kernel constant removed. -/
def initializationPointKernelSquareUniformTailEvent
    (n r N : ℕ) (ε : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {ω | ∃ x ∈ Icc (-1 : ℝ) 1, ∃ y ∈ Icc (-1 : ℝ) 1,
    ε + 8 / (N : ℝ) ≤
      |innerKernel
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y - (n : ℝ)⁻¹ -
        uniformSineFeatureInner x y|}

/-- The Cartesian source grid charges one pointwise Hoeffding event for each
of its `(N+1)^2` points. -/
def initializationPointKernelSquareGridTailEvent
    (n r N : ℕ) (ε : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  ⋃ q ∈ compactifiedChordEndpointGrid N, {ω | ε ≤
    |innerKernel
        (fixedParametersOfUniformFixedBlock (r := r)
          (initializationUniformFixedBlock n r ω)) q.1 q.2 - (n : ℝ)⁻¹ -
      uniformSineFeatureInner q.1 q.2|}

/-- A uniform-square failure transfers to the Cartesian source grid on the
unit-frequency event, using the deterministic two-variable modulus. -/
theorem initializationPointKernelSquareUniformTailEvent_subset_grid
    {n r N : ℕ} (hn : 0 < n) (hN : 0 < N) (ε : ℝ) :
    allInnerFrequencyUnitEvent n r ∩
      initializationPointKernelSquareUniformTailEvent n r N ε ⊆
    initializationPointKernelSquareGridTailEvent n r N ε := by
  intro ω hω
  rcases hω with ⟨hfrequency, x, hx, y, hy, hbad⟩
  obtain ⟨x', hx', hxIcc, hxBound⟩ := compactifiedChordSourceGrid_covers hN x hx
  obtain ⟨y', hy', hyIcc, hyBound⟩ := compactifiedChordSourceGrid_covers hN y hy
  have hpair : (x', y') ∈ compactifiedChordEndpointGrid N :=
    Finset.mem_product.mpr ⟨hx', hy'⟩
  apply Set.mem_iUnion.mpr
  refine ⟨(x', y'), Set.mem_iUnion.mpr ⟨hpair, ?_⟩⟩
  change ε ≤
    |innerKernel
        (fixedParametersOfUniformFixedBlock (r := r)
          (initializationUniformFixedBlock n r ω)) x' y' - (n : ℝ)⁻¹ -
      uniformSineFeatureInner x' y'|
  have hmodulus := initializationPointKernel_centeredError_sub_le hn ω hfrequency
    x y x' y'
  have hdistance : |x - x'| + |y - y'| ≤ 4 / (N : ℝ) :=
    (add_le_add hxBound hyBound).trans_eq (by ring)
  have hvariation :
      |(innerKernel
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y - (n : ℝ)⁻¹ -
          uniformSineFeatureInner x y) -
        (innerKernel
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x' y' - (n : ℝ)⁻¹ -
          uniformSineFeatureInner x' y')| ≤ 8 / (N : ℝ) := by
    calc
      _ ≤ 2 * (|x - x'| + |y - y'|) := hmodulus
      _ ≤ 2 * (4 / (N : ℝ)) := by gcongr
      _ = 8 / (N : ℝ) := by ring
  have htriangle :
      |innerKernel
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y - (n : ℝ)⁻¹ -
        uniformSineFeatureInner x y| ≤
      8 / (N : ℝ) +
        |innerKernel
            (fixedParametersOfUniformFixedBlock (r := r)
              (initializationUniformFixedBlock n r ω)) x' y' - (n : ℝ)⁻¹ -
          uniformSineFeatureInner x' y'| := by
    calc
      _ ≤ |(innerKernel
            (fixedParametersOfUniformFixedBlock (r := r)
              (initializationUniformFixedBlock n r ω)) x y - (n : ℝ)⁻¹ -
            uniformSineFeatureInner x y) -
          (innerKernel
            (fixedParametersOfUniformFixedBlock (r := r)
              (initializationUniformFixedBlock n r ω)) x' y' - (n : ℝ)⁻¹ -
            uniformSineFeatureInner x' y')| +
          |innerKernel
            (fixedParametersOfUniformFixedBlock (r := r)
                (initializationUniformFixedBlock n r ω)) x' y' - (n : ℝ)⁻¹ -
            uniformSineFeatureInner x' y'| := by
        simpa only [sub_zero] using abs_sub_le _ _ (0 : ℝ)
      _ ≤ _ := add_le_add hvariation le_rfl
  linarith

/-- Uniform empirical-to-population point-kernel concentration on the full
source square, with the explicit Cartesian-net cost. -/
theorem initializationPointKernelSquareUniformTailEvent_measureReal_le
    {n r N : ℕ} (hn : n ≠ 0) (hN : 0 < N) (ε : ℝ) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPointKernelSquareUniformTailEvent n r N ε) ≤
      (((N + 1 : ℕ) : ℝ) ^ 2) *
        (2 * Real.exp (-((n : ℝ) * ε) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let grid := initializationPointKernelSquareGridTailEvent n r N ε
  let charge := 2 * Real.exp (-((n : ℝ) * ε) ^ 2 /
    (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
      boundedIntervalSubgaussianVariance (-1) 1))
  have hae : initializationPointKernelSquareUniformTailEvent n r N ε =ᵐ[μ]
      {ω | ω ∈ allInnerFrequencyUnitEvent n r ∧
        ω ∈ initializationPointKernelSquareUniformTailEvent n r N ε} := by
    filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with ω hω
    apply propext
    constructor
    · exact fun h ↦ ⟨hω, h⟩
    · exact fun h ↦ h.2
  change μ.real (initializationPointKernelSquareUniformTailEvent n r N ε) ≤ _
  rw [measureReal_congr hae]
  calc
    μ.real {ω | ω ∈ allInnerFrequencyUnitEvent n r ∧
      ω ∈ initializationPointKernelSquareUniformTailEvent n r N ε} ≤ μ.real grid :=
        measureReal_mono (by
          intro ω hω
          exact initializationPointKernelSquareUniformTailEvent_subset_grid
            (Nat.pos_of_ne_zero hn) hN ε hω) (measure_ne_top _ _)
    _ ≤ (((N + 1 : ℕ) : ℝ) ^ 2) * charge := by
      calc
        μ.real grid ≤
            ∑ q ∈ compactifiedChordEndpointGrid N, μ.real {ω | ε ≤
              |innerKernel
                  (fixedParametersOfUniformFixedBlock (r := r)
                    (initializationUniformFixedBlock n r ω)) q.1 q.2 - (n : ℝ)⁻¹ -
                uniformSineFeatureInner q.1 q.2|} := by
          simpa only [grid, initializationPointKernelSquareGridTailEvent] using
            measureReal_biUnion_finset_le (compactifiedChordEndpointGrid N)
              (fun q ↦ {ω | ε ≤
                |innerKernel
                    (fixedParametersOfUniformFixedBlock (r := r)
                      (initializationUniformFixedBlock n r ω)) q.1 q.2 - (n : ℝ)⁻¹ -
                  uniformSineFeatureInner q.1 q.2|})
        _ ≤ ∑ _q ∈ compactifiedChordEndpointGrid N, charge := by
          apply Finset.sum_le_sum
          intro q hq
          exact initializationPointKernel_pointwise_absTail_measureReal_le
            hn q.1 q.2 ε hε
        _ = (((N + 1 : ℕ) : ℝ) ^ 2) * charge := by
          rw [Finset.sum_const, card_compactifiedChordEndpointGrid hN]
          simp only [nsmul_eq_mul]
          push_cast
          ring

/-- At any fixed grid resolution and positive pointwise tolerance, the
uniform point-kernel failure is eventually below every inverse width power. -/
theorem eventually_initializationPointKernelSquareUniformTailEvent_measureReal_lt_inv_pow
    (rank : ℕ → ℕ) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (rank n) :
        Measure (InitializationCoordinate n (rank n) → ℝ)).real
          (initializationPointKernelSquareUniformTailEvent n (rank n) N ε) <
            ((n : ℝ) ^ m)⁻¹ := by
  let c : ℝ := ε ^ 2 / 2
  let K : ℝ := (((N + 1 : ℕ) : ℝ) ^ 2) * 2
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hsum {n : ℕ} :
      (∑ _j : Fin n, boundedIntervalSubgaussianVariance (-1) 1) =
        (1 : NNReal) * (n : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
  have hpowtail := eventually_natCast_pow_mul_exp_neg_mul_lt_inv_pow K c 0 m hc
  filter_upwards [(eventually_gt_atTop 0).and hpowtail] with n hn
  have hpowtail_n := hn.2
  have hn := hn.1
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hquadratic :
      -((n : ℝ) * ε) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1) =
        -(c * (n : ℝ)) := by
    rw [hsum]
    dsimp only [c]
    push_cast
    field_simp [hnReal.ne']
  have htail := initializationPointKernelSquareUniformTailEvent_measureReal_le
    (n := n) (r := rank n) (N := N) (Nat.ne_of_gt hn) hN ε hε.le
  calc
    (initializationProbabilitySpace n (rank n) :
      Measure (InitializationCoordinate n (rank n) → ℝ)).real
        (initializationPointKernelSquareUniformTailEvent n (rank n) N ε) ≤
      (((N + 1 : ℕ) : ℝ) ^ 2) *
        (2 * Real.exp (-((n : ℝ) * ε) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1))) := htail
    _ = K * Real.exp (-(c * (n : ℝ))) := by
      rw [hquadratic]
      dsimp only [K]
      ring
    _ < ((n : ℝ) ^ m)⁻¹ := by
      simpa only [K, pow_zero, one_mul] using hpowtail_n

#print axioms initializationPointKernel_pointwise_absTail_measureReal_le
#print axioms initializationPointKernelSquareUniformTailEvent_measureReal_le
#print axioms
  eventually_initializationPointKernelSquareUniformTailEvent_measureReal_lt_inv_pow

end

end MMNNTrain

/- The limiting-kernel injectivity step used to infer infinite rank. -/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem limitingKernelMultiplicationSandwich_injective_of_ae_ne_zero
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hv : ∀ᵐ z ∂normalizedIntervalMeasure,
      uniformSineFeatureCompactDensityExtension v z ≠ 0) :
    Function.Injective (fun f : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
      diagonalGaussianChordReferenceLimitKernelActionLinearMap
        (v * diagonalGaussianChordReferenceLimitKernelActionLinearMap f)) := by
  intro f g hfg
  have hmul : v * diagonalGaussianChordReferenceLimitKernelActionLinearMap f =
      v * diagonalGaussianChordReferenceLimitKernelActionLinearMap g :=
    diagonalGaussianChordReferenceLimitKernelActionLinearMap_injective hfg
  have hvSub : ∀ᵐ z ∂uniformSineFeatureCompactMeasure, v z ≠ 0 := by
    have hrestrict : ∀ᵐ z ∂normalizedIntervalMeasure.restrict (Set.Icc (-1 : ℝ) 1),
        uniformSineFeatureCompactDensityExtension v z ≠ 0 :=
      ae_restrict_of_ae hv
    have hsub := (ae_restrict_iff_subtype measurableSet_Icc).mp hrestrict
    filter_upwards [hsub] with z hz
    rw [uniformSineFeatureCompactDensityExtension_of_mem v z z.property] at hz
    exact hz
  have hkernelAE :
      (fun z : Set.Icc (-1 : ℝ) 1 ↦
        diagonalGaussianChordReferenceLimitKernelActionLinearMap f z) =ᵐ[
          uniformSineFeatureCompactMeasure]
      fun z ↦ diagonalGaussianChordReferenceLimitKernelActionLinearMap g z := by
    filter_upwards [hvSub] with z hz
    have hpoint := DFunLike.congr_fun hmul z
    change v z * diagonalGaussianChordReferenceLimitKernelActionLinearMap f z =
      v z * diagonalGaussianChordReferenceLimitKernelActionLinearMap g z at hpoint
    exact (mul_left_cancel₀ hz) hpoint
  haveI : Measure.IsOpenPosMeasure uniformSineFeatureCompactMeasure :=
    isOpenPosMeasure_uniformSineFeatureCompactMeasure
  have hkernel : diagonalGaussianChordReferenceLimitKernelActionLinearMap f =
      diagonalGaussianChordReferenceLimitKernelActionLinearMap g := by
    have heqfun := (Continuous.ae_eq_iff_eq uniformSineFeatureCompactMeasure
      (diagonalGaussianChordReferenceLimitKernelActionLinearMap f).continuous
      (diagonalGaussianChordReferenceLimitKernelActionLinearMap g).continuous).mp hkernelAE
    apply ContinuousMap.ext
    intro z
    exact congrFun heqfun z
  exact diagonalGaussianChordReferenceLimitKernelActionLinearMap_injective hkernel

/-- For each limiting point section, the actual limiting Gaussian-chord
kernel sandwich `K M_v K` is injective on compact continuous source data. -/
theorem limitingKernelMultiplicationSandwich_injective_point
    (x : Set.Icc (-1 : ℝ) 1) :
    Function.Injective (fun f : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
      diagonalGaussianChordReferenceLimitKernelActionLinearMap
        (uniformSineFeatureLimitPointCompactSection x *
          diagonalGaussianChordReferenceLimitKernelActionLinearMap f)) :=
  limitingKernelMultiplicationSandwich_injective_of_ae_ne_zero _
    (ae_ne_zero_uniformSineFeatureLimitPointCompactSection x)

/-- For every point of the compactified chord chart, the actual limiting
Gaussian-chord kernel sandwich `K M_v K` is injective on compact continuous
source data, including the derivative-valued diagonal section. -/
theorem limitingKernelMultiplicationSandwich_injective_compactifiedChord
    (x y : Set.Icc (-1 : ℝ) 1) :
    Function.Injective (fun f : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
      diagonalGaussianChordReferenceLimitKernelActionLinearMap
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y *
          diagonalGaussianChordReferenceLimitKernelActionLinearMap f)) :=
  limitingKernelMultiplicationSandwich_injective_of_ae_ne_zero _
    (ae_ne_zero_uniformSineFeatureLimitCompactifiedChordCompactSection
      x.property y.property)

private abbrev polynomialRestrictionIcc :
    Polynomial ℝ →ₗ[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  (Polynomial.toContinuousMapOnAlgHom (R := ℝ) (Set.Icc (-1 : ℝ) 1)).toLinearMap

private theorem polynomialRestriction_Icc_injective :
    Function.Injective polynomialRestrictionIcc := by
  intro p q hpq
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono
  intro x hx
  have hpqEval : polynomialRestrictionIcc p ⟨x, hx⟩ = polynomialRestrictionIcc q ⟨x, hx⟩ :=
    DFunLike.congr_fun hpq ⟨x, hx⟩
  have heq : p.eval x = q.eval x := by
    change p.eval x = q.eval x at hpqEval
    exact hpqEval
  change (p - q).eval x = 0
  rw [Polynomial.eval_sub, sub_eq_zero]
  exact heq

private theorem continuousMap_Icc_not_finiteDimensional :
    ¬ FiniteDimensional ℝ C(Set.Icc (-1 : ℝ) 1, ℝ) := by
  intro hfinite
  letI : FiniteDimensional ℝ C(Set.Icc (-1 : ℝ) 1, ℝ) := hfinite
  have hpolynomial : FiniteDimensional ℝ (Polynomial ℝ) :=
    FiniteDimensional.of_injective polynomialRestrictionIcc
      polynomialRestriction_Icc_injective
  letI : FiniteDimensional ℝ (Polynomial ℝ) := hpolynomial
  letI : Fintype ℕ :=
    FiniteDimensional.fintypeBasisIndex (Polynomial.basisMonomials ℝ)
  exact (Set.infinite_univ : Set.Infinite (Set.univ : Set ℕ)) Set.finite_univ

private theorem not_finiteDimensional_range_of_injective
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (hT : Function.Injective T)
    (hV : ¬ FiniteDimensional ℝ V) :
    ¬ FiniteDimensional ℝ (LinearMap.range T) := by
  intro hrange
  have hdomain : FiniteDimensional ℝ V :=
    FiniteDimensional.of_injective T.rangeRestrict (fun x y hxy ↦ hT (congrArg Subtype.val hxy))
  exact hV hdomain

private def limitingKernelMultiplicationSandwichLinearMap
    (v : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) →ₗ[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  diagonalGaussianChordReferenceLimitKernelActionLinearMap.comp
    ((LinearMap.mulLeft ℝ v).comp
      diagonalGaussianChordReferenceLimitKernelActionLinearMap)

/-- The continuous-source `K M_v K` map has infinite-dimensional range on each
limiting point section. This is the algebraic infinite-rank step; the paper's
Hilbert-space `K_*^{1/2} M_v K_*^{1/2}` fifth-singular margin remains separate. -/
theorem limitingKernelMultiplicationSandwich_point_range_not_finiteDimensional
    (x : Set.Icc (-1 : ℝ) 1) :
    ¬ FiniteDimensional ℝ (LinearMap.range
      (limitingKernelMultiplicationSandwichLinearMap
        (uniformSineFeatureLimitPointCompactSection x))) := by
  refine not_finiteDimensional_range_of_injective
    (limitingKernelMultiplicationSandwichLinearMap
      (uniformSineFeatureLimitPointCompactSection x)) ?_
    continuousMap_Icc_not_finiteDimensional
  intro f g hfg
  apply limitingKernelMultiplicationSandwich_injective_point x
  simpa [limitingKernelMultiplicationSandwichLinearMap, LinearMap.comp_apply,
    LinearMap.mulLeft_apply] using hfg

/-- The same continuous-source infinite-rank implication holds uniformly at
each compactified chord parameter, including the diagonal. -/
theorem limitingKernelMultiplicationSandwich_compactifiedChord_range_not_finiteDimensional
    (x y : Set.Icc (-1 : ℝ) 1) :
    ¬ FiniteDimensional ℝ (LinearMap.range
      (limitingKernelMultiplicationSandwichLinearMap
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y))) := by
  refine not_finiteDimensional_range_of_injective
    (limitingKernelMultiplicationSandwichLinearMap
      (uniformSineFeatureLimitCompactifiedChordCompactSection x y)) ?_
    continuousMap_Icc_not_finiteDimensional
  intro f g hfg
  apply limitingKernelMultiplicationSandwich_injective_compactifiedChord x y
  simpa [limitingKernelMultiplicationSandwichLinearMap, LinearMap.comp_apply,
    LinearMap.mulLeft_apply] using hfg

end

end MMNNTrain


set_option maxRecDepth 4096

/- The point-chart reference-margin subproof. -/

namespace MMNNTrain

open Filter Set

noncomputable section

/-- A positive determinant floor for the limiting triple-kernel reference
matrix, uniformly over the full point chart. -/
theorem exists_pos_uniform_pointTripleKernelFiveTestMatrixLimit_det_lower :
    ∃ d : ℝ, 0 < d ∧ ∀ x : Set.Icc (-1 : ℝ) 1,
      d ≤ (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
        (uniformSineFeatureLimitPointCompactSection x)).det := by
  have hsection : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
      uniformSineFeatureLimitPointCompactSection (x : ℝ)) :=
    continuous_uniformSineFeatureLimitPointCompactSection.comp continuous_subtype_val
  have hf : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
      (diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
        (uniformSineFeatureLimitPointCompactSection x)).det) :=
    continuous_det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit.comp hsection
  obtain ⟨d, hd, hfloor⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Set.Icc (-1 : ℝ) 1))).exists_forall_le'
      hf.continuousOn (fun x _ ↦
        det_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit_pos _
          (ae_ne_zero_uniformSineFeatureLimitPointCompactSection x))
  exact ⟨d, hd, fun x ↦ hfloor x (Set.mem_univ x)⟩

/-- The point-chart reference determinant floor persists uniformly along every
cofinal width and rank schedule. -/
theorem exists_pos_eventually_uniform_pointTripleKernelFiveTestMatrix_det_lower_of_cofinal
    (width rank : ℕ → ℕ) (hwidth : Tendsto width atTop atTop)
    (hrank : Tendsto rank atTop atTop) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop,
      ∀ x : Set.Icc (-1 : ℝ) 1,
        d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
          (width k) (rank k) (uniformSineFeatureLimitPointCompactSection x)).det := by
  obtain ⟨D, hD, hlimit⟩ :=
    exists_pos_uniform_pointTripleKernelFiveTestMatrixLimit_det_lower
  have hmargin :=
    eventually_forall_unitSection_generalTripleKernelFiveTestMatrix_det_lower_of_cofinal
      width rank hwidth hrank hD
  refine ⟨D / 2, half_pos hD, ?_⟩
  filter_upwards [hmargin] with k hk
  intro x
  exact hk (uniformSineFeatureLimitPointCompactSection x)
    (norm_uniformSineFeatureLimitPointCompactSection_le_one x) (hlimit x)

/-- The limiting point-chart reference covariance has a uniform positive
eigenvalue floor in all five trigonometric test directions. -/
theorem exists_pos_uniform_pointTripleKernelFiveTestMatrixLimit_eigenvalue_lower :
    ∃ gamma : ℝ, 0 < gamma ∧
      ∀ x : Set.Icc (-1 : ℝ) 1, ∀ i : Fin 5,
        gamma ≤ (posDef_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
          (uniformSineFeatureLimitPointCompactSection x)
          (ae_ne_zero_uniformSineFeatureLimitPointCompactSection x)).isHermitian.eigenvalues i := by
  obtain ⟨d, hd, hdet⟩ :=
    exists_pos_uniform_pointTripleKernelFiveTestMatrixLimit_det_lower
  refine ⟨d / 5 ^ 4, div_pos hd (by norm_num), ?_⟩
  intro x i
  let v := uniformSineFeatureLimitPointCompactSection x
  let G := diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v
  have hv : ‖v‖ ≤ 1 := norm_uniformSineFeatureLimitPointCompactSection_le_one x
  have hdet' : d ≤ G.det := by
    dsimp only [G, v]
    exact hdet x
  have htrace : G.trace ≤ 5 := by
    rw [Matrix.trace]
    calc
      ∑ j : Fin 5, G j j ≤ ∑ _j : Fin 5, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by
          have hentry : |G j j| ≤ 1 / 2 := by
            dsimp only [G, v]
            rw [← diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_eq_limit]
            exact abs_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_le_half
              _ hv j j
          exact (le_abs_self _).trans (hentry.trans (by norm_num))
      _ = 5 := by norm_num
  have hG : G.PosSemidef :=
    (posDef_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v
      (ae_ne_zero_uniformSineFeatureLimitPointCompactSection x)).posSemidef
  have heig := Matrix.eigenvalue_lower_fin_five_of_posSemidef_det_lower_trace_upper
    G hG hdet' htrace (by norm_num) i
  simpa only [G, v] using heig

/-- The limiting reference covariance has one uniform five-direction margin
over the entire compactified chord chart, including its derivative-valued
diagonal.  This is a finite five-test reference margin; it is not yet the
operator margin for the random compressed-phase covariance. -/
theorem exists_pos_uniform_compactifiedTripleKernelFiveTestMatrixLimit_eigenvalue_lower :
    ∃ gamma : ℝ, 0 < gamma ∧
      ∀ xy : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1, ∀ i : Fin 5,
        gamma ≤ (posDef_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit
          (uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2)
          (ae_ne_zero_uniformSineFeatureLimitCompactifiedChordCompactSection
            xy.1.property xy.2.property)).isHermitian.eigenvalues i := by
  obtain ⟨d, hd, hdet⟩ :=
    exists_pos_uniform_compactifiedTripleKernelFiveTestMatrixLimit_det_lower
  refine ⟨d / 5 ^ 4, div_pos hd (by norm_num), ?_⟩
  intro xy i
  let v := uniformSineFeatureLimitCompactifiedChordCompactSection xy.1 xy.2
  let G := diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v
  have hv : ‖v‖ ≤ 1 :=
    norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one xy.1 xy.2
  have hdet' : d ≤ G.det := by
    dsimp only [G, v]
    exact hdet xy
  have htrace : G.trace ≤ 5 := by
    rw [Matrix.trace]
    calc
      ∑ j : Fin 5, G j j ≤ ∑ _j : Fin 5, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by
          have hentry : |G j j| ≤ 1 / 2 := by
            dsimp only [G, v]
            rw [← diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_eq_limit]
            exact abs_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixExpandedLimit_le_half
              _ hv j j
          exact (le_abs_self _).trans (hentry.trans (by norm_num))
      _ = 5 := by norm_num
  have hG : G.PosSemidef :=
    (posDef_diagonalGaussianChordReferenceTripleKernelFiveTestMatrixLimit v
      (ae_ne_zero_uniformSineFeatureLimitCompactifiedChordCompactSection
        xy.1.property xy.2.property)).posSemidef
  have heig := Matrix.eigenvalue_lower_fin_five_of_posSemidef_det_lower_trace_upper
    G hG hdet' htrace (by norm_num) i
  simpa only [G, v] using heig

#print axioms exists_pos_uniform_compactifiedTripleKernelFiveTestMatrixLimit_eigenvalue_lower

/-- The point-kernel good event controls the finite empirical sine-chord
profile uniformly on the source interval.  This is the exact deterministic
step converting three point-kernel errors into the squared chord-profile
error; it is one input to the manuscript's compressed-curve covariance
comparison, not itself a bound on the empirical sine/cosine covariance
operators. -/
theorem initializationUniformFixedBlockHiddenChordProfile_abs_sub_limit_le_of_pointKernelGood
    {n r N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (ω : InitializationCoordinate n r → ℝ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hgood : ω ∉ initializationPointKernelSquareUniformTailEvent n r N epsilon)
    (x y : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |initializationUniformFixedBlockHiddenChordProfile n r x y ω -
        (n : ℝ) * uniformSineChordSqMean x y| ≤
      4 * (n : ℝ) * (epsilon + 8 / (N : ℝ)) := by
  let fixed := fixedParametersOfUniformFixedBlock (r := r)
    (initializationUniformFixedBlock n r ω)
  let delta := epsilon + 8 / (N : ℝ)
  have hdelta : 0 ≤ delta := by
    dsimp [delta]
    positivity
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hkernel (a b : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1)
      (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
      |innerKernel fixed a b - (n : ℝ)⁻¹ - uniformSineFeatureInner a b| < delta := by
    by_contra hnot
    have hle : delta ≤
        |innerKernel fixed a b - (n : ℝ)⁻¹ - uniformSineFeatureInner a b| :=
      le_of_not_gt hnot
    exact hgood ⟨a, ha, b, hb, by simpa [delta] using hle⟩
  have hxx := hkernel x x hx hx
  have hyy := hkernel y y hy hy
  have hxy := hkernel x y hx hy
  have hdiag (a : ℝ) :
      innerKernel fixed a a - (n : ℝ)⁻¹ =
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          Real.sin (a * ω (.innerFrequency j) + ω (.innerPhase j)) ^ 2 := by
    rw [innerKernel_initialization_eq_pointKernel_average]
    simp only [initializationPointKernelSummand]
    field_simp [hnReal]
    calc
      1 + ∑ j : Fin n,
            Real.sin (ω (.innerFrequency j) * a + ω (.innerPhase j)) ^ 2 - 1 =
          ∑ j : Fin n,
            Real.sin (ω (.innerFrequency j) * a + ω (.innerPhase j)) ^ 2 := by ring
      _ = ∑ j : Fin n,
            Real.sin (a * ω (.innerFrequency j) + ω (.innerPhase j)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show ω (.innerFrequency j) * a + ω (.innerPhase j) =
            a * ω (.innerFrequency j) + ω (.innerPhase j) by ring]
  have hoff :
      innerKernel fixed x y - (n : ℝ)⁻¹ =
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          Real.sin (x * ω (.innerFrequency j) + ω (.innerPhase j)) *
            Real.sin (y * ω (.innerFrequency j) + ω (.innerPhase j)) := by
    rw [innerKernel_initialization_eq_pointKernel_average]
    simp only [initializationPointKernelSummand]
    field_simp [hnReal]
    calc
      1 + ∑ j : Fin n,
            Real.sin (ω (.innerFrequency j) * x + ω (.innerPhase j)) *
              Real.sin (ω (.innerFrequency j) * y + ω (.innerPhase j)) - 1 =
          ∑ j : Fin n,
            Real.sin (ω (.innerFrequency j) * x + ω (.innerPhase j)) *
              Real.sin (ω (.innerFrequency j) * y + ω (.innerPhase j)) := by ring
      _ = ∑ j : Fin n,
            Real.sin (x * ω (.innerFrequency j) + ω (.innerPhase j)) *
              Real.sin (y * ω (.innerFrequency j) + ω (.innerPhase j)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show ω (.innerFrequency j) * x + ω (.innerPhase j) =
              x * ω (.innerFrequency j) + ω (.innerPhase j) by ring,
            show ω (.innerFrequency j) * y + ω (.innerPhase j) =
              y * ω (.innerFrequency j) + ω (.innerPhase j) by ring]
  let sx : Fin n → ℝ := fun j ↦
    Real.sin (x * ω (.innerFrequency j) + ω (.innerPhase j))
  let sy : Fin n → ℝ := fun j ↦
    Real.sin (y * ω (.innerFrequency j) + ω (.innerPhase j))
  have hprofile :
      initializationUniformFixedBlockHiddenChordProfile n r x y ω =
        (n : ℝ) * ((innerKernel fixed x x - (n : ℝ)⁻¹) +
          (innerKernel fixed y y - (n : ℝ)⁻¹) -
            2 * (innerKernel fixed x y - (n : ℝ)⁻¹)) := by
    calc
      initializationUniformFixedBlockHiddenChordProfile n r x y ω =
          ∑ j : Fin n, (sx j - sy j) ^ 2 := by
          unfold initializationUniformFixedBlockHiddenChordProfile
            initializationUniformFixedBlockHiddenChordProfileSummand
          apply Finset.sum_congr rfl
          intro j _
          rw [show ω (.innerFrequency j) * x + ω (.innerPhase j) =
              x * ω (.innerFrequency j) + ω (.innerPhase j) by ring,
            show ω (.innerFrequency j) * y + ω (.innerPhase j) =
              y * ω (.innerFrequency j) + ω (.innerPhase j) by ring]
      _ = ∑ j : Fin n, (sx j ^ 2 + sy j ^ 2 - 2 * sx j * sy j) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = (∑ j : Fin n,
            sx j ^ 2) +
          (∑ j : Fin n,
            sy j ^ 2) -
          2 * (∑ j : Fin n,
            sx j * sy j) := by
          have hcross : (∑ j : Fin n, 2 * sx j * sy j) =
              2 * (∑ j : Fin n, sx j * sy j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hcross]
      _ = (n : ℝ) * ((innerKernel fixed x x - (n : ℝ)⁻¹) +
            (innerKernel fixed y y - (n : ℝ)⁻¹) -
              2 * (innerKernel fixed x y - (n : ℝ)⁻¹)) := by
          rw [hdiag x, hdiag y, hoff]
          simp only [sx, sy]
          field_simp [hnReal]
  have hpopulation :
      uniformSineChordSqMean x y =
        uniformSineFeatureInner x x + uniformSineFeatureInner y y -
          2 * uniformSineFeatureInner x y := by
    rw [uniformSineChordSqMean_eq_normSq_add_normSq_sub_two_inner,
      uniformSineFeatureInner_self, uniformSineFeatureInner_self]
  have hxx' : |innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x| < delta := hxx
  have hyy' : |innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y| < delta := hyy
  have hxy' : |innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y| < delta := hxy
  have hdecomp :
      initializationUniformFixedBlockHiddenChordProfile n r x y ω -
          (n : ℝ) * uniformSineChordSqMean x y =
        (n : ℝ) * ((innerKernel fixed x x - (n : ℝ)⁻¹ -
            uniformSineFeatureInner x x) +
          (innerKernel fixed y y - (n : ℝ)⁻¹ -
            uniformSineFeatureInner y y) -
          2 * (innerKernel fixed x y - (n : ℝ)⁻¹ -
            uniformSineFeatureInner x y)) := by
    rw [hprofile, hpopulation]
    ring
  rw [hdecomp, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  have hlast :
      |innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y -
          2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y)| ≤
        |innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y| +
          2 * |innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y| := by
    calc
      _ = |(innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y) +
          -(2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y))| := by
        congr 1
      _ ≤ |innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y| +
          |-(2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y))| :=
        abs_add_le _ _
      _ = _ := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum :
      |(innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x) +
          (innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y) -
          2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y)| ≤
        4 * delta := by
    calc
      _ ≤ |innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x| +
          |innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y| +
          2 * |innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y| := by
        calc
          _ = |(innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x) +
              ((innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y) -
                2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y))| := by
                congr 1
                ring
          _ ≤ |innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x| +
              |(innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y) -
                2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y)| :=
                abs_add_le _ _
          _ ≤ |innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x| +
                (|innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y| +
                  2 * |innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y|) :=
                by nlinarith [hlast]
          _ = _ := by ring
      _ ≤ delta + delta + 2 * delta := by
        gcongr
      _ = 4 * delta := by ring
  calc
    (n : ℝ) * |(innerKernel fixed x x - (n : ℝ)⁻¹ - uniformSineFeatureInner x x) +
        (innerKernel fixed y y - (n : ℝ)⁻¹ - uniformSineFeatureInner y y) -
        2 * (innerKernel fixed x y - (n : ℝ)⁻¹ - uniformSineFeatureInner x y)| ≤
        (n : ℝ) * (4 * delta) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)
    _ = 4 * (n : ℝ) * (epsilon + 8 / (N : ℝ)) := by dsimp only [delta]; ring

end

end MMNNTrain


/- Finite-fibre determinant margin and fifth-power small-ball substep. -/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- A positive adapted row-Gram determinant forces maximal row rank. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_rank_eq_five_of_det_pos
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (hdet : 0 < (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi).det) :
    (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
      (n := n) (r := r) (M := M) e v hv phi).rank = 5 := by
  have hgramRank :
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e v hv phi).rank = 5 := by
    simpa using Matrix.rank_of_det_ne_zero (ne_of_gt hdet)
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram,
    Matrix.rank_self_mul_transpose] at hgramRank
  exact hgramRank

/-- A positive adapted row-Gram determinant makes the exact adapted analysis
map onto its five-dimensional codomain. -/
theorem surjective_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_of_det_pos
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (hdet : 0 < (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi).det) :
    Function.Surjective
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv phi) := by
  let A : Matrix (Fin 5) (Fin n) ℝ :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
      (n := n) (r := r) (M := M) e v hv phi
  have hrank : A.rank = 5 := by
    simpa only [A] using
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_rank_eq_five_of_det_pos
        e v hv phi hdet
  have htop : LinearMap.range (Matrix.toLin' A) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.toLin'_apply', Module.finrank_fin_fun]
    exact hrank
  have hsurj : Function.Surjective (Matrix.toLin' A) := LinearMap.range_eq_top.mp htop
  intro y
  obtain ⟨x, hx⟩ := hsurj ((EuclideanSpace.equiv (Fin 5) ℝ) y)
  refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm x, ?_⟩
  change (EuclideanSpace.equiv (Fin 5) ℝ).symm ((Matrix.toLin' A) x) = y
  rw [hx, (EuclideanSpace.equiv (Fin 5) ℝ).symm_apply_apply]

/-- A positive adapted row-Gram determinant gives a positive fifth singular
value for the exact adapted residual-analysis map. -/
theorem
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_singularValue_four_pos_of_det_pos
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    (hdet : 0 < (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi).det) :
    0 < LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv phi) 4 := by
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range]
  rw [LinearMap.range_eq_top.mpr
    (surjective_frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_of_det_pos
      e v hv phi hdet), finrank_top, finrank_euclideanSpace_fin]
  norm_num

/-- On a compact environment set, a positive adapted determinant floor and
continuity of the scalar fifth singular value give one uniform margin. -/
theorem
    exists_pos_uniform_frozenHiddenTaylorConditionalCosineKernelAdaptedMargin_of_isCompact
    {n r M : ℕ} (K : Set (NonAmplitudeEnvironment n r))
    (hK : IsCompact K) (hKne : K.Nonempty)
    (v : ℝ → ℝ) (hv : Continuous v)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure)
    {delta : ℝ} (hdelta : 0 < delta)
    (hcontinuous : ContinuousOn (fun e ↦ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e v hv phi) 4) K)
    (hdet : ∀ e ∈ K, delta ≤
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e v hv phi).det) :
    ∃ sigma > 0, ∀ e ∈ K,
      sigma ≤ LinearMap.singularValues
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
          (n := n) (r := r) (M := M) e v hv phi) 4 := by
  apply exists_pos_uniform_fifth_singularValue_lower_bound_of_isCompact
    K hK hKne
    (fun e ↦ frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
      (n := n) (r := r) (M := M) e v hv phi) hcontinuous
  intro e he
  exact frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_singularValue_four_pos_of_det_pos
    e v hv phi (hdelta.trans_le (hdet e he))

/-- A positive adapted trigonometric row-Gram determinant specializes the
reference-cosine fifth-power small ball on one frozen fibre.  The returned
`sigma` is a genuine positive fifth-singular-value margin for the exact map. -/
theorem
    exists_measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_kernelAdapted_det_pos
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    {u : ℝ} (hu : 0 ≤ u)
    (hdet : 0 < (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv trigonometricFiveTests).det) :
    ∃ sigma > 0,
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
        {xi |
          inner ℝ
            (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
              (frozenHiddenTaylorConditionalResidualSectionL2
                n r M e xi target v htarget hv))
            (frozenHiddenTaylorConditionalResidualSectionL2
              n r M e xi target v htarget hv) ≤ u ^ 2 / 3} ≤
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  let L : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
      (n := n) (r := r) (M := M) e v hv trigonometricFiveTests
  have hL : 0 < L.singularValues 4 := by
    simpa only [L] using
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_singularValue_four_pos_of_det_pos
        e v hv trigonometricFiveTests hdet
  let sigma : ℝ := L.singularValues 4 / 2
  have hsigma : 0 < sigma := div_pos hL (by norm_num)
  have hsigmaLower : sigma ≤ L.singularValues 4 := by
    dsimp only [sigma]
    linarith
  refine ⟨sigma, hsigma, ?_⟩
  apply measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_finiteTests
    hn e target v htarget hv
    (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
      (n := n) (r := r) (M := M) e
      (frozenHiddenTaylorConditionalCosineKernelAdaptedRowMatrix
        (n := n) (r := r) (M := M) e trigonometricFiveTests))
    (frozenHiddenTaylorConditionalCosineKernelAdaptedFiveTests_domination hn e)
    hu hsigma
  rw [← frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_eq_exact]
  exact hsigmaLower

#print axioms limitingKernelMultiplicationSandwich_point_range_not_finiteDimensional
#print axioms limitingKernelMultiplicationSandwich_compactifiedChord_range_not_finiteDimensional

end

end MMNNTrain
