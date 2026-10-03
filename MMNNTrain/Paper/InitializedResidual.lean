import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputConditionalTail
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationPhysicalAmplitudeEnergyShell
import MMNNTrain.Initialization.ProbabilityBounds.InitializationOutputBlockGoodEvent
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2Field
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceStandardization
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRankTailRate
import MMNNTrain.Initialization.SourceOutput.InitializationSourceHilbertJointMeasurability

/-!
## Mathematical correspondence

Role: Paper-lemma owner.
Mathematical content: One scheduled event bounds the initial output bias, amplitude norm, and
initial source residual with the stated logarithmic failure rate.
Lean entry: `eventually_initializationPaperInitialResidualLemma`.
Manuscript references (secondary): `lem: initial residual`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Lemma `lem: initial residual`

This is the paper proof's event: the output bias is bounded, the physical
amplitude has bounded energy, and the frozen-environment Gaussian source
output has its dimension-free conditional tail.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

private theorem measurable_uncurry_paperSourceOutputNorm {n r : ℕ} :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialAmplitudeOutputL2Norm ex.1 ex.2) := by
  have heq :
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialAmplitudeOutputL2Norm ex.1 ex.2) =
        fun ex ↦ ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
          ex.1 ex.2‖ := by
    funext ex
    exact sourceInitialAmplitudeOutputL2Norm_eq ex.1 ex.2
  rw [heq]
  let P : InitialAmplitudeL2HilbertField r →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    PiLp.proj 2 (fun _ : Option (Fin r) ↦ Lp ℝ 2 normalizedIntervalMeasure) none
  exact ((P.continuous.measurable).comp
    measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap).norm

/-- The initialization event used in the conditional proof of TeX
`lem: initial residual`. -/
def initializationPaperInitialResidualGoodEvent
    (R D : ℝ) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  let r := logarithmicHiddenRank R n
  let threshold := 2 * (D + 2) * Real.log (Real.log (n : ℝ))
  (outputBiasAbsTailEvent n r 1)ᶜ ∩
    ({z | Real.sqrt threshold ≤ sourceInitialAmplitudeOutputL2Norm
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)}ᶜ ∩
      initializationStandardizedOutputAmplitudeEnergyShellEvent n r 1)

/-- The paper-facing initial-residual event is measurable. -/
theorem measurableSet_initializationPaperInitialResidualGoodEvent
    (R D : ℝ) (n : ℕ) :
    MeasurableSet (initializationPaperInitialResidualGoodEvent R D n) := by
  let r := logarithmicHiddenRank R n
  let threshold := 2 * (D + 2) * Real.log (Real.log (n : ℝ))
  have hbias : MeasurableSet (outputBiasAbsTailEvent n r 1) :=
    measurableSet_outputBiasAbsTailEvent n r 1
  have henv : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hamp : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp
        hphysical)
  have hsource := measurable_uncurry_paperSourceOutputNorm.comp (henv.prodMk hamp)
  have hsourceSet : MeasurableSet {z | Real.sqrt threshold ≤ sourceInitialAmplitudeOutputL2Norm
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)} :=
    measurableSet_Ici.preimage hsource
  have hampShell : MeasurableSet
      (initializationStandardizedOutputAmplitudeEnergyShellEvent n r 1) := by
    change MeasurableSet
      ((fun z : InitializationCoordinate n r → ℝ ↦
        ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖) ⁻¹'
          Set.Iic (Real.sqrt (n : ℝ) * (1 : ℝ)))
    simpa only [mul_one] using measurableSet_Iic.preimage hamp.norm
  simpa [initializationPaperInitialResidualGoodEvent, r, threshold] using
    hbias.compl.inter (hsourceSet.compl.inter hampShell)

/-- TeX `lem: initial residual`: with inverse-logarithmic failure, the
initialized bias and amplitude are bounded and the initial residual is
`O_D(sqrt(log log n))`. The source-output tail is conditioned on the frozen
environment, as in the paper proof. -/
theorem eventually_initializationPaperInitialResidualLemma
    {R D : ℝ} (hD : 0 < D)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      let E := initializationPaperInitialResidualGoodEvent R D n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real Eᶜ ≤
          100 * (D + 20) * δ ∧
      ∀ sample, sample ∈ E →
        |(decodeInitialization sample).2.outputBias| ≤ 1 ∧
        ‖(WithLp.toLp 2 (initializationOutputAmplitudeVector n r sample) :
          EuclideanSpace ℝ (Fin n))‖ ≤ 2 ∧
        ‖residualL2 (decodeInitialization sample).1 (decodeInitialization sample).2
          target.continuous_eval‖ ≤
            100 * (D + 20) * Real.sqrt (Real.log (Real.log (n : ℝ))) := by
  have hsourceRate := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (Real.exp (1 / 3 : ℝ)) (D + 1) (by positivity)
  have htol := eventually_const_mul_logarithmicTailTolerance_succ_lt
    1 D (by norm_num)
  have hbiasRate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    2 (3 / 2) D 0 (by norm_num) (by norm_num) hD.le
  have hampRate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    1 (1 / 4) D 0 (by norm_num) (by norm_num) hD.le
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hsourceRate, htol, hbiasRate, hampRate,
    hloglog.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2]
      with n hsourceRate htol hbiasRate hampRate hq hn
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let q := Real.log (Real.log (n : ℝ))
  let threshold := 2 * (D + 2) * q
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := initializationPaperInitialResidualGoodEvent R D n
  let biasBad := outputBiasAbsTailEvent n r 1
  let sourceBad := {z | Real.sqrt threshold ≤ sourceInitialAmplitudeOutputL2Norm
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)}
  let amplitudeShell := initializationStandardizedOutputAmplitudeEnergyShellEvent n r 1
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact logarithmicTailTolerance_pos (by omega) D
  have hthreshold : 0 ≤ threshold := by dsimp only [threshold]; positivity
  have hpow : Real.exp (-(D + 2) * q) = logarithmicTailTolerance n (D + 2) := by
    calc
      Real.exp (-(D + 2) * Real.log (Real.log (n : ℝ))) =
          Real.exp (Real.log (Real.log (n : ℝ)) * (-(D + 2))) := by congr 1; ring
      _ = (Real.log (n : ℝ)) ^ (-(D + 2)) :=
        (Real.rpow_def_of_pos hlogn (-(D + 2))).symm
      _ = logarithmicTailTolerance n (D + 2) := rfl
  have hsourceTailRate : Real.exp (-(threshold / 2) + 1 / 3) < δ := by
    dsimp only [threshold, δ]
    rw [show -(2 * (D + 2) * q / 2) + 1 / 3 =
      1 / 3 + (-(D + 2) * q) by ring, Real.exp_add, hpow]
    have hsourceRate' : Real.exp (1 / 3 : ℝ) *
        logarithmicTailTolerance n (D + 2) < logarithmicTailTolerance n (D + 1) := by
      simpa only [show D + 1 + 1 = D + 2 by ring] using hsourceRate
    exact lt_trans hsourceRate' (by simpa only [one_mul] using htol)
  have hsourceMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialAmplitudeOutputL2Norm ex.1 ex.2) :=
    measurable_uncurry_paperSourceOutputNorm
  have hsourceTail : μ.real sourceBad ≤ Real.exp (-(threshold / 2) + 1 / 3) := by
    simpa only [μ, sourceBad] using
      measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_exp
        n r (by omega) hsourceMeasurable hthreshold
  have hbiasExp :
      -(1 : ℝ) ^ 2 / (2 * (trainableVariance n : ℝ)) = -(3 / 2 : ℝ) * (n : ℝ) := by
    rw [trainableVariance_coe]
    field_simp [hnreal.ne']
  have hbiasRate' : 2 * Real.exp (-(3 / 2 : ℝ) * (n : ℝ)) < δ := by
    simpa only [δ, pow_zero, one_mul] using hbiasRate
  have hbiasTail : μ.real biasBad ≤ δ := by
    calc
      μ.real biasBad ≤ 2 * Real.exp
          (-(1 : ℝ) ^ 2 / (2 * (trainableVariance n : ℝ))) :=
        initialization_outputBias_absTail_measure_le n r (by norm_num)
      _ = 2 * Real.exp (-(3 / 2 : ℝ) * (n : ℝ)) := by rw [hbiasExp]
      _ ≤ δ := hbiasRate'.le
  have hampRate' : Real.exp (-(n : ℝ) / 4) < δ := by
    have hexp : -(1 / 4 : ℝ) * (n : ℝ) = -(n : ℝ) / 4 := by ring
    simpa only [δ, pow_zero, one_mul, hexp] using hampRate
  have hampTail : μ.real amplitudeShellᶜ ≤ δ := by
    calc
      μ.real amplitudeShellᶜ ≤ Real.exp (-(n : ℝ) / 4) :=
        initialization_standardizedOutputAmplitudeEnergyShell_one_compl_measureReal_le_exp_neg_width_div_four
          n r (by omega)
      _ ≤ δ := hampRate'.le
  have hcompl : Eᶜ = biasBad ∪ (sourceBad ∪ amplitudeShellᶜ) := by
    ext sample
    simp only [E, initializationPaperInitialResidualGoodEvent, biasBad, sourceBad,
      amplitudeShell, r, q, threshold, Set.mem_compl_iff, Set.mem_inter_iff,
      Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hprob : μ.real Eᶜ ≤ 3 * δ := by
    rw [hcompl]
    calc
      μ.real (biasBad ∪ (sourceBad ∪ amplitudeShellᶜ)) ≤
          μ.real biasBad + μ.real (sourceBad ∪ amplitudeShellᶜ) := measureReal_union_le _ _
      _ ≤ μ.real biasBad + (μ.real sourceBad + μ.real amplitudeShellᶜ) :=
        add_le_add le_rfl (measureReal_union_le _ _)
      _ ≤ δ + (δ + δ) := add_le_add hbiasTail (add_le_add
        (hsourceTail.trans hsourceTailRate.le) hampTail)
      _ = 3 * δ := by ring
  have hprob' : μ.real Eᶜ ≤ 100 * (D + 20) * δ := by
    have hC : 3 ≤ 100 * (D + 20) := by nlinarith [hD]
    exact hprob.trans (mul_le_mul_of_nonneg_right hC hδ.le)
  have htargetSq : ‖target.evalL2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, target.evalL2_inner_self_eq_populationNormSq]
    exact htarget
  have htargetNorm : ‖target.evalL2‖ = 1 := by
    nlinarith [norm_nonneg target.evalL2]
  have hrootq : 1 ≤ Real.sqrt q := by
    have hsqrt := Real.sqrt_le_sqrt hq
    simpa only [Real.sqrt_one] using hsqrt
  have hcoeff : Real.sqrt (2 * (D + 2)) ≤ D + 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [hD]
  have hCcap : D + 4 ≤ 100 * (D + 20) := by nlinarith [hD]
  have hcap : 2 + Real.sqrt threshold ≤
      100 * (D + 20) * Real.sqrt q := by
    dsimp only [threshold]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (D + 2))]
    calc
      2 + Real.sqrt (2 * (D + 2)) * Real.sqrt q ≤ (D + 4) * Real.sqrt q := by
        calc
          2 + Real.sqrt (2 * (D + 2)) * Real.sqrt q ≤
              2 + (D + 2) * Real.sqrt q :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg q))
          _ ≤ (D + 4) * Real.sqrt q := by nlinarith [hrootq]
      _ ≤ 100 * (D + 20) * Real.sqrt q :=
        mul_le_mul_of_nonneg_right hCcap (Real.sqrt_nonneg q)
  refine ⟨?_, ?_⟩
  · simpa only [μ, E, r, δ, logarithmicTailTolerance] using hprob'
  · intro sample hsample
    have hparts : sample ∉ biasBad ∧ sample ∉ sourceBad ∧ sample ∈ amplitudeShell := by
      simpa [E, initializationPaperInitialResidualGoodEvent, biasBad, sourceBad,
        amplitudeShell, r, q, threshold] using hsample
    have hbiasAbs : |(decodeInitialization sample).2.outputBias| ≤ 1 := by
      rw [decodeInitialization_outputBias]
      apply le_of_lt
      apply lt_of_not_ge
      intro hbad
      exact hparts.1 hbad
    have hsourceNorm :
        ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r sample)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r sample)‖ ≤
          Real.sqrt threshold := by
      have hnot : ¬ Real.sqrt threshold ≤ sourceInitialAmplitudeOutputL2Norm
          (nonAmplitudeEnvironmentTuple n r sample)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r sample) := by
        intro h
        exact hparts.2.1 h
      have h := le_of_lt (lt_of_not_ge hnot)
      simpa only [sourceInitialAmplitudeOutputL2Norm_eq] using h
    have henergy := initializationOutputAmplitude_energy_le_of_standardizedEnergyShell
      (n := n) (r := r) (by omega) (by norm_num : 0 ≤ (1 : ℝ)) sample hparts.2.2
    let A := (WithLp.toLp 2 (initializationOutputAmplitudeVector n r sample) :
      EuclideanSpace ℝ (Fin n))
    have hnormSq : ‖A‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [A, one_pow] using henergy
    have hnorm : ‖A‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))).mp
      simpa only [one_pow] using hnormSq
    have hoffset :
        ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r sample) target‖ ≤ 2 := by
      rw [initialResidualL2Offset]
      calc
        ‖initialOutputBiasFromEnvironment (nonAmplitudeEnvironmentTuple n r sample) •
            RealTrigPolynomial.oneL2 - target.evalL2‖ ≤
            ‖initialOutputBiasFromEnvironment (nonAmplitudeEnvironmentTuple n r sample) •
              RealTrigPolynomial.oneL2‖ + ‖target.evalL2‖ := norm_sub_le _ _
        _ = |(decodeInitialization sample).2.outputBias| * ‖RealTrigPolynomial.oneL2‖ +
            ‖target.evalL2‖ := by
          rw [initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple, norm_smul,
            Real.norm_eq_abs]
        _ ≤ 1 * 1 + 1 := by
          rw [htargetNorm]
          exact add_le_add
            (mul_le_mul hbiasAbs RealTrigPolynomial.norm_oneL2_le_one
              (norm_nonneg _) (by norm_num)) le_rfl
        _ = 2 := by norm_num
    have hsourceRepresentation :
        initialResidualL2Field (nonAmplitudeEnvironmentTuple n r sample)
            (initializationOutputAmplitudeVector n r sample) target =
          initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r sample) target +
            sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r sample)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r sample) := by
      unfold initialResidualL2Field
      rw [← sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_initialized_apply
        (by omega) sample]
    have hresidualBound :
        ‖residualL2 (decodeInitialization sample).1 (decodeInitialization sample).2
          target.continuous_eval‖ ≤ 2 + Real.sqrt threshold := by
      rw [← initialResidualL2Field_eq_residualL2_decodeInitialization sample target,
        hsourceRepresentation]
      calc
        _ ≤ ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r sample) target‖ +
            ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r sample)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r sample)‖ :=
          norm_add_le _ _
        _ ≤ 2 + Real.sqrt threshold := add_le_add hoffset hsourceNorm
    have hresidualBound' :
        ‖residualL2 (decodeInitialization sample).1 (decodeInitialization sample).2
          target.continuous_eval‖ ≤
            100 * (D + 20) * Real.sqrt q := hresidualBound.trans hcap
    simpa only [A, q, δ, logarithmicTailTolerance] using
      And.intro hbiasAbs (And.intro (le_trans hnorm (by norm_num)) hresidualBound')

#print axioms measurableSet_initializationPaperInitialResidualGoodEvent
#print axioms eventually_initializationPaperInitialResidualLemma

end

end MMNNTrain
