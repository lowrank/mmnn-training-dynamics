import MMNNTrain.Paper.ExactKickUpperMoment
import MMNNTrain.Paper.ExactKickUpperEnvironmentConditional
import MMNNTrain.Paper.InitializedResidual
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationProjectedRowNetScheduledScaleBudget
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowEnergyChiSquareTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowFourthEnvironmentEvent
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSynthesisBounds
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank
import MMNNTrain.Model.Target.TargetPopulationBounds

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: Schedules the residual, projected-row covariance, and row-fourth events
required by the fixed-coordinate moment estimate.
Lean entry: `eventually_measureReal_exactKickUpperAmplitudeMomentGoodSampleEvent_compl_le`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Good environments for exact-kick coordinate moments

This module packages the already established initial-residual, projected-row
covariance, and outer-row fourth-moment events into the hypotheses consumed by
the fixed-environment exact-kick coordinate moment estimate.  In particular,
the residual envelope is the deterministic coefficient envelope
`1 + target.coefficientSum`; no moment or tail estimate is used to assert it.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

/-- A unit-population-norm target has coefficient envelope at least one.
This supplies the `R ≥ 2` radius premise when the exact-kick environment
uses the residual envelope `R = 1 + target.coefficientSum`. -/
theorem coefficientSum_ge_one_of_populationNormSq_eval_eq_one
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    1 ≤ target.coefficientSum := by
  have hcoeffSq : (1 : ℝ) ≤ target.coefficientSum ^ 2 := by
    rw [← htarget]
    simpa only [RealTrigPolynomial.coefficientSum] using
      target.populationNormSq_eval_le_coefficient_sum_sq
  have hcoeffNonneg : 0 ≤ target.coefficientSum := target.coefficientSum_nonneg
  nlinarith [sq_nonneg (target.coefficientSum - 1)]

/-- The paper initial-residual event supplies the pointwise residual envelope
needed by the exact-kick score tail.  The target part is the deterministic
trigonometric coefficient bound, and the random part is only the bounded
output bias from the event. -/
theorem initializationPaperInitialResidualGoodEvent_abs_initialResidualOffset_le_coefficientEnvelope
    {R D : ℝ} {n : ℕ}
    (sample : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)
    (hsample : sample ∈ initializationPaperInitialResidualGoodEvent R D n)
    (target : RealTrigPolynomial) (y : ℝ) :
    |initialResidualOffset
      (nonAmplitudeEnvironmentTuple n (logarithmicHiddenRank R n) sample)
      target.eval y| ≤ 1 + target.coefficientSum := by
  have hinitial : sample ∈ initializationPaperInitialResidualGoodEvent R D n := hsample
  have hnotBias : sample ∉ outputBiasAbsTailEvent
      n (logarithmicHiddenRank R n) 1 := by
    have hfirst : sample ∈
        (outputBiasAbsTailEvent n (logarithmicHiddenRank R n) 1)ᶜ := by
      simpa [initializationPaperInitialResidualGoodEvent] using hinitial.1
    exact hfirst
  have hbias : |(decodeInitialization sample).2.outputBias| ≤ 1 := by
    rw [decodeInitialization_outputBias]
    apply le_of_lt
    apply lt_of_not_ge
    intro hbad
    exact hnotBias hbad
  have htarget : |target.eval y| ≤ target.coefficientSum := by
    simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
      target.norm_eval_le_coefficient_sum y
  rw [initialResidualOffset,
    initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple]
  calc
    |(decodeInitialization sample).2.outputBias - target.eval y| ≤
        |(decodeInitialization sample).2.outputBias - 0| +
          |0 - target.eval y| := abs_sub_le _ _ _
    _ = |(decodeInitialization sample).2.outputBias| + |target.eval y| := by simp
    _ ≤ 1 + target.coefficientSum := add_le_add hbias htarget

/-- The scheduled exact-kick environment event: the initial residual event,
the calibrated finite-net covariance event at failure allocation `n^(-D)`,
and the concrete manuscript outer-row fourth-moment event. -/
def initializationExactKickUpperEnvironmentGoodEvent
    (R D : ℝ) (n : ℕ) : Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  let r := logarithmicHiddenRank R n
  initializationPaperInitialResidualGoodEvent R D n ∩
    (initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r
      (initializationOuterWeightProjectedEnergyNetThreshold n r ((n : ℝ) ^ (-D))))ᶜ ∩
    initializationOuterRowFourthConcreteGoodEvent n r

/-- Membership in the scheduled environment event yields exactly the fixed
environment hypotheses used by the coordinate moment theorem.  The residual
radius is calibrated explicitly as `1 + target.coefficientSum`. -/
theorem initializationExactKickUpperEnvironmentGoodEvent_bounds
    {R D : ℝ} {n : ℕ}
    (hr : 25 ≤ logarithmicHiddenRank R n)
    (hthreshold : initializationOuterWeightProjectedEnergyNetThreshold n
      (logarithmicHiddenRank R n) ((n : ℝ) ^ (-D)) ≤
        (n : ℝ) / (2 * (logarithmicHiddenRank R n : ℝ)))
    (sample : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)
    (hsample : sample ∈ initializationExactKickUpperEnvironmentGoodEvent R D n)
    (target : RealTrigPolynomial) :
    (0 < 1 + target.coefficientSum) ∧
    (∀ y, |initialResidualOffset
      (nonAmplitudeEnvironmentTuple n (logarithmicHiddenRank R n) sample)
      target.eval y| ≤ 1 + target.coefficientSum) ∧
    paperOuterRowCovarianceBound
      (fun k i ↦ initialOuterWeightFromEnvironment
        (nonAmplitudeEnvironmentTuple n (logarithmicHiddenRank R n) sample) k i) ∧
    exactKickOuterRowFourthBound
      (fun k i ↦ initialOuterWeightFromEnvironment
        (nonAmplitudeEnvironmentTuple n (logarithmicHiddenRank R n) sample) k i) := by
  let r := logarithmicHiddenRank R n
  have hparts :
      sample ∈ initializationPaperInitialResidualGoodEvent R D n ∧
      sample ∉ initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r
        (initializationOuterWeightProjectedEnergyNetThreshold n r ((n : ℝ) ^ (-D))) ∧
      sample ∈ initializationOuterRowFourthConcreteGoodEvent n r := by
    simpa [initializationExactKickUpperEnvironmentGoodEvent, r, and_assoc] using hsample
  have hresidual : ∀ y, |initialResidualOffset
      (nonAmplitudeEnvironmentTuple n r sample) target.eval y| ≤
        1 + target.coefficientSum := by
    intro y
    exact
      initializationPaperInitialResidualGoodEvent_abs_initialResidualOffset_le_coefficientEnvelope
        sample hparts.1 target y
  have hradius : 0 < 1 + target.coefficientSum := by
    linarith [target.coefficientSum_nonneg]
  have hcovRaw := paperOuterRowCovarianceBound_of_not_projectedEnergyFiniteNetBadEvent
    hr sample hthreshold hparts.2.1
  have hcov : paperOuterRowCovarianceBound
      (fun k i ↦ initialOuterWeightFromEnvironment
        (nonAmplitudeEnvironmentTuple n r sample) k i) := by
    simpa only [initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple,
      decodeInitialization_outerWeight] using hcovRaw
  have hfourthRaw := (initializationOuterRowFourthConcreteGoodEvent_bounds
    sample hparts.2.2).2
  have hfourth : exactKickOuterRowFourthBound
      (fun k i ↦ initialOuterWeightFromEnvironment
        (nonAmplitudeEnvironmentTuple n r sample) k i) := by
    intro u
    simpa only [exactKickOuterRowFourthBound,
      initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple,
      decodeInitialization_outerWeight] using hfourthRaw u
  exact ⟨hradius, hresidual, hcov, hfourth⟩

/-- A fixed target's coefficient-envelope radius is eventually absorbed by
the logarithmic hidden rank: the rank is at least 32, and the squared
residual radius is at most one quarter of the rank. -/
theorem eventually_initializationExactKickResidualRadius_rankCalibration
    {R : ℝ} (hR : 2 ≤ R) (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      32 ≤ logarithmicHiddenRank R n ∧
      (1 + target.coefficientSum) ^ 2 ≤
        (logarithmicHiddenRank R n : ℝ) / 4 := by
  have hRpos : 0 < R := by linarith
  have hrankNat := tendsto_logarithmicHiddenRank_atTop hRpos
  have hrankLargeNat : ∀ᶠ n : ℕ in atTop,
      32 ≤ logarithmicHiddenRank R n :=
    hrankNat.eventually (eventually_ge_atTop 32)
  have hrankReal : Tendsto
      (fun n : ℕ ↦ (logarithmicHiddenRank R n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hrankNat
  have hradiusLarge : ∀ᶠ n : ℕ in atTop,
      4 * (1 + target.coefficientSum) ^ 2 ≤
        (logarithmicHiddenRank R n : ℝ) :=
    hrankReal.eventually (eventually_ge_atTop
      (4 * (1 + target.coefficientSum) ^ 2))
  filter_upwards [hrankLargeNat, hradiusLarge] with n hrankLarge hradiusLarge
  refine ⟨hrankLarge, ?_⟩
  nlinarith

/-- The scheduled residual and rank inputs for the fixed-section exact-kick
moment theorem are available eventually on the existing good environment
event.  The remaining trace and Chernoff parameters stay as explicit inputs
of that moment theorem. -/
theorem eventually_initializationExactKickUpperEnvironmentGoodEvent_momentInputs
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (target : RealTrigPolynomial) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (0 < n) ∧
      (32 ≤ r) ∧
      (0 < r) ∧
      (0 < 1 + target.coefficientSum) ∧
      ((1 + target.coefficientSum) ^ 2 ≤ (r : ℝ) / 4) ∧
      (∀ sample, sample ∈ initializationExactKickUpperEnvironmentGoodEvent R D n →
        (∀ y, |initialResidualOffset
          (nonAmplitudeEnvironmentTuple n r sample) target.eval y| ≤
            1 + target.coefficientSum) ∧
        paperOuterRowCovarianceBound
          (fun k i ↦ initialOuterWeightFromEnvironment
            (nonAmplitudeEnvironmentTuple n r sample) k i) ∧
        exactKickOuterRowFourthBound
          (fun k i ↦ initialOuterWeightFromEnvironment
            (nonAmplitudeEnvironmentTuple n r sample) k i)) := by
  have hRpos : 0 < R := by linarith
  have hcalibration := eventually_initializationExactKickResidualRadius_rankCalibration
    hR target
  have hthreshold := eventually_projectedRowNet_threshold_le_half_div_power_failure
    R D hRpos hD
  filter_upwards [hcalibration, hthreshold, eventually_ge_atTop 1] with
    n hcalibration hthreshold hn
  let r := logarithmicHiddenRank R n
  have hrank : 25 ≤ r := by omega
  have hthreshold' : initializationOuterWeightProjectedEnergyNetThreshold n r
      ((n : ℝ) ^ (-D)) ≤ (n : ℝ) / (2 * (r : ℝ)) := by
    simpa only [r] using hthreshold
  have hnpos : 0 < n := by omega
  have hinputs (sample : InitializationCoordinate n r → ℝ)
      (hsample : sample ∈ initializationExactKickUpperEnvironmentGoodEvent R D n) :=
    initializationExactKickUpperEnvironmentGoodEvent_bounds
      (R := R) (D := D) (n := n) hrank hthreshold' sample hsample target
  have hradius : 0 < 1 + target.coefficientSum := by
    linarith [target.coefficientSum_nonneg]
  have hradiusSq : (1 + target.coefficientSum) ^ 2 ≤ (r : ℝ) / 4 := by
    simpa only [r] using hcalibration.2
  refine ⟨hnpos, hcalibration.1, by omega, hradius, hradiusSq, ?_⟩
  intro sample hsample
  have hbounds := hinputs sample hsample
  exact ⟨hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2⟩

/-- Along logarithmic rank, the joint exact-kick environment event has the
initial-residual inverse-log charge plus the covariance and row-fourth
inverse-width charges.  This is an event-probability adapter, not a claim that
the conditional coordinate moment estimate is already a chart-uniform upper
bound. -/
theorem eventually_measureReal_initializationExactKickUpperEnvironmentGoodEvent_compl_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationExactKickUpperEnvironmentGoodEvent R D n)ᶜ ≤
        100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ := by
  have hinitial := eventually_initializationPaperInitialResidualLemma (R := R) hD target htarget
  have hcov := eventually_paperOuterRowCovarianceNetEvent R D
    (by linarith) hD
  have hrows := eventually_outerRowFourthConcreteGoodEvent_failure_measureReal_le_inverseWidthPow
    R D hR (by linarith)
  filter_upwards [hinitial, hcov, hrows, eventually_ge_atTop 1] with
    n hinitial hcov hrows hn
  let r := logarithmicHiddenRank R n
  let residual := initializationPaperInitialResidualGoodEvent R D n
  let covarianceBad := initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r
    (initializationOuterWeightProjectedEnergyNetThreshold n r ((n : ℝ) ^ (-D)))
  let rowGood := initializationOuterRowFourthConcreteGoodEvent n r
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hinitialFail : μ.real residualᶜ ≤
      100 * (D + 20) * logarithmicTailTolerance n D := by
    simpa only [μ, residual, r] using hinitial.1
  have hcovFail : μ.real covarianceBad ≤ (n : ℝ) ^ (-D) := by
    simpa only [μ, covarianceBad, r] using hcov.2
  have hrowFail : μ.real rowGoodᶜ ≤ ((n : ℝ) ^ D)⁻¹ := by
    simpa only [μ, rowGood, r] using hrows
  have hpowerEq : (n : ℝ) ^ (-D) = ((n : ℝ) ^ D)⁻¹ := by
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.rpow_neg hnreal.le]
  have hcovFail' : μ.real covarianceBad ≤ ((n : ℝ) ^ D)⁻¹ := by
    rw [← hpowerEq]
    exact hcovFail
  let E := initializationExactKickUpperEnvironmentGoodEvent R D n
  have hsubset : Eᶜ ⊆ (residualᶜ ∪ covarianceBad) ∪ rowGoodᶜ := by
    intro z hz
    simp [E, initializationExactKickUpperEnvironmentGoodEvent,
      residual, covarianceBad, rowGood, r] at hz ⊢
    tauto
  calc
    μ.real Eᶜ ≤ μ.real ((residualᶜ ∪ covarianceBad) ∪ rowGoodᶜ) :=
      measureReal_mono hsubset
    _ ≤ μ.real (residualᶜ ∪ covarianceBad) + μ.real rowGoodᶜ :=
      measureReal_union_le _ _
    _ ≤ μ.real residualᶜ + μ.real covarianceBad + μ.real rowGoodᶜ := by
      exact add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ 100 * (D + 20) * logarithmicTailTolerance n D +
        ((n : ℝ) ^ D)⁻¹ + ((n : ℝ) ^ D)⁻¹ := by
      exact add_le_add (add_le_add hinitialFail hcovFail') hrowFail
    _ = 100 * (D + 20) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹ := by ring

/-- The exact-kick conditional-moment sample event has the scheduled failure
bound as well: its additional unit-frequency condition is almost sure.  The
projected-net threshold is the same calibrated inverse-power threshold used
by the environment schedule. -/
theorem eventually_measureReal_exactKickUpperAmplitudeMomentGoodSampleEvent_compl_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-D))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (exactKickUpperAmplitudeMomentGoodSampleEvent n r threshold)ᶜ ≤
        100 * (D + 20) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹ := by
  have hscheduled :=
    eventually_measureReal_initializationExactKickUpperEnvironmentGoodEvent_compl_le
      hR hD target htarget
  filter_upwards [hscheduled] with n hscheduled
  let r := logarithmicHiddenRank R n
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
    ((n : ℝ) ^ (-D))
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hEnvironment : μ.real (initializationExactKickUpperEnvironmentGoodEvent R D n)ᶜ ≤
      100 * (D + 20) * logarithmicTailTolerance n D + 2 * ((n : ℝ) ^ D)⁻¹ := by
    simpa only [μ, r] using hscheduled
  let E := initializationExactKickUpperEnvironmentGoodEvent R D n
  let F := allInnerFrequencyUnitEvent n r
  let G := exactKickUpperAmplitudeMomentGoodSampleEvent n r threshold
  have hgood : E ∩ F ⊆ G := by
    intro z hz
    rcases hz with ⟨hE, hF⟩
    have hparts : z ∈ initializationPaperInitialResidualGoodEvent R D n ∧
        z ∉ initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r threshold ∧
        z ∈ initializationOuterRowFourthConcreteGoodEvent n r := by
      simpa [E, initializationExactKickUpperEnvironmentGoodEvent, r, threshold,
        and_assoc] using hE
    have hcomponents :
        z ∈ (outputBiasAbsTailEvent n r 1)ᶜ ∩
          (initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r threshold)ᶜ ∩
          initializationOuterRowFourthConcreteGoodEvent n r ∩ F := by
      simp only [Set.mem_inter_iff]
      exact ⟨⟨⟨hparts.1.1, hparts.2.1⟩, hparts.2.2⟩, hF⟩
    simpa [G, F, exactKickUpperAmplitudeMomentGoodSampleEvent, and_assoc] using hcomponents
  have hfrequencyMeasure : μ (Fᶜ) = 0 := by
    have htuple : Measurable (nonAmplitudeEnvironmentTuple n r) := by
      unfold nonAmplitudeEnvironmentTuple
      exact measurable_pi_lambda _ fun j ↦
        measurable_pi_apply (j : InitializationCoordinate n r)
    have hpreimage : (nonAmplitudeEnvironmentTuple n r) ⁻¹'
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r = F := by
      ext z
      exact mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z
    rw [← hpreimage, ← Set.preimage_compl,
      ← Measure.map_apply htuple
        (measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r).compl]
    exact measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero n r
  have hfrequency : μ.real Fᶜ = 0 := by
    change (μ Fᶜ).toReal = 0
    rw [hfrequencyMeasure]
    rfl
  have hcompl : Gᶜ ⊆ Eᶜ ∪ Fᶜ := by
    intro z hz
    by_cases hE : z ∈ E
    · by_cases hF : z ∈ F
      · exact False.elim (hz (hgood ⟨hE, hF⟩))
      · exact Or.inr hF
    · exact Or.inl hE
  calc
    μ.real Gᶜ ≤ μ.real (Eᶜ ∪ Fᶜ) := measureReal_mono hcompl
    _ ≤ μ.real Eᶜ + μ.real Fᶜ := measureReal_union_le _ _
    _ = μ.real Eᶜ := by rw [hfrequency]; simp
    _ ≤ 100 * (D + 20) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹ := hEnvironment

end

end MMNNTrain
