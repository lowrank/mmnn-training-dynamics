import MMNNTrain.Paper.ExactKickPointH10Moment
import MMNNTrain.Paper.ExactKickPointH10Measurability
import MMNNTrain.Paper.ExactKickUpperEnvironmentConditional
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeAmplitudeReconstruction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: Integrates fixed-environment derivative-coordinate moments over the unchanged
amplitude law and then over good environments.
Lean entry:
`lintegral_exactKickPointScoreIteratedDerivativeH10Coordinate_rpow_on_goodEnvironment_le`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Integrating the exact-kick `H^10` moment over good environments

The fixed-environment moment is integrated against the unchanged amplitude
law.  Independence then transports it to the joint initialization law, with
the non-amplitude good-environment event kept explicit.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The non-amplitude environment projection is measurable under the full
initialization coordinate law. -/
theorem measurable_initializationNonAmplitudeEnvironmentTuple (n r : ℕ) :
    Measurable (nonAmplitudeEnvironmentTuple n r) := by
  unfold nonAmplitudeEnvironmentTuple
  exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply _

/-- The output-amplitude projection is measurable under the full
initialization coordinate law. -/
theorem measurable_initializationOutputAmplitudeVector (n r : ℕ) :
    Measurable (initializationOutputAmplitudeVector n r) := by
  change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
    fun k ↦ z (.outputAmplitude k))
  exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _

/-- The moment environment's decoded fixed block agrees with the canonical
fixed block used by the point-score `H^10` chart. -/
theorem exactKickUpperEnvironmentFixedParameters_eq_h10Fixed
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    exactKickUpperEnvironmentFixedParameters e = exactKickH10FixedFromEnvironment e := by
  change (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1 =
    (decodeInitialization
      (nonAmplitudeEnvironmentAmplitudeLift n r e (fun _ ↦ 0))).1
  exact decodeInitialization_fixed_eq_nonAmplitudeEnvironmentLift e
    (nonAmplitudeEnvironmentAmplitudeLift n r e (fun _ ↦ 0))
    (nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentAmplitudeLift e (fun _ ↦ 0)).symm

/-- The fixed-environment `H^10` moment bound integrates over the amplitude
law on the good environment event.  This is the joint-law bridge needed
before applying the manuscript's uniform-in-chart Markov estimate. -/
theorem lintegral_exactKickPointScoreH10_formula_rpow_on_goodEnvironment_le
    {n r : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (hRscale : (1 + target.coefficientSum) ^ 2 ≤ (r : ℝ) / 4)
    {p : ℝ} (hp : 2 ≤ p) :
    let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
    let X := nonAmplitudeEnvironmentTuple n r
    let Y := initializationOutputAmplitudeVector n r
    let E := exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
    ∫⁻ z, (Set.indicator {z | X z ∈ E}
      (fun z ↦ ENNReal.ofReal
        (|exactKickPointScoreH10IntegratedEnergyFormula (X z) target.eval (Y z)| ^ p)) z) ∂μ ≤
      ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum)) ^ p * Real.Gamma p) *
        (μ.map X) E := by
  classical
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := initializationOutputAmplitudeVector n r
  let E := exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
  let μEnv : Measure (NonAmplitudeEnvironment n r) := μ.map X
  let μAmp : Measure (Fin n → ℝ) := μ.map Y
  let energy : NonAmplitudeEnvironment n r × (Fin n → ℝ) → ℝ :=
    fun ea ↦ exactKickPointScoreH10IntegratedEnergyFormula ea.1 target.eval ea.2
  let envEvent : Set (NonAmplitudeEnvironment n r × (Fin n → ℝ)) :=
    {ea | ea.1 ∈ E}
  let integrand : NonAmplitudeEnvironment n r × (Fin n → ℝ) → ℝ≥0∞ :=
    envEvent.indicator (fun ea ↦ ENNReal.ofReal (|energy ea| ^ p))
  have hX : Measurable X := by
    simpa only [X] using measurable_initializationNonAmplitudeEnvironmentTuple n r
  have hY : Measurable Y := by
    simpa only [Y] using measurable_initializationOutputAmplitudeVector n r
  have hPair : Measurable (fun z ↦ (X z, Y z)) := hX.prodMk hY
  have hE : MeasurableSet E := by
    exact measurableSet_exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
  have hEnergy : Measurable energy := by
    simpa only [energy] using
      measurable_exactKickPointScoreH10IntegratedEnergyFormula target.eval target.continuous_eval
  have hpNonneg : 0 ≤ p := by linarith
  have hpower : Continuous (fun x : ℝ ↦ |x| ^ p) :=
    (Real.continuous_rpow_const hpNonneg).comp continuous_abs
  have hEnergyPow : Measurable (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
      ENNReal.ofReal (|energy ea| ^ p)) :=
    ENNReal.measurable_ofReal.comp (hpower.measurable.comp hEnergy)
  have hEnvEvent : MeasurableSet envEvent :=
    hE.preimage measurable_fst
  have hIntegrand : Measurable integrand := hEnergyPow.indicator hEnvEvent
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hEnvprob : IsProbabilityMeasure μEnv :=
    Measure.isProbabilityMeasure_map hX.aemeasurable
  have hAmpprob : IsProbabilityMeasure μAmp :=
    Measure.isProbabilityMeasure_map hY.aemeasurable
  have hPairLaw : μ.map (fun z ↦ (X z, Y z)) = μEnv.prod μAmp := by
    dsimp [μEnv, μAmp]
    exact (initialization_outputAmplitudeVector_indepFun_nonAmplitudeEnvironmentTuple n r).symm
      |>.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hFiber (e : NonAmplitudeEnvironment n r) (he : e ∈ E) :
      ∫⁻ a, ENNReal.ofReal (|energy (e, a)| ^ p) ∂μAmp ≤
        ENNReal.ofReal
          (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum)) ^ p *
            Real.Gamma p) := by
    have hbounds := exactKickUpperAmplitudeMomentGoodEnvironment_bounds
      hr threshold hthreshold e he target htarget
    have hfrequency : ∀ j,
        |(exactKickH10FixedFromEnvironment e).innerFrequency j| ≤ 1 := by
      intro j
      have hf := hbounds.2.2.2.2 j
      rw [exactKickUpperEnvironmentFixedParameters_eq_h10Fixed e] at hf
      exact hf
    have henergyEq (a : Fin n → ℝ) :
        initialHiddenKickPointScoreH10RowEnergy e target.eval a
          (exactKickH10FixedFromEnvironment e) target.continuous_eval hn hfrequency =
          exactKickPointScoreH10IntegratedEnergyFormula e target.eval a :=
      initialHiddenKickPointScoreH10RowEnergy_eq_exactKickPointScoreH10IntegratedEnergyFormula
        e target.eval a target.continuous_eval hn hfrequency
    have hfiberMeas : Measurable (fun a : Fin n → ℝ ↦
        ENNReal.ofReal (|energy (e, a)| ^ p)) := by
      exact hEnergyPow.comp (measurable_const.prodMk measurable_id)
    have hmoment := lintegral_initialHiddenKickPointScoreH10RowEnergy_rpow_le
      hn (by omega) e target.eval (exactKickH10FixedFromEnvironment e)
      target.continuous_eval hfrequency hbounds.1 hbounds.2.1 hbounds.2.2.1
      hbounds.2.2.2.1
      hRscale hp
    calc
      ∫⁻ a, ENNReal.ofReal (|energy (e, a)| ^ p) ∂μAmp =
          ∫⁻ z, ENNReal.ofReal (|energy (e, Y z)| ^ p) ∂μ := by
        change ∫⁻ a, ENNReal.ofReal (|energy (e, a)| ^ p) ∂(μ.map Y) =
          ∫⁻ z, ENNReal.ofReal (|energy (e, Y z)| ^ p) ∂μ
        exact lintegral_map hfiberMeas hY
      _ = ∫⁻ z, ENNReal.ofReal
          (initialHiddenKickPointScoreH10RowEnergy e target.eval (Y z)
            (exactKickH10FixedFromEnvironment e) target.continuous_eval hn hfrequency ^ p)
            ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [] with z
        have hnonneg : 0 ≤ exactKickPointScoreH10IntegratedEnergyFormula e target.eval (Y z) :=
          Real.sqrt_nonneg _
        rw [show energy (e, Y z) =
            exactKickPointScoreH10IntegratedEnergyFormula e target.eval (Y z) by rfl,
          abs_of_nonneg hnonneg, ← henergyEq (Y z)]
      _ ≤ _ := hmoment
  have hFiberBound (e : NonAmplitudeEnvironment n r) :
      ∫⁻ a, integrand (e, a) ∂μAmp ≤
        if e ∈ E then ENNReal.ofReal
          (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum)) ^ p *
            Real.Gamma p) else 0 := by
    by_cases he : e ∈ E
    · simpa [integrand, envEvent, he] using hFiber e he
    · simp [integrand, envEvent, he]
  change ∫⁻ z, integrand (X z, Y z) ∂μ ≤
    ENNReal.ofReal
      (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum)) ^ p * Real.Gamma p) *
      μEnv E
  calc
    ∫⁻ z, integrand (X z, Y z) ∂μ =
        ∫⁻ ea, integrand ea ∂μ.map (fun z ↦ (X z, Y z)) :=
      (lintegral_map hIntegrand hPair).symm
    _ = ∫⁻ ea, integrand ea ∂μEnv.prod μAmp := by rw [hPairLaw]
    _ = ∫⁻ e, ∫⁻ a, integrand (e, a) ∂μAmp ∂μEnv :=
      lintegral_prod integrand hIntegrand.aemeasurable
    _ ≤ ∫⁻ e, (if e ∈ E then ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum)) ^ p *
          Real.Gamma p) else 0) ∂μEnv := lintegral_mono hFiberBound
    _ = ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum)) ^ p * Real.Gamma p) *
          μEnv E := by
      rw [show (fun e : NonAmplitudeEnvironment n r ↦
          if e ∈ E then ENNReal.ofReal
            (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum)) ^ p *
              Real.Gamma p) else 0) =
          E.indicator (fun _ ↦ ENNReal.ofReal
            (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum)) ^ p *
              Real.Gamma p) : NonAmplitudeEnvironment n r → ℝ≥0∞) by
        funext e
        by_cases he : e ∈ E <;> simp [he]]
      exact lintegral_indicator_const hE _

/-- For each hidden coordinate and every derivative start order, the
fixed-environment `H^10` moment retains the `r^(-1/2)` scale after
integration over the good environment event. -/
theorem lintegral_exactKickPointScoreIteratedDerivativeH10Coordinate_rpow_on_goodEnvironment_le
    {n r : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (hRscale : (1 + target.coefficientSum) ^ 2 ≤ (r : ℝ) / 4)
    (i : Fin r) (j : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
    let X := nonAmplitudeEnvironmentTuple n r
    let Y := initializationOutputAmplitudeVector n r
    let E := exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
    ∫⁻ z, (Set.indicator {z | X z ∈ E}
      (fun z ↦ ENNReal.ofReal
        (|exactKickPointScoreH10CoordinateIntegratedEnergyFormula
          (X z) target.eval (Y z) i j| ^ p)) z) ∂μ ≤
      ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
          Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) * (μ.map X) E := by
  classical
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := initializationOutputAmplitudeVector n r
  let E := exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
  let μEnv : Measure (NonAmplitudeEnvironment n r) := μ.map X
  let μAmp : Measure (Fin n → ℝ) := μ.map Y
  let energy : NonAmplitudeEnvironment n r × (Fin n → ℝ) → ℝ :=
    fun ea ↦ exactKickPointScoreH10CoordinateIntegratedEnergyFormula
      ea.1 target.eval ea.2 i j
  let envEvent : Set (NonAmplitudeEnvironment n r × (Fin n → ℝ)) :=
    {ea | ea.1 ∈ E}
  let integrand : NonAmplitudeEnvironment n r × (Fin n → ℝ) → ℝ≥0∞ :=
    envEvent.indicator (fun ea ↦ ENNReal.ofReal (|energy ea| ^ p))
  have hX : Measurable X := by
    simpa only [X] using measurable_initializationNonAmplitudeEnvironmentTuple n r
  have hY : Measurable Y := by
    simpa only [Y] using measurable_initializationOutputAmplitudeVector n r
  have hPair : Measurable (fun z ↦ (X z, Y z)) := hX.prodMk hY
  have hE : MeasurableSet E :=
    measurableSet_exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
  have hEnergy : Measurable energy := by
    simpa only [energy] using
      measurable_exactKickPointScoreH10CoordinateIntegratedEnergyFormula
        target.eval target.continuous_eval i j
  have hpNonneg : 0 ≤ p := by linarith
  have hpower : Continuous (fun x : ℝ ↦ |x| ^ p) :=
    (Real.continuous_rpow_const hpNonneg).comp continuous_abs
  have hEnergyPow : Measurable
      (fun ea : NonAmplitudeEnvironment n r × (Fin n → ℝ) ↦
        ENNReal.ofReal (|energy ea| ^ p)) :=
    ENNReal.measurable_ofReal.comp (hpower.measurable.comp hEnergy)
  have hEnvEvent : MeasurableSet envEvent :=
    hE.preimage measurable_fst
  have hIntegrand : Measurable integrand := hEnergyPow.indicator hEnvEvent
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hEnvprob : IsProbabilityMeasure μEnv :=
    Measure.isProbabilityMeasure_map hX.aemeasurable
  have hAmpprob : IsProbabilityMeasure μAmp :=
    Measure.isProbabilityMeasure_map hY.aemeasurable
  have hPairLaw : μ.map (fun z ↦ (X z, Y z)) = μEnv.prod μAmp := by
    dsimp [μEnv, μAmp]
    exact (initialization_outputAmplitudeVector_indepFun_nonAmplitudeEnvironmentTuple n r).symm
      |>.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hFiber (e : NonAmplitudeEnvironment n r) (he : e ∈ E) :
      ∫⁻ a, ENNReal.ofReal (|energy (e, a)| ^ p) ∂μAmp ≤
        ENNReal.ofReal
          (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
            Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) := by
    have hbounds := exactKickUpperAmplitudeMomentGoodEnvironment_bounds
      hr threshold hthreshold e he target htarget
    have hfrequency : ∀ k,
        |(exactKickH10FixedFromEnvironment e).innerFrequency k| ≤ 1 := by
      intro k
      have hf := hbounds.2.2.2.2 k
      rw [exactKickUpperEnvironmentFixedParameters_eq_h10Fixed e] at hf
      exact hf
    have henergyEq (a : Fin n → ℝ) :
        initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
          e target.eval a (exactKickH10FixedFromEnvironment e) i j
          target.continuous_eval hn hfrequency = energy (e, a) := by
      simpa only [energy] using
        initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm_eq_exactKickPointScoreH10CoordinateIntegratedEnergyFormula
          e target.eval a i j target.continuous_eval hn hfrequency
    have hfiberMeas : Measurable (fun a : Fin n → ℝ ↦
        ENNReal.ofReal (|energy (e, a)| ^ p)) := by
      exact hEnergyPow.comp (measurable_const.prodMk measurable_id)
    have hmoment := lintegral_initialHiddenKickPointScoreIteratedDerivativeH10Coordinate_rpow_le
      hn (by omega) e target.eval (exactKickH10FixedFromEnvironment e) i j
      target.continuous_eval hfrequency hbounds.1 hbounds.2.1 hbounds.2.2.1
      hbounds.2.2.2.1 hRscale hp
    calc
      ∫⁻ a, ENNReal.ofReal (|energy (e, a)| ^ p) ∂μAmp =
          ∫⁻ z, ENNReal.ofReal (|energy (e, Y z)| ^ p) ∂μ := by
        change ∫⁻ a, ENNReal.ofReal (|energy (e, a)| ^ p) ∂(μ.map Y) =
          ∫⁻ z, ENNReal.ofReal (|energy (e, Y z)| ^ p) ∂μ
        exact lintegral_map hfiberMeas hY
      _ = ∫⁻ z, ENNReal.ofReal
          (initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
            e target.eval (Y z) (exactKickH10FixedFromEnvironment e) i j
            target.continuous_eval hn hfrequency ^ p) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [] with z
        have hnonneg : 0 ≤
            initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
              e target.eval (Y z) (exactKickH10FixedFromEnvironment e) i j
              target.continuous_eval hn hfrequency := norm_nonneg _
        rw [show energy (e, Y z) =
              initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
                e target.eval (Y z) (exactKickH10FixedFromEnvironment e) i j
                target.continuous_eval hn hfrequency by
            exact (henergyEq (Y z)).symm,
          abs_of_nonneg hnonneg]
      _ ≤ _ := by
        simpa [initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm] using
          hmoment
  have hFiberBound (e : NonAmplitudeEnvironment n r) :
      ∫⁻ a, integrand (e, a) ∂μAmp ≤
        if e ∈ E then ENNReal.ofReal
          (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
            Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) else 0 := by
    by_cases he : e ∈ E
    · simpa [integrand, envEvent, he] using hFiber e he
    · simp [integrand, envEvent, he]
  change ∫⁻ z, integrand (X z, Y z) ∂μ ≤
    ENNReal.ofReal
      (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
        Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) * μEnv E
  calc
    ∫⁻ z, integrand (X z, Y z) ∂μ =
        ∫⁻ ea, integrand ea ∂μ.map (fun z ↦ (X z, Y z)) :=
      (lintegral_map hIntegrand hPair).symm
    _ = ∫⁻ ea, integrand ea ∂μEnv.prod μAmp := by rw [hPairLaw]
    _ = ∫⁻ e, ∫⁻ a, integrand (e, a) ∂μAmp ∂μEnv :=
      lintegral_prod integrand hIntegrand.aemeasurable
    _ ≤ ∫⁻ e, (if e ∈ E then ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
          Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) else 0) ∂μEnv :=
      lintegral_mono hFiberBound
    _ = ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
          Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) * μEnv E := by
      rw [show (fun e : NonAmplitudeEnvironment n r ↦
          if e ∈ E then ENNReal.ofReal
            (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
              Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) else 0) =
          E.indicator (fun _ ↦ ENNReal.ofReal
            (6 * p * (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
              Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) :
            NonAmplitudeEnvironment n r → ℝ≥0∞) by
        funext e
        by_cases he : e ∈ E <;> simp [he]]
      exact lintegral_indicator_const hE _

end

end MMNNTrain
