import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickResidualSplit
import MMNNTrain.Model.Initialization.Initialization
import MMNNTrain.Model.Calculus.ResidualL2OutputDecomposition

/-!
The exact first-kick residual decomposition in the normalized source `L²`
space.  This is the vector identity to which the manuscript's low-spectral
filter is applied; it contains no shell, covariance, or ridge estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The pointwise four-term output-block first-kick identity lifted exactly
to normalized `L²`.  The old amplitudes are evaluated on the updated hidden
features; the final two terms are the output-bias and output-amplitude
gradient corrections. -/
theorem residualL2_populationGradientStep_outputBlock_split_expanded
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (target : RealTrigPolynomial)
    (eta : ℝ) :
    residualL2 fixed
        (simultaneousStep parameters
          (populationGradient fixed parameters target.eval) eta)
        target.continuous_eval =
      ((parameters.outputBias • RealTrigPolynomial.oneL2 - target.evalL2) +
          outerFeatureSynthesis fixed
            (simultaneousStep parameters
              (populationGradient fixed parameters target.eval) eta)
            parameters.outputAmplitude) -
        (eta * ∫ y, residual fixed parameters target.eval y
          ∂normalizedIntervalMeasure) • RealTrigPolynomial.oneL2 -
        eta • outerFeatureSynthesis fixed
          (simultaneousStep parameters
            (populationGradient fixed parameters target.eval) eta)
          (fun k => ∫ y, residual fixed parameters target.eval y *
            outerFeature fixed parameters k y ∂normalizedIntervalMeasure) := by
  let updated := simultaneousStep parameters
    (populationGradient fixed parameters target.eval) eta
  let biasCorrection : ℝ := eta * ∫ y, residual fixed parameters target.eval y
    ∂normalizedIntervalMeasure
  let amplitudeCorrection : Fin n → ℝ := fun k => ∫ y,
    residual fixed parameters target.eval y * outerFeature fixed parameters k y
      ∂normalizedIntervalMeasure
  change residualL2 fixed updated target.continuous_eval =
    ((parameters.outputBias • RealTrigPolynomial.oneL2 - target.evalL2) +
        outerFeatureSynthesis fixed updated parameters.outputAmplitude -
      biasCorrection • RealTrigPolynomial.oneL2) -
      eta • outerFeatureSynthesis fixed updated amplitudeCorrection
  rw [Lp.ext_iff]
  filter_upwards [
    residualL2_coeFn_ae fixed updated target.continuous_eval,
    Lp.coeFn_sub
      ((parameters.outputBias • RealTrigPolynomial.oneL2 - target.evalL2) +
        outerFeatureSynthesis fixed updated parameters.outputAmplitude -
          biasCorrection • RealTrigPolynomial.oneL2)
      (eta • outerFeatureSynthesis fixed updated amplitudeCorrection),
    Lp.coeFn_sub
      ((parameters.outputBias • RealTrigPolynomial.oneL2 - target.evalL2) +
        outerFeatureSynthesis fixed updated parameters.outputAmplitude)
      (biasCorrection • RealTrigPolynomial.oneL2),
    Lp.coeFn_add
      (parameters.outputBias • RealTrigPolynomial.oneL2 - target.evalL2)
      (outerFeatureSynthesis fixed updated parameters.outputAmplitude),
    Lp.coeFn_sub (parameters.outputBias • RealTrigPolynomial.oneL2) target.evalL2,
    Lp.coeFn_smul parameters.outputBias RealTrigPolynomial.oneL2,
    RealTrigPolynomial.one_memLpTwo.coeFn_toLp,
    target.evalL2_coeFn_ae,
    outerFeatureSynthesis_coeFn_ae fixed updated parameters.outputAmplitude,
    Lp.coeFn_smul biasCorrection RealTrigPolynomial.oneL2,
    Lp.coeFn_smul eta (outerFeatureSynthesis fixed updated amplitudeCorrection),
    outerFeatureSynthesis_coeFn_ae fixed updated amplitudeCorrection] with
      x hres houter hcorrection hbase htargetpart hbias hone htarget hsynthesis
        hbiasCorrection hetaSynthesis hcorrectionSynthesis
  have hone' : (RealTrigPolynomial.oneL2 : ℝ → ℝ) x = 1 := by
    simpa only [RealTrigPolynomial.oneL2] using hone
  rw [hres, houter]
  simp only [Pi.sub_apply]
  rw [hcorrection]
  simp only [Pi.sub_apply]
  rw [hbase]
  simp only [Pi.add_apply]
  rw [htargetpart]
  simp only [Pi.sub_apply]
  rw [hbias]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hone']
  rw [htarget, hsynthesis, hbiasCorrection]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hone']
  rw [hetaSynthesis]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hcorrectionSynthesis]
  change residual fixed updated target.eval x = _
  rw [residual_populationGradientStep_outputBlock_split_expanded]
  simp only [biasCorrection, amplitudeCorrection]
  ring

/-- The literal residual after the first population-gradient simultaneous
update.  This belongs with the exact first-kick residual identity so both the
strict-source ledger and the rational-filter entry route can use it without a
dependency between those two packages. -/
noncomputable def initializationPostFirstKickOutputResidual
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  residualL2 (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      eta)
    target.continuous_eval

end

end MMNNTrain
