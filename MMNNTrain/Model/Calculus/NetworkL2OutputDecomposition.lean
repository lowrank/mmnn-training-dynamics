import MMNNTrain.Model.Calculus.NetworkTargetL2Split
import MMNNTrain.Model.Operators.OuterFeatureSynthesis
import MMNNTrain.Model.Target.TargetL2Subspace

/-!
The exact finite output-field decomposition of the MMNN network in the
normalized source `L²` space.  This is only the pointwise architecture lifted
through the concrete representatives; it contains no covariance or estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The network's normalized `L²` representative is its output bias times
the constant function plus its finite outer-feature expansion. -/
theorem networkL2_eq_outputBias_smul_oneL2_add_sum {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    networkL2 fixed parameters =
      parameters.outputBias • RealTrigPolynomial.oneL2 +
        ∑ k, parameters.outputAmplitude k • outerFeatureL2 fixed parameters k := by
  change networkL2 fixed parameters =
    parameters.outputBias • RealTrigPolynomial.oneL2 +
      outerFeatureSynthesis fixed parameters parameters.outputAmplitude
  rw [Lp.ext_iff]
  filter_upwards [networkL2_coeFn_ae fixed parameters,
    Lp.coeFn_add (parameters.outputBias • RealTrigPolynomial.oneL2)
      (outerFeatureSynthesis fixed parameters parameters.outputAmplitude),
    Lp.coeFn_smul parameters.outputBias RealTrigPolynomial.oneL2,
    RealTrigPolynomial.one_memLpTwo.coeFn_toLp,
    outerFeatureSynthesis_coeFn_ae fixed parameters parameters.outputAmplitude] with
    x hnetwork hadd hbias hone hsynthesis
  rw [hnetwork, hadd, Pi.add_apply, hbias, Pi.smul_apply]
  change network fixed parameters x = parameters.outputBias *
    ((RealTrigPolynomial.one_memLpTwo.toLp (fun _ : ℝ => (1 : ℝ)) :
      Lp ℝ 2 normalizedIntervalMeasure) : ℝ → ℝ) x +
    (outerFeatureSynthesis fixed parameters parameters.outputAmplitude : ℝ → ℝ) x
  rw [hone, hsynthesis]
  simp only [network]
  ring

end

end MMNNTrain
