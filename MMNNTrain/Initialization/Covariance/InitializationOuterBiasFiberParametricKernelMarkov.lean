import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberParametricConditionalLaw

/-!
Markov-kernel structure for the explicit outer-bias fiber conditional law.
The product phase fiber is a probability kernel, and measurably mapping it
preserves that property.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A measurable outer-bias fiber functional has a Markov conditional kernel. -/
theorem initializationOuterBiasFiberParametricConditionalKernel_isMarkovKernel
    (n r : ℕ) {Y : Type*} [MeasurableSpace Y]
    (f : ((Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ) → Y)
    (hf : Measurable f) :
    IsMarkovKernel (initializationOuterBiasFiberParametricConditionalKernel n r f) := by
  let _ : IsProbabilityMeasure fullPeriodUniformMeasure :=
    IsProbabilityMeasure.mk fullPeriodUniformMeasure_univ
  unfold initializationOuterBiasFiberParametricConditionalKernel
  exact Kernel.IsMarkovKernel.map _ hf

end

end MMNNTrain
