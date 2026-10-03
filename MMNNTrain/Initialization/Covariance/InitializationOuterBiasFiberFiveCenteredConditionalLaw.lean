import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveCenteredMeasurability
import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberParametricConditionalLaw

/-!
The explicit outer-bias-fiber conditional law of one centered five-mode Gram
entry.  This is a conditional-kernel statement only: it does not assert an
unconditional concentration bound or a population spectral margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The product-phase conditional kernel of one centered width-rescaled
five-mode Gram entry over the complete outer-bias fiber. -/
def initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel
    (n r : ℕ) (i j : Fin 5) :
    Kernel ((Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) ℝ :=
  initializationOuterBiasFiberParametricConditionalKernel n r
    (fun p ↦ sourceTrigonometricFiveNormalizedRowCenteredDeviation p.1 p.2 i j)

/-- Evaluating the centered five-mode conditional kernel fixes the non-bias
environment and pushes forward the exact product phase law. -/
theorem initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel_apply
    (n r : ℕ) (i j : Fin 5)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel n r i j e =
      (outerBiasFiberPhaseMeasure n).map
        (fun b ↦ sourceTrigonometricFiveNormalizedRowCenteredDeviation e b i j) := by
  unfold initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel
  simpa only [outerBiasFiberPhaseMeasure] using
    initializationOuterBiasFiberParametricConditionalKernel_apply n r
      (fun p ↦ sourceTrigonometricFiveNormalizedRowCenteredDeviation p.1 p.2 i j)
      (measurable_uncurry_sourceTrigonometricFiveNormalizedRowCenteredDeviation i j) e

/-- The actual initialized centered five-mode Gram entry has the explicit
product-phase conditional law over its complete non-bias environment. -/
theorem initialization_sourceTrigonometricFiveNormalizedRowCenteredDeviation_hasCondDistrib
    (n r : ℕ) (i j : Fin 5) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        sourceTrigonometricFiveNormalizedRowCenteredDeviation
          (outerBiasVectorEnvironmentTuple n r z)
          (initializationOuterBiasVector n r z) i j)
      (outerBiasVectorEnvironmentTuple n r)
      (initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel n r i j)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  unfold initializationOuterBiasFiberFiveCenteredDeviationConditionalKernel
  exact initialization_outerBiasFiberParametric_hasCondDistrib n r
    (fun p ↦ sourceTrigonometricFiveNormalizedRowCenteredDeviation p.1 p.2 i j)
    (measurable_uncurry_sourceTrigonometricFiveNormalizedRowCenteredDeviation i j)

end

end MMNNTrain
