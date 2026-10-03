import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenExtension
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowHiddenCoordinateConditionalTail

namespace MMNNTrain

open MeasureTheory

noncomputable section

def outerWeightRowComplexHiddenCoordinateCoefficient
    (n r : ℕ) (k : Fin n) (ζ : ℂ) :
    ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℂ :=
  fun e i => (outerWeightRowEnvironmentHiddenBias k i e : ℂ) +
    ∑ j, (outerWeightRowEnvironmentHiddenWeight k i j e : ℂ) *
      Complex.sin ((outerWeightRowEnvironmentInnerFrequency (r := r) k j e : ℂ) * ζ +
        (outerWeightRowEnvironmentInnerPhase (r := r) k j e : ℂ))

theorem measurable_outerWeightRowComplexHiddenCoordinateCoefficient
    (n r : ℕ) (k : Fin n) (ζ : ℂ) :
    Measurable (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ) := by
  apply measurable_pi_lambda _
  intro i
  unfold outerWeightRowComplexHiddenCoordinateCoefficient
  have hbias : Measurable (outerWeightRowEnvironmentHiddenBias k i) := by
    unfold outerWeightRowEnvironmentHiddenBias
    exact measurable_pi_apply _
  apply (Complex.measurable_ofReal.comp hbias).add
  apply Finset.measurable_sum
  intro j _
  have hweight : Measurable (outerWeightRowEnvironmentHiddenWeight k i j) := by
    unfold outerWeightRowEnvironmentHiddenWeight
    exact measurable_pi_apply _
  have hfrequency : Measurable
      (outerWeightRowEnvironmentInnerFrequency (r := r) k j) := by
    unfold outerWeightRowEnvironmentInnerFrequency
    exact measurable_pi_apply _
  have hphase : Measurable
      (outerWeightRowEnvironmentInnerPhase (r := r) k j) := by
    unfold outerWeightRowEnvironmentInnerPhase
    exact measurable_pi_apply _
  exact (Complex.measurable_ofReal.comp hweight).mul
    (Complex.measurable_sin.comp
      ((Complex.measurable_ofReal.comp hfrequency).mul measurable_const |>.add
        (Complex.measurable_ofReal.comp hphase)))

theorem outerWeightRowComplexHiddenCoordinateCoefficient_apply_environment
    (n r : ℕ) (k : Fin n) (ζ : ℂ)
    (z : InitializationCoordinate n r → ℝ) :
    outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ
      (outerWeightRowEnvironmentTuple n r k z) =
        fun i => complexHiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i ζ := by
  rfl

end

end MMNNTrain
