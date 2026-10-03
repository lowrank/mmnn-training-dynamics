import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeL2Pair
import MMNNTrain.Model.Calculus.ResidualL2OutputDecomposition

/-!
The initial residual as an affine field of the physical output amplitudes in
the normalized source `L²` space.  This is the exact `d + X A` portion of the
source entry decomposition for the implemented trigonometric targets.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The amplitude-free output-bias/target component of the initial residual. -/
def initialResidualL2Offset {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : RealTrigPolynomial) : Lp ℝ 2 normalizedIntervalMeasure :=
  initialOutputBiasFromEnvironment e • RealTrigPolynomial.oneL2 - target.evalL2

/-- The initial residual field, affine in the physical output-amplitude
vector with the complementary environment fixed. -/
def initialResidualL2Field {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (a : Fin n → ℝ) (target : RealTrigPolynomial) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  initialResidualL2Offset e target + initialOutputAmplitudeL2LinearMap e a

/-- On an initialized sample, the environment-first affine field is exactly
the actual normalized `L²` residual. -/
theorem initialResidualL2Field_eq_residualL2_decodeInitialization
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) :
    initialResidualL2Field (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) target =
      residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval := by
  unfold initialResidualL2Field initialResidualL2Offset
  rw [initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple,
    initialOutputAmplitudeL2LinearMap_apply_nonAmplitudeEnvironmentTuple,
    residualL2_eq_outputBias_smul_oneL2_add_synthesis_sub_evalL2]
  abel

end

end MMNNTrain
