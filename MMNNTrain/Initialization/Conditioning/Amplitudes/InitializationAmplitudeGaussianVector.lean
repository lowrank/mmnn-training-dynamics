import MMNNTrain.Model.Initialization.InitializationIndependence
import MMNNTrain.Model.Initialization.InitializationMarginals
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
The initialized output-amplitude block as one finite Gaussian vector.  This is
the exact product-law entry point for a later deterministic projector split;
no projector or conditional claim is made here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The initialized output-amplitude block, viewed as a finite coordinate
vector on the initialization sample space. -/
def initializationOutputAmplitudeVector (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) : Fin n → ℝ :=
  fun k => z (.outputAmplitude k)

/-- The output-amplitude coordinates are jointly independent under the
initialization product law. -/
theorem initialization_outputAmplitude_iIndepFun (n r : ℕ) :
    iIndepFun (fun k z => initializationOutputAmplitudeVector n r z k)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  apply (initialization_iIndepFun n r).precomp
  intro i j hij
  injection hij

/-- Exact centered isotropic product law of the initialized output-amplitude
vector. -/
theorem initialization_outputAmplitudeVector_hasLaw_pi (n r : ℕ) :
    HasLaw (initializationOutputAmplitudeVector n r)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (trainableVariance n))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_outputAmplitude_iIndepFun n r).hasLaw_pi
    (fun k => initialization_outputAmplitude_hasLaw n r k)

/-- The initialized output-amplitude vector is jointly Gaussian. -/
theorem initialization_outputAmplitudeVector_hasGaussianLaw (n r : ℕ) :
    HasGaussianLaw (initializationOutputAmplitudeVector n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_outputAmplitude_iIndepFun n r).hasGaussianLaw
    (fun k => (initialization_outputAmplitude_hasLaw n r k).hasGaussianLaw)

end

end MMNNTrain
