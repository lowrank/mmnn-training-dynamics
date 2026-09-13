import MMNNTrain.InitializedRun
import MMNNTrain.MainTheorem

/-!
The certificate-to-first-hitting theorem specialized to the actual finite
product initialization and the recursively defined MMNN population-gradient
experiment.  This is the final exact wiring layer: the remaining certificate
fields are precisely the manuscript's quantitative shell, operator, and
stopped-trajectory estimates, not hidden assumptions about another model.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The post-entry population-loss trace of the exact run at one
initialization sample. -/
def initializedMMNNPostEntryLoss {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ) : ℕ → ℝ :=
  (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryLossTrace

/-- The matching squared gradient norm at post-entry times. -/
def initializedMMNNPostEntryGradientSq {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ) : ℕ → ℝ :=
  fun t => trainableNormSq
    ((initializedPopulationGradientRun target etaKick etaInfinity z).parameterGradient
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t))

/-- The exact first-hitting certificate with its outcome space and loss trace
fixed to the manuscript's actual randomized MMNN experiment. -/
abbrev InitializedMMNNFirstHittingCertificate {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity hessianBound nmu ε : ℝ) :=
  ExactFirstHittingCertificate
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
    (initializedMMNNPostEntryLoss target etaKick etaInfinity)
    (initializedMMNNPostEntryGradientSq target etaKick etaInfinity)
    ε etaKick etaInfinity hessianBound nmu

/-- Once the explicit on-good trajectory conditions and good-event
probability are established for the initialized MMNN run, the source's
explicit first-hitting conclusion follows for that exact experiment. -/
theorem highProbability_initializedMMNN_paperFirstHitting {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity hessianBound nmu ε : ℝ)
    (certificate : InitializedMMNNFirstHittingCertificate target etaKick etaInfinity
      hessianBound nmu ε) :
    1 - certificate.failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (paperFirstHittingEvent certificate) :=
  highProbability_paperFirstHitting certificate

/-- The same specialization gives the fixed logarithmic horizon conclusion
once the scalar ledger constructs its explicit uniform-horizon certificate. -/
theorem highProbability_initializedMMNN_boundedFirstHitting {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity hessianBound nmu ε : ℝ)
    (certificate : UniformHorizonCertificate
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
      (initializedMMNNPostEntryLoss target etaKick etaInfinity)
      (initializedMMNNPostEntryGradientSq target etaKick etaInfinity)
      ε etaKick etaInfinity hessianBound nmu) :
    1 - certificate.exact.failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (boundedFirstHittingEvent certificate) :=
  highProbability_boundedFirstHitting certificate

end

end MMNNTrain
