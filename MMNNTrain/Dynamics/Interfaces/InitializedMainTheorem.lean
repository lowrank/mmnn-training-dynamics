import MMNNTrain.Model.Network.InitializedRun
import MMNNTrain.Dynamics.Interfaces.MainTheorem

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

/-- The fixed-horizon version of the exact initialized-run certificate. -/
abbrev InitializedMMNNUniformHorizonCertificate {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity hessianBound nmu ε : ℝ) :=
  UniformHorizonCertificate
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
    (initializedMMNNPostEntryLoss target etaKick etaInfinity)
    (initializedMMNNPostEntryGradientSq target etaKick etaInfinity)
    ε etaKick etaInfinity hessianBound nmu

/-- Build the exact initialized-run certificate directly from the good event
and the trajectory closure which the analytic part of the argument must
establish.  This is only a wiring lemma: all probability and dynamical input
remains displayed among its hypotheses. -/
def initializedMMNNFirstHittingCertificate_of_good {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity hessianBound nmu ε : ℝ)
    (good : Set (InitializationCoordinate n r → ℝ)) (failure : ENNReal)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) good)
    (hε : 0 < ε) (hη : 0 < etaInfinity) (hnmu : 0 < nmu)
    (htrajectory : ∀ z ∈ good,
      ScheduledTrajectoryConditions
        (initializedMMNNPostEntryLoss target etaKick etaInfinity z)
        (initializedMMNNPostEntryGradientSq target etaKick etaInfinity z)
        etaKick etaInfinity hessianBound nmu) :
    InitializedMMNNFirstHittingCertificate (n := n) (r := r) target etaKick etaInfinity
      hessianBound nmu ε :=
  { good := good
    failure := failure
    good_probability := hgood
    epsilon_pos := hε
    etaInfinity_pos := hη
    nmu_pos := hnmu
    on_good := htrajectory }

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

/-- The paper's explicit first-hitting probability conclusion for the actual
initialized run, stated directly from a proposed initialization good event.
No initialization, covariance, or stopped-trajectory estimate is supplied by
this theorem; those are exactly `hgood` and `htrajectory`. -/
theorem highProbability_initializedMMNN_paperFirstHitting_of_good {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity hessianBound nmu ε : ℝ)
    (good : Set (InitializationCoordinate n r → ℝ)) (failure : ENNReal)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) good)
    (hε : 0 < ε) (hη : 0 < etaInfinity) (hnmu : 0 < nmu)
    (htrajectory : ∀ z ∈ good,
      ScheduledTrajectoryConditions
        (initializedMMNNPostEntryLoss target etaKick etaInfinity z)
        (initializedMMNNPostEntryGradientSq target etaKick etaInfinity z)
        etaKick etaInfinity hessianBound nmu) :
    1 - failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        {z | HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) ε
          (paperHorizon
            (initializedMMNNPostEntryLoss target etaKick etaInfinity z 0) ε
            (etaInfinity * nmu / 2))} := by
  simpa only [initializedMMNNFirstHittingCertificate_of_good, paperFirstHittingEvent] using
    highProbability_initializedMMNN_paperFirstHitting target etaKick etaInfinity
      hessianBound nmu ε
      (initializedMMNNFirstHittingCertificate_of_good target etaKick etaInfinity
        hessianBound nmu ε good failure hgood hε hη hnmu htrajectory)

/-- Build the fixed-horizon certificate for the actual initialized run from
the same good event, plus the scalar horizon comparison needed for every
sample on that event.  It introduces no quantitative estimate. -/
def initializedMMNNUniformHorizonCertificate_of_good {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity hessianBound nmu ε : ℝ)
    (good : Set (InitializationCoordinate n r → ℝ)) (failure : ENNReal)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) good)
    (hε : 0 < ε) (hη : 0 < etaInfinity) (hnmu : 0 < nmu)
    (htrajectory : ∀ z ∈ good,
      ScheduledTrajectoryConditions
        (initializedMMNNPostEntryLoss target etaKick etaInfinity z)
        (initializedMMNNPostEntryGradientSq target etaKick etaInfinity z)
        etaKick etaInfinity hessianBound nmu)
    (horizon : ℕ)
    (hhorizon : ∀ z ∈ good,
      paperHorizon (initializedMMNNPostEntryLoss target etaKick etaInfinity z 0) ε
        (etaInfinity * nmu / 2) ≤ horizon) :
    InitializedMMNNUniformHorizonCertificate (n := n) (r := r) target etaKick
      etaInfinity hessianBound nmu ε :=
  { exact := initializedMMNNFirstHittingCertificate_of_good target etaKick etaInfinity
      hessianBound nmu ε good failure hgood hε hη hnmu htrajectory
    horizon := horizon
    horizon_bound := hhorizon }

/-- The same specialization gives the fixed logarithmic horizon conclusion
once the scalar ledger constructs its explicit uniform-horizon certificate. -/
theorem highProbability_initializedMMNN_boundedFirstHitting {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity hessianBound nmu ε : ℝ)
    (certificate : InitializedMMNNUniformHorizonCertificate target etaKick etaInfinity
      hessianBound nmu ε) :
    1 - certificate.exact.failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (boundedFirstHittingEvent certificate) :=
  highProbability_boundedFirstHitting certificate

/-- The fixed-horizon first-hitting probability conclusion for the actual
initialized run, directly from a proposed good event and an explicit
per-sample paper-horizon upper bound. -/
theorem highProbability_initializedMMNN_boundedFirstHitting_of_good {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity hessianBound nmu ε : ℝ)
    (good : Set (InitializationCoordinate n r → ℝ)) (failure : ENNReal)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) good)
    (hε : 0 < ε) (hη : 0 < etaInfinity) (hnmu : 0 < nmu)
    (htrajectory : ∀ z ∈ good,
      ScheduledTrajectoryConditions
        (initializedMMNNPostEntryLoss target etaKick etaInfinity z)
        (initializedMMNNPostEntryGradientSq target etaKick etaInfinity z)
        etaKick etaInfinity hessianBound nmu)
    (horizon : ℕ)
    (hhorizon : ∀ z ∈ good,
      paperHorizon (initializedMMNNPostEntryLoss target etaKick etaInfinity z 0) ε
        (etaInfinity * nmu / 2) ≤ horizon) :
    1 - failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        {z | HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) ε
          horizon} := by
  simpa only [initializedMMNNUniformHorizonCertificate_of_good,
    initializedMMNNFirstHittingCertificate_of_good, boundedFirstHittingEvent] using
    highProbability_initializedMMNN_boundedFirstHitting target etaKick etaInfinity
      hessianBound nmu ε
      (initializedMMNNUniformHorizonCertificate_of_good target etaKick etaInfinity
        hessianBound nmu ε good failure hgood hε hη hnmu htrajectory horizon hhorizon)

end

end MMNNTrain
