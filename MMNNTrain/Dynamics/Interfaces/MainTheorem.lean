import MMNNTrain.Dynamics.StoppedPath.Trajectory
import Mathlib.MeasureTheory.Measure.Basic

/-!
The certificate-to-conclusion bridge for the finite-width first-hitting
theorem (`thm: main`) in `MMNN_GD.tex`.

This is intentionally a theorem about an explicit good event.  The later
MMNN modules must construct this certificate from the exact first update,
the entry estimates, and the uniform stopped-ball estimates.  No analytic
claim is hidden in an axiom here.
-/

namespace MMNNTrain

open MeasureTheory Set

/-- Data that the model-specific analytic part of the paper must provide.

`loss ω t` is the loss at manuscript iterate `t + 1`; `rate` is intended to
be `etaInfinity * n * mu / 2`.  The final field is the scalar horizon check
which, in the manuscript, follows from the selected logarithmic exponents.
-/
structure FirstHittingCertificate
    {Ω : Type*} [MeasurableSpace Ω]
    (probability : Measure Ω) (loss : Ω → ℕ → ℝ) (ε : ℝ) (N : ℕ) where
  good : Set Ω
  failure : ENNReal
  good_probability : 1 - failure ≤ probability good
  rate : ℝ
  on_good : ∀ ω ∈ good, OneStepDescent (loss ω) rate
  terminal_bound : ∀ ω ∈ good,
    Real.exp (-rate * (N : ℝ)) * loss ω 0 ≤ ε

/-- The event asserted by the first-hitting conclusion. -/
def firstHittingEvent
    {Ω : Type*} [MeasurableSpace Ω]
    {probability : Measure Ω} {loss : Ω → ℕ → ℝ} {ε : ℝ} {N : ℕ}
    (_certificate : FirstHittingCertificate probability loss ε N) : Set Ω :=
  {ω | HitsBy (loss ω) ε N}

/-- The high-probability first-hitting conclusion follows solely from the
good-event certificate.  This is the formal target to which the concrete
MMNN probability estimates will eventually be connected. -/
theorem highProbability_firstHitting
    {Ω : Type*} [MeasurableSpace Ω]
    {probability : Measure Ω} {loss : Ω → ℕ → ℝ} {ε : ℝ} {N : ℕ}
    (certificate : FirstHittingCertificate probability loss ε N) :
    1 - certificate.failure ≤ probability (firstHittingEvent certificate) := by
  calc
    1 - certificate.failure ≤ probability certificate.good :=
      certificate.good_probability
    _ ≤ probability (firstHittingEvent certificate) := by
      apply measure_mono
      intro ω hω
      exact hitsBy_of_exponential_terminal_bound
        (certificate.on_good ω hω) (certificate.terminal_bound ω hω)

/-- The good event also supplies a genuine least hitting index, not only the
bounded existential conclusion used by the headline theorem. -/
theorem goodEvent_has_firstHit
    {Ω : Type*} [MeasurableSpace Ω]
    {probability : Measure Ω} {loss : Ω → ℕ → ℝ} {ε : ℝ} {N : ℕ}
    (certificate : FirstHittingCertificate probability loss ε N)
    {ω : Ω} (hω : ω ∈ certificate.good) :
    ∃ t ≤ N, IsFirstHit (loss ω) ε t := by
  apply exists_firstHitBy
  exact hitsBy_of_exponential_terminal_bound
    (certificate.on_good ω hω) (certificate.terminal_bound ω hω)

/-- The version of the certificate whose horizon is exactly the logarithmic
quantity in `eq: main explicit horizon`.  Unlike
`FirstHittingCertificate`, it does not assume a terminal estimate: Lean
derives that estimate from `paperHorizon_terminal_bound`. -/
structure ExactFirstHittingCertificate
    {Ω : Type*} [MeasurableSpace Ω]
    (probability : Measure Ω) (loss gradientSq : Ω → ℕ → ℝ) (ε : ℝ)
    (etaKick etaInfinity hessianBound nmu : ℝ) where
  good : Set Ω
  failure : ENNReal
  good_probability : 1 - failure ≤ probability good
  epsilon_pos : 0 < ε
  etaInfinity_pos : 0 < etaInfinity
  nmu_pos : 0 < nmu
  on_good : ∀ ω ∈ good,
    ScheduledTrajectoryConditions (loss ω) (gradientSq ω)
      etaKick etaInfinity hessianBound nmu

/-- The event with the outcome-dependent explicit horizon from the source
theorem.  The time here is post-entry, so source iterate `m` is `t + 1`. -/
def paperFirstHittingEvent
    {Ω : Type*} [MeasurableSpace Ω]
    {probability : Measure Ω} {loss gradientSq : Ω → ℕ → ℝ} {ε : ℝ}
    {etaKick etaInfinity hessianBound nmu : ℝ}
    (_certificate : ExactFirstHittingCertificate probability loss gradientSq ε
      etaKick etaInfinity hessianBound nmu) : Set Ω :=
  {ω | HitsBy (loss ω) ε
    (paperHorizon (loss ω 0) ε (etaInfinity * nmu / 2))}

/-- The exact `eq: main explicit horizon` conclusion, derived from a good
event containing the trajectory PL/smoothness closure.  If the entry loss
already meets the target, the time-zero post-entry iterate is selected. -/
theorem highProbability_paperFirstHitting
    {Ω : Type*} [MeasurableSpace Ω]
    {probability : Measure Ω} {loss gradientSq : Ω → ℕ → ℝ} {ε : ℝ}
    {etaKick etaInfinity hessianBound nmu : ℝ}
    (certificate : ExactFirstHittingCertificate probability loss gradientSq ε
      etaKick etaInfinity hessianBound nmu) :
    1 - certificate.failure ≤ probability (paperFirstHittingEvent certificate) := by
  calc
    1 - certificate.failure ≤ probability certificate.good :=
      certificate.good_probability
    _ ≤ probability (paperFirstHittingEvent certificate) := by
      apply measure_mono
      intro ω hω
      by_cases hentry : loss ω 0 ≤ ε
      · exact ⟨0, Nat.zero_le _, hentry⟩
      · exact (certificate.on_good ω hω).captureBy_paperHorizon
          certificate.epsilon_pos (lt_of_not_ge hentry)
          certificate.nmu_pos

/-- Add the deterministic power-of-log horizon from the final scalar ledger
to obtain the headline bounded-iteration conclusion. -/
structure UniformHorizonCertificate
    {Ω : Type*} [MeasurableSpace Ω]
    (probability : Measure Ω) (loss gradientSq : Ω → ℕ → ℝ) (ε : ℝ)
    (etaKick etaInfinity hessianBound nmu : ℝ) where
  exact : ExactFirstHittingCertificate probability loss gradientSq ε
    etaKick etaInfinity hessianBound nmu
  horizon : ℕ
  horizon_bound : ∀ ω ∈ exact.good,
    paperHorizon (loss ω 0) ε (etaInfinity * nmu / 2) ≤ horizon

/-- The fixed-horizon event corresponding to
`eq: main hitting conclusion`. -/
def boundedFirstHittingEvent
    {Ω : Type*} [MeasurableSpace Ω]
    {probability : Measure Ω} {loss gradientSq : Ω → ℕ → ℝ} {ε : ℝ}
    {etaKick etaInfinity hessianBound nmu : ℝ}
    (certificate : UniformHorizonCertificate probability loss gradientSq ε
      etaKick etaInfinity hessianBound nmu) : Set Ω :=
  {ω | HitsBy (loss ω) ε certificate.horizon}

/-- The manuscript's bounded-iteration conclusion follows once the final
scalar ledger supplies a uniform upper bound on the explicit horizon. -/
theorem highProbability_boundedFirstHitting
    {Ω : Type*} [MeasurableSpace Ω]
    {probability : Measure Ω} {loss gradientSq : Ω → ℕ → ℝ} {ε : ℝ}
    {etaKick etaInfinity hessianBound nmu : ℝ}
    (certificate : UniformHorizonCertificate probability loss gradientSq ε
      etaKick etaInfinity hessianBound nmu) :
    1 - certificate.exact.failure ≤
      probability (boundedFirstHittingEvent certificate) := by
  calc
    1 - certificate.exact.failure ≤ probability certificate.exact.good :=
      certificate.exact.good_probability
    _ ≤ probability (boundedFirstHittingEvent certificate) := by
      apply measure_mono
      intro ω hω
      by_cases hentry : loss ω 0 ≤ ε
      · exact ⟨0, Nat.zero_le _, hentry⟩
      · obtain ⟨t, ht, hloss⟩ :=
          (certificate.exact.on_good ω hω).captureBy_paperHorizon
            certificate.exact.epsilon_pos (lt_of_not_ge hentry)
            certificate.exact.nmu_pos
        exact ⟨t, ht.trans (certificate.horizon_bound ω hω), hloss⟩

end MMNNTrain
