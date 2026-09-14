import MMNNTrain.InitializedStoppedRegionCertificate
import MMNNTrain.StoppedCandidateRegion

/-!
The initialized first-hitting certificate whose descent field is supplied by a
complete candidate-segment Taylor inequality rather than by a prepackaged
half-descent assumption.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The actual length of the `t`-th post-entry update in one initialized
population-gradient run. -/
noncomputable def initializedMMNNPostEntryStepDistance {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (z : InitializationCoordinate n r → ℝ) (t : ℕ) : ℝ :=
  trainableEuclideanDistance
    ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
    ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory (t + 1))

/-- The literal candidate segment of the `t`-th initialized post-entry
population-gradient update. -/
noncomputable def initializedMMNNPostEntryCandidateSegment {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity : ℝ)
    (z : InitializationCoordinate n r → ℝ) (t : ℕ) (s : ℝ) : TrainableParameters n r :=
  (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryCandidateSegment t s

/-- The entry alternative, candidate-step margin, complete-segment Taylor
bound, and local PL bound imply capture for one initialized sample. -/
theorem initializedMMNNPostEntry_captureBy_paperHorizon_of_localCandidateTaylor_and_entry
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon H : ℝ)
    (z : InitializationCoordinate n r → ℝ) (energy radius : ℝ)
    (hH : 0 ≤ H) (hetaInfinity : 0 < etaInfinity)
    (hetaInfinity_lt_kick : etaInfinity < etaKick) (hstable : 2 * etaInfinity * H ≤ 1)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hentry_upper : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ energy)
    (hradius : 0 ≤ radius)
    (hbudget : 4 * energy * etaInfinity *
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
        (3 * radius / 4) ^ 2)
    (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hstep : ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ 3 * radius / 4 →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ energy →
      initializedMMNNPostEntryStepDistance target etaKick etaInfinity z t ≤ radius / 10)
    (hTaylor : ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          (initializedMMNNPostEntryCandidateSegment target etaKick etaInfinity z t s) ≤ radius) →
      populationLoss (decodeInitialization z).1
          (initializedMMNNPostEntryCandidateSegment target etaKick etaInfinity z t 1) target.eval ≤
        populationLoss (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            target.eval -
          learningRate etaKick etaInfinity (t + 1) *
            (1 - H * learningRate etaKick etaInfinity (t + 1) / 2) *
              initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t)
    (hplSucc : ∀ (t : ℕ), t + 1 <
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z →
      initializedMMNNPostEntryDistance target etaKick etaInfinity z (t + 1) ≤ 3 * radius / 4 →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤ energy →
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z (t + 1)) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) := by
  rcases hentry with hcaptured | hzero
  · exact ⟨0, Nat.zero_le _, hcaptured⟩
  · have hpl : ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ 3 * radius / 4 →
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ energy →
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t := by
      intro t ht hdistance hloss
      cases t with
      | zero => simpa using hzero
      | succ t => simpa only [Nat.succ_eq_add_one] using hplSucc t ht hdistance hloss
    apply ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_localCandidateTaylor
      (initializedPopulationGradientRun target etaKick etaInfinity z) energy radius nmu epsilon H
    · exact hradius
    · exact hH
    · exact hetaInfinity
    · exact hetaInfinity_lt_kick
    · exact hstable
    · exact hnmu
    · exact hrate
    · exact hepsilon
    · exact hentry_upper
    · simpa only [initializedMMNNPostEntryLoss, initializedMMNNPaperHorizon,
        initializedPopulationGradientRun, exactPopulationGradientRun,
        concreteScheduledMMNNRun] using hbudget
    · simpa only [initializedMMNNPostEntryDistance, initializedMMNNPostEntryStepDistance,
        initializedMMNNPostEntryLoss, initializedMMNNPaperHorizon,
        initializedPopulationGradientRun, exactPopulationGradientRun,
        concreteScheduledMMNNRun] using hstep
    · intro t ht hsegment
      apply hTaylor t (by
        simpa only [initializedMMNNPostEntryLoss, initializedMMNNPaperHorizon,
          initializedPopulationGradientRun, exactPopulationGradientRun,
          concreteScheduledMMNNRun] using ht)
      intro s hs hsone
      exact hsegment s hs hsone
    · simpa only [initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
        initializedMMNNPostEntryDistance, initializedMMNNPaperHorizon,
        initializedPopulationGradientRun, exactPopulationGradientRun,
        concreteScheduledMMNNRun] using hpl

/-- A high-probability certificate whose tail fields follow the actual
candidate-segment order of the manuscript's stopped-region argument. -/
structure InitializedMMNNCandidateTaylorCertificate {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon H : ℝ) where
  good : Set (InitializationCoordinate n r → ℝ)
  failure : ENNReal
  good_probability : 1 - failure ≤
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) good
  energy : (InitializationCoordinate n r → ℝ) → ℝ
  radius : (InitializationCoordinate n r → ℝ) → ℝ
  epsilon_pos : 0 < epsilon
  hessian_nonneg : 0 ≤ H
  etaInfinity_pos : 0 < etaInfinity
  etaInfinity_lt_kick : etaInfinity < etaKick
  stability : 2 * etaInfinity * H ≤ 1
  nmu_pos : 0 < nmu
  rate_le_one : etaInfinity * nmu / 2 ≤ 1
  entry_upper : ∀ z ∈ good,
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ energy z
  radius_nonneg : ∀ z ∈ good, 0 ≤ radius z
  radius_budget : ∀ z ∈ good,
    4 * energy z * etaInfinity *
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
        (3 * radius z / 4) ^ 2
  entry : ∀ z ∈ good,
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0
  candidate_step : ∀ z ∈ good,
    ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ 3 * radius z / 4 →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ energy z →
      initializedMMNNPostEntryStepDistance target etaKick etaInfinity z t ≤ radius z / 10
  candidate_taylor : ∀ z ∈ good,
    ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          (initializedMMNNPostEntryCandidateSegment target etaKick etaInfinity z t s) ≤ radius z) →
      populationLoss (decodeInitialization z).1
          (initializedMMNNPostEntryCandidateSegment target etaKick etaInfinity z t 1) target.eval ≤
        populationLoss (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            target.eval -
          learningRate etaKick etaInfinity (t + 1) *
            (1 - H * learningRate etaKick etaInfinity (t + 1) / 2) *
              initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t
  pl_succ : ∀ z ∈ good, ∀ (t : ℕ), t + 1 <
    initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z →
    initializedMMNNPostEntryDistance target etaKick etaInfinity z (t + 1) ≤ 3 * radius z / 4 →
    initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤ energy z →
    nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
      initializedMMNNPostEntryGradientSq target etaKick etaInfinity z (t + 1)

/-- The candidate-Taylor certificate exports the unchanged exact initialized
paper-horizon hitting event with its certified failure charge. -/
theorem highProbability_initializedMMNN_paperFirstHitting_of_candidateTaylor
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon H : ℝ)
    (certificate : InitializedMMNNCandidateTaylorCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon H) :
    1 - certificate.failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializedMMNNPaperFirstHittingEvent target etaKick etaInfinity nmu epsilon) := by
  calc
    1 - certificate.failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          certificate.good := certificate.good_probability
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializedMMNNPaperFirstHittingEvent target etaKick etaInfinity nmu epsilon) := by
      apply measure_mono
      intro z hz
      change HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
        (paperHorizon (initializedMMNNPostEntryLoss target etaKick etaInfinity z 0) epsilon
          (etaInfinity * nmu / 2))
      simpa only [initializedMMNNPaperHorizon] using
        initializedMMNNPostEntry_captureBy_paperHorizon_of_localCandidateTaylor_and_entry
          target etaKick etaInfinity nmu epsilon H z (certificate.energy z) (certificate.radius z)
          certificate.hessian_nonneg certificate.etaInfinity_pos certificate.etaInfinity_lt_kick
          certificate.stability certificate.nmu_pos certificate.rate_le_one certificate.epsilon_pos
          (certificate.entry_upper z hz) (certificate.radius_nonneg z hz)
          (certificate.radius_budget z hz) (certificate.entry z hz)
          (certificate.candidate_step z hz) (certificate.candidate_taylor z hz)
          (certificate.pl_succ z hz)

end

end MMNNTrain
