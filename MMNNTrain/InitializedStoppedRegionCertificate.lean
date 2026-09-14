import MMNNTrain.InitializedStoppedPrefixCertificate
import MMNNTrain.StoppedTrajectoryRegion

/-!
The initialized MMNN first-hitting bridge with analytic inputs restricted to
the finite radius-and-loss stopped region of the candidate-prefix argument.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The first-kick alternative and local stopped-region inputs imply capture
for one actual initialized MMNN run. -/
theorem initializedMMNNPostEntry_captureBy_paperHorizon_of_local_stoppedRegion_and_entry
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (z : InitializationCoordinate n r → ℝ) (energy radius : ℝ)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hentry_upper : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ energy)
    (hradius : 0 ≤ radius)
    (hbudget : 4 * energy * etaInfinity *
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤ radius ^ 2)
    (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hhalfDescent : ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ radius →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ energy →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t -
          learningRate etaKick etaInfinity (t + 1) / 2 *
            initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t)
    (hplSucc : ∀ (t : ℕ), t + 1 <
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z →
      initializedMMNNPostEntryDistance target etaKick etaInfinity z (t + 1) ≤ radius →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤ energy →
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z (t + 1)) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) := by
  rcases hentry with hcaptured | hzero
  · exact ⟨0, Nat.zero_le _, hcaptured⟩
  · have hpl : ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ radius →
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ energy →
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t := by
      intro t ht hdistance hloss
      cases t with
      | zero => simpa using hzero
      | succ t => simpa only [Nat.succ_eq_add_one] using hplSucc t ht hdistance hloss
    simpa only [initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
      initializedMMNNPostEntryDistance, initializedMMNNPaperHorizon,
      initializedPopulationGradientRun, exactPopulationGradientRun, concreteScheduledMMNNRun] using
      ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_local_stoppedRegion
        (initializedPopulationGradientRun target etaKick etaInfinity z) energy radius nmu epsilon
        hradius hetaInfinity hetaInfinity_lt_kick hnmu hrate hepsilon hentry_upper hbudget
        hhalfDescent hpl

/-- A high-probability certificate whose tail inputs are used only on the
finite radius-and-loss stopped region. -/
structure InitializedMMNNStoppedRegionCertificate {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ) where
  good : Set (InitializationCoordinate n r → ℝ)
  failure : ENNReal
  good_probability : 1 - failure ≤
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) good
  energy : (InitializationCoordinate n r → ℝ) → ℝ
  radius : (InitializationCoordinate n r → ℝ) → ℝ
  epsilon_pos : 0 < epsilon
  etaInfinity_pos : 0 < etaInfinity
  etaInfinity_lt_kick : etaInfinity < etaKick
  nmu_pos : 0 < nmu
  rate_le_one : etaInfinity * nmu / 2 ≤ 1
  entry_upper : ∀ z ∈ good,
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ energy z
  radius_nonneg : ∀ z ∈ good, 0 ≤ radius z
  radius_budget : ∀ z ∈ good,
    4 * energy z * etaInfinity *
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤ radius z ^ 2
  entry : ∀ z ∈ good,
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0
  half_descent : ∀ z ∈ good,
    ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ radius z →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ energy z →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t -
          learningRate etaKick etaInfinity (t + 1) / 2 *
            initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t
  pl_succ : ∀ z ∈ good, ∀ (t : ℕ), t + 1 <
    initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z →
      initializedMMNNPostEntryDistance target etaKick etaInfinity z (t + 1) ≤ radius z →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤ energy z →
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z (t + 1)

/-- The stopped-region certificate yields the exact initialized paper-horizon
probability conclusion without analytic assumptions outside its stopped set. -/
theorem highProbability_initializedMMNN_paperFirstHitting_of_stoppedRegion
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon) :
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
        initializedMMNNPostEntry_captureBy_paperHorizon_of_local_stoppedRegion_and_entry
          target etaKick etaInfinity nmu epsilon z (certificate.energy z) (certificate.radius z)
          certificate.etaInfinity_pos certificate.etaInfinity_lt_kick certificate.nmu_pos
          certificate.rate_le_one certificate.epsilon_pos (certificate.entry_upper z hz)
          (certificate.radius_nonneg z hz) (certificate.radius_budget z hz)
          (certificate.entry z hz) (certificate.half_descent z hz) (certificate.pl_succ z hz)

end

end MMNNTrain
