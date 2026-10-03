import MMNNTrain.Dynamics.StoppedPath.InitializedStoppedPrefixCertificate
import MMNNTrain.Dynamics.StoppedPath.StoppedTrajectoryRegion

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

/-- On the nontrivial entry branch, the same local stopped-region certificate
gives the manuscript's exponential decay at every time in its paper prefix. -/
theorem initializedMMNNPostEntry_exponential_bound_of_local_stoppedRegion_and_entry
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (z : InitializationCoordinate n r → ℝ) (energy radius : ℝ)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick)
    (hnmu : 0 ≤ nmu) (hrate : etaInfinity * nmu / 2 ≤ 1)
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
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z (t + 1))
    (hentryAbove : epsilon < initializedMMNNPostEntryLoss target etaKick etaInfinity z 0)
    {t : ℕ} (ht : t ≤ initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤
      Real.exp (-(etaInfinity * nmu / 2) * (t : ℝ)) *
        initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 := by
  have hzero : nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
      initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0 :=
    hentry.resolve_left (not_le_of_gt hentryAbove)
  have hpl : ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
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
    ScheduledMMNNRun.postEntry_exponential_bound_of_local_stoppedRegion
      (initializedPopulationGradientRun target etaKick etaInfinity z)
      (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) energy radius nmu
      hradius hetaInfinity hetaInfinity_lt_kick hnmu hrate hentry_upper hbudget hhalfDescent hpl ht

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

/-- The certificate's own good event supplies the post-entry geometric
conclusion whenever its entry loss is still above the target tolerance. -/
theorem InitializedMMNNStoppedRegionCertificate.exponential_bound
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ certificate.good)
    (hentryAbove : epsilon < initializedMMNNPostEntryLoss target etaKick etaInfinity z 0)
    {t : ℕ} (ht : t ≤ initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤
      Real.exp (-(etaInfinity * nmu / 2) * (t : ℝ)) *
        initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 := by
  exact initializedMMNNPostEntry_exponential_bound_of_local_stoppedRegion_and_entry
    target etaKick etaInfinity nmu epsilon z (certificate.energy z) (certificate.radius z)
    certificate.etaInfinity_pos certificate.etaInfinity_lt_kick certificate.nmu_pos.le
    certificate.rate_le_one (certificate.entry_upper z hz) (certificate.radius_nonneg z hz)
    (certificate.radius_budget z hz) (certificate.entry z hz)
    (certificate.half_descent z hz) (certificate.pl_succ z hz) hentryAbove ht

/-- The paper-prefix geometric conclusion on the nontrivial post-entry branch. -/
def initializedMMNNPostEntryPaperGeometricEvent {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ t ≤ initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      epsilon < initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 →
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤
          Real.exp (-(etaInfinity * nmu / 2) * (t : ℝ)) *
            initializedMMNNPostEntryLoss target etaKick etaInfinity z 0}

/-- The stopped-region certificate controls paper-horizon capture and the
post-entry geometric conclusion on the same good event. -/
theorem highProbability_initializedMMNN_paperFirstHitting_and_geometric_of_stoppedRegion
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon) :
    1 - certificate.failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializedMMNNPaperFirstHittingEvent target etaKick etaInfinity nmu epsilon ∩
          initializedMMNNPostEntryPaperGeometricEvent target etaKick etaInfinity nmu epsilon) := by
  calc
    1 - certificate.failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          certificate.good := certificate.good_probability
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializedMMNNPaperFirstHittingEvent target etaKick etaInfinity nmu epsilon ∩
            initializedMMNNPostEntryPaperGeometricEvent
              target etaKick etaInfinity nmu epsilon) := by
      apply measure_mono
      intro z hz
      constructor
      · change HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
          (paperHorizon (initializedMMNNPostEntryLoss target etaKick etaInfinity z 0) epsilon
            (etaInfinity * nmu / 2))
        simpa only [initializedMMNNPaperHorizon] using
          initializedMMNNPostEntry_captureBy_paperHorizon_of_local_stoppedRegion_and_entry
            target etaKick etaInfinity nmu epsilon z (certificate.energy z) (certificate.radius z)
            certificate.etaInfinity_pos certificate.etaInfinity_lt_kick certificate.nmu_pos
            certificate.rate_le_one certificate.epsilon_pos (certificate.entry_upper z hz)
            (certificate.radius_nonneg z hz) (certificate.radius_budget z hz)
            (certificate.entry z hz) (certificate.half_descent z hz) (certificate.pl_succ z hz)
      · intro t ht hentryAbove
        exact certificate.exponential_bound target etaKick etaInfinity nmu epsilon hz hentryAbove ht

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

/- The stopped-region certificate also yields the fixed-horizon conclusion
once the scalar ledger bounds every sample's paper horizon.  This keeps the
local analytic certificate separate from the global horizon comparison. -/
theorem highProbability_initializedMMNN_boundedFirstHitting_of_stoppedRegion
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    (horizon : ℕ)
    (hhorizon : ∀ z ∈ certificate.good,
      paperHorizon
        (initializedMMNNPostEntryLoss target etaKick etaInfinity z 0) epsilon
        (etaInfinity * nmu / 2) ≤ horizon) :
    1 - certificate.failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
          horizon} := by
  calc
    1 - certificate.failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          certificate.good := certificate.good_probability
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
            horizon} := by
      apply measure_mono
      intro z hz
      by_cases hcaptured :
          initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon
      · exact ⟨0, Nat.zero_le _, hcaptured⟩
      · have hpaper :
            HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
              (paperHorizon
                (initializedMMNNPostEntryLoss target etaKick etaInfinity z 0) epsilon
                (etaInfinity * nmu / 2)) := by
          simpa only [initializedMMNNPaperHorizon] using
            initializedMMNNPostEntry_captureBy_paperHorizon_of_local_stoppedRegion_and_entry
              target etaKick etaInfinity nmu epsilon z (certificate.energy z) (certificate.radius z)
              certificate.etaInfinity_pos certificate.etaInfinity_lt_kick certificate.nmu_pos
              certificate.rate_le_one certificate.epsilon_pos
              (certificate.entry_upper z hz) (certificate.radius_nonneg z hz)
              (certificate.radius_budget z hz) (certificate.entry z hz)
              (certificate.half_descent z hz) (certificate.pl_succ z hz)
        obtain ⟨t, ht, hlt⟩ := hpaper
        exact ⟨t, ht.trans (hhorizon z hz), hlt⟩

/-- The fixed-horizon stopped-region conclusion can retain the geometric
decay statement on the same certificate event. -/
theorem highProbability_initializedMMNN_boundedFirstHitting_and_geometric_of_stoppedRegion
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    (horizon : ℕ)
    (hhorizon : ∀ z ∈ certificate.good,
      paperHorizon
        (initializedMMNNPostEntryLoss target etaKick etaInfinity z 0) epsilon
        (etaInfinity * nmu / 2) ≤ horizon) :
    1 - certificate.failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ({z | HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
            horizon} ∩
          initializedMMNNPostEntryPaperGeometricEvent target etaKick etaInfinity nmu epsilon) := by
  calc
    1 - certificate.failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          certificate.good := certificate.good_probability
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ({z | HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
              horizon} ∩
            initializedMMNNPostEntryPaperGeometricEvent target etaKick etaInfinity nmu epsilon) := by
      apply measure_mono
      intro z hz
      constructor
      · by_cases hcaptured :
            initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon
        · exact ⟨0, Nat.zero_le _, hcaptured⟩
        · have hpaper :
              HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
                (paperHorizon
                  (initializedMMNNPostEntryLoss target etaKick etaInfinity z 0) epsilon
                  (etaInfinity * nmu / 2)) := by
            simpa only [initializedMMNNPaperHorizon] using
              initializedMMNNPostEntry_captureBy_paperHorizon_of_local_stoppedRegion_and_entry
                target etaKick etaInfinity nmu epsilon z (certificate.energy z)
                (certificate.radius z) certificate.etaInfinity_pos
                certificate.etaInfinity_lt_kick certificate.nmu_pos certificate.rate_le_one
                certificate.epsilon_pos (certificate.entry_upper z hz)
                (certificate.radius_nonneg z hz) (certificate.radius_budget z hz)
                (certificate.entry z hz) (certificate.half_descent z hz)
                (certificate.pl_succ z hz)
          obtain ⟨t, ht, hlt⟩ := hpaper
          exact ⟨t, ht.trans (hhorizon z hz), hlt⟩
      · intro t ht hentryAbove
        exact certificate.exponential_bound target etaKick etaInfinity nmu epsilon hz
          hentryAbove ht

end

end MMNNTrain
