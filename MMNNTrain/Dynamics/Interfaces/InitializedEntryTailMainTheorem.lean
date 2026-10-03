import MMNNTrain.Initialization.Trajectory.InitializationPostEntryTailCapture
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealProbabilityLowerBound

/-!
The certificate-to-probability bridge with the first-kick entry condition
separated from the strictly later post-entry trajectory tail.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The exact remaining certificate for the initialized MMNN first-hitting
theorem: a good-event probability bound, a time-zero capture-or-PL
alternative, and the later-time scheduled trajectory conditions. -/
structure InitializedMMNNEntryTailCertificate {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity hessianBound nmu epsilon : ℝ) where
  good : Set (InitializationCoordinate n r → ℝ)
  failure : ENNReal
  good_probability : 1 - failure ≤
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) good
  epsilon_pos : 0 < epsilon
  nmu_pos : 0 < nmu
  entry : ∀ z ∈ good,
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0
  tail : ∀ z ∈ good,
    ScheduledTrajectoryTailConditions
      (initializedMMNNPostEntryLoss target etaKick etaInfinity z)
      (initializedMMNNPostEntryGradientSq target etaKick etaInfinity z)
      etaKick etaInfinity hessianBound nmu

/-- Package an entry-tail certificate from a real-valued probability ledger.
The conversion to the ENNReal field is centralized here so downstream
probability splices only need to prove `0 ≤ failure` and a real measure lower
bound. -/
noncomputable def initializedMMNNEntryTailCertificate_of_real_good_probability
    {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity hessianBound nmu epsilon : ℝ)
    (good : Set (InitializationCoordinate n r → ℝ)) (failure : ℝ)
    (hfailure : 0 ≤ failure)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real good)
    (hepsilon : 0 < epsilon) (hnmu : 0 < nmu)
    (hentry : ∀ z ∈ good,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (htail : ∀ z ∈ good,
      ScheduledTrajectoryTailConditions
        (initializedMMNNPostEntryLoss target etaKick etaInfinity z)
        (initializedMMNNPostEntryGradientSq target etaKick etaInfinity z)
        etaKick etaInfinity hessianBound nmu) :
    InitializedMMNNEntryTailCertificate (n := n) (r := r) target etaKick etaInfinity
      hessianBound nmu epsilon where
  good := good
  failure := ENNReal.ofReal failure
  good_probability := one_sub_ofReal_le_measure_of_one_sub_le_measureReal
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) good
    hfailure hgood
  epsilon_pos := hepsilon
  nmu_pos := hnmu
  entry := hentry
  tail := htail

/-- The exact paper-horizon hitting event for the initialized post-entry run. -/
def initializedMMNNPaperFirstHittingEvent {n r : ℕ}
    (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
    (paperHorizon
      (initializedMMNNPostEntryLoss target etaKick etaInfinity z 0) epsilon
      (etaInfinity * nmu / 2))}

/-- The time-zero entry alternative and the later-time tail certificate imply
the main paper-horizon probability conclusion for the actual initialized MMNN
experiment. -/
theorem highProbability_initializedMMNN_paperFirstHitting_of_entryTail
    {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity hessianBound nmu epsilon : ℝ)
    (certificate : InitializedMMNNEntryTailCertificate (n := n) (r := r) target etaKick etaInfinity
      hessianBound nmu epsilon) :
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
      exact initializedMMNNPostEntry_captureBy_paperHorizon_of_tail_and_entry_alternative
        target etaKick etaInfinity hessianBound nmu epsilon z
        (certificate.tail z hz) (certificate.entry z hz)
        certificate.epsilon_pos certificate.nmu_pos

end

end MMNNTrain
