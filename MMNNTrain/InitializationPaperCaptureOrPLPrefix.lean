import MMNNTrain.InitializedStoppedPrefixCertificate
import MMNNTrain.StoppedTrajectoryRegion

/-!
The TeX proof needs PL only at pre-capture iterates. This certificate keeps
that capture-or-PL disjunction instead of assuming PL after capture. -/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Local half descent plus capture-or-PL at each prefix index implies the
paper-horizon hitting conclusion. A below-threshold iterate already proves
the goal, so its PL alternative is never needed. -/
theorem InitializedMMNN_captureBy_paperHorizon_of_local_halfDescent_captureOrPL
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (z : InitializationCoordinate n r → ℝ) (energy radius : ℝ)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ energy)
    (hradius : 0 ≤ radius)
    (hbudget : 4 * energy * etaInfinity *
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤ radius ^ 2)
    (hdescent : ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ radius →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ energy →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t -
          learningRate etaKick etaInfinity (t + 1) / 2 *
            initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t)
    (hcaptureOrPL : ∀ t ≤
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  let N := initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z
  have hentry' : run.postEntryLossTrace 0 ≤ energy := by
    change initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ energy
    exact hentry
  have hbudget' : 4 * energy * run.etaInfinity * N ≤ radius ^ 2 := by
    simpa only [run, N, initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, initializedMMNNPaperHorizon] using hbudget
  by_contra hno
  have hdescent' : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤
        radius → run.postEntryLossTrace t ≤ energy →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    intro t ht hd hl
    have hd' : initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ radius := by
      simpa only [initializedMMNNPostEntryDistance, run, initializedPopulationGradientRun,
        exactPopulationGradientRun, concreteScheduledMMNNRun] using hd
    have hl' : initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ energy := by
      simpa only [initializedMMNNPostEntryLoss, run, initializedPopulationGradientRun,
        exactPopulationGradientRun, concreteScheduledMMNNRun] using hl
    have h := hdescent t (by simpa only [N] using ht) hd' hl'
    simpa only [initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
      run, initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun] using h
  have hpl : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤
        radius → run.postEntryLossTrace t ≤ energy →
      nmu * run.postEntryLossTrace t ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    intro t ht _ _
    have hcase := hcaptureOrPL t (by simpa only [N] using Nat.le_of_lt ht)
    rcases hcase with hcaptured | hpl
    · exact (hno ⟨t, Nat.le_of_lt (by simpa only [N] using ht), hcaptured⟩).elim
    · simpa only [initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
        run, initializedPopulationGradientRun, exactPopulationGradientRun,
        concreteScheduledMMNNRun] using hpl
  have hhit := run.postEntry_captureBy_paperHorizon_of_local_stoppedRegion
    energy radius nmu epsilon hradius hetaInfinity hetaInfinity_lt_kick hnmu hrate hepsilon
    hentry' hbudget' hdescent' hpl
  exact hno (by simpa only [N, run, initializedPopulationGradientRun,
    exactPopulationGradientRun, concreteScheduledMMNNRun, initializedMMNNPostEntryLoss,
    initializedMMNNPaperHorizon] using hhit)

/-- A high-probability stopped-prefix certificate with the manuscript's
capture-or-PL alternative, rather than an unconditional PL field. -/
structure InitializedMMNNStoppedCaptureOrPLCertificate {n r : ℕ}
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
  half_descent : ∀ z ∈ good,
    ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ radius z →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ energy z →
      initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t -
          learningRate etaKick etaInfinity (t + 1) / 2 *
            initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t
  capture_or_pl : ∀ z ∈ good,
    ∀ t ≤ initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t

/-- The capture-or-PL certificate yields the initialized paper-horizon
first-hitting probability with no post-capture PL assumption. -/
theorem highProbability_initializedMMNN_paperFirstHitting_of_captureOrPL
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (certificate : InitializedMMNNStoppedCaptureOrPLCertificate (n := n) (r := r)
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
        InitializedMMNN_captureBy_paperHorizon_of_local_halfDescent_captureOrPL
          target etaKick etaInfinity nmu epsilon z (certificate.energy z) (certificate.radius z)
          certificate.etaInfinity_pos certificate.etaInfinity_lt_kick certificate.nmu_pos
          certificate.rate_le_one certificate.epsilon_pos (certificate.entry_upper z hz)
          (certificate.radius_nonneg z hz) (certificate.radius_budget z hz)
          (certificate.half_descent z hz) (certificate.capture_or_pl z hz)

end

end MMNNTrain
