import MMNNTrain.Initialization.Trajectory.InitializationPaperStoppedRadiusBudget
import MMNNTrain.Initialization.Trajectory.InitializationSelectedPaperHorizonBudget
import MMNNTrain.Dynamics.StoppedPath.InitializedStoppedRegionCertificate

/-!
# Stopped-region certificates to the manuscript-indexed headline event

Post-entry time `t` is source iterate `t + 1`.  This module performs that
index shift for an arbitrary stopped-region certificate, retains the entry
energy and geometric conclusions on the same event, and specializes the
result to the selected logarithmic schedules uniformly in the hidden rank.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The literal manuscript-indexed hitting event. -/
def initializedMMNNHeadlineHittingEvent {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity epsilon : ℝ) (horizon : ℕ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ m ≤ horizon,
    (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace m ≤ epsilon}

/-- The first-kick energy cap in the manuscript's source indexing. -/
def initializedMMNNHeadlineEnergyCapEvent {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity energyCap : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace 1 ≤ energyCap}

/-- The geometric conclusion in source indexing, with exponent `m - 1`. -/
def initializedMMNNHeadlineGeometricEvent {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity nmu epsilon : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ m, 1 ≤ m →
    m - 1 ≤ initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z →
    epsilon < (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace 1 →
    (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace m ≤
      Real.exp (-(etaInfinity * nmu / 2) * ((m - 1 : ℕ) : ℝ)) *
        (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace 1}

/-- A stopped-region certificate with a deterministic entry-energy cap gives
the literal source-indexed hitting, energy-cap, and geometric conclusions.
The horizon premise includes the necessary one-step entry offset. -/
theorem highProbability_initializedMMNN_sourceHitting_energy_geometric_of_stoppedRegion
    {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity nmu epsilon energyCap : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    (sourceHorizon : ℕ)
    (hentryUpper : ∀ z ∈ certificate.good,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ energyCap)
    (hhorizon :
      paperHorizon energyCap epsilon (etaInfinity * nmu / 2) + 1 ≤ sourceHorizon) :
    1 - certificate.failure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (initializedMMNNHeadlineEnergyCapEvent target etaKick etaInfinity energyCap ∩
          (initializedMMNNHeadlineHittingEvent target etaKick etaInfinity epsilon sourceHorizon ∩
            initializedMMNNHeadlineGeometricEvent
              target etaKick etaInfinity nmu epsilon)) := by
  calc
    1 - certificate.failure ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) certificate.good :=
      certificate.good_probability
    _ ≤ (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
        (initializedMMNNHeadlineEnergyCapEvent target etaKick etaInfinity energyCap ∩
          (initializedMMNNHeadlineHittingEvent target etaKick etaInfinity epsilon sourceHorizon ∩
            initializedMMNNHeadlineGeometricEvent
              target etaKick etaInfinity nmu epsilon)) := by
      apply measure_mono
      intro z hz
      have hentry := hentryUpper z hz
      have hrate : 0 < etaInfinity * nmu / 2 := by
        exact div_pos (mul_pos certificate.etaInfinity_pos certificate.nmu_pos) (by norm_num)
      have hpaper :
          initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
            paperHorizon energyCap epsilon (etaInfinity * nmu / 2) := by
        unfold initializedMMNNPaperHorizon
        exact paperHorizon_mono_of_nonneg_of_le
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryLossTrace_nonneg
            0)
          hentry certificate.epsilon_pos hrate
      have hhitting : HitsBy
          (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
          (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) := by
        simpa only [initializedMMNNPaperHorizon] using
          initializedMMNNPostEntry_captureBy_paperHorizon_of_local_stoppedRegion_and_entry
            target etaKick etaInfinity nmu epsilon z (certificate.energy z)
            (certificate.radius z) certificate.etaInfinity_pos
            certificate.etaInfinity_lt_kick certificate.nmu_pos certificate.rate_le_one
            certificate.epsilon_pos (certificate.entry_upper z hz)
            (certificate.radius_nonneg z hz) (certificate.radius_budget z hz)
            (certificate.entry z hz) (certificate.half_descent z hz)
            (certificate.pl_succ z hz)
      refine ⟨?_, ?_, ?_⟩
      · change (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace 1 ≤
          energyCap
        simpa only [initializedMMNNPostEntryLoss, ScheduledMMNNRun.postEntryLossTrace,
          Nat.zero_add] using hentry
      · rcases hhitting with ⟨t, ht, hloss⟩
        refine ⟨t + 1, (Nat.succ_le_succ ht).trans
          ((Nat.add_le_add_right hpaper 1).trans hhorizon), ?_⟩
        simpa only [initializedMMNNPostEntryLoss,
          ScheduledMMNNRun.postEntryLossTrace] using hloss
      · intro m hm hprefix hentryAbove
        have hshift : m - 1 + 1 = m := Nat.sub_add_cancel hm
        simpa only [initializedMMNNHeadlineGeometricEvent, initializedMMNNPostEntryLoss,
          ScheduledMMNNRun.postEntryLossTrace, hshift] using
          certificate.exponential_bound target etaKick etaInfinity nmu epsilon hz
            hentryAbove hprefix

/-- The selected schedules give the manuscript-indexed joint conclusion
eventually in width, uniformly in the hidden rank.  Hence this theorem can be
instantiated with `r = ceil((log n)^R)` inside the eventual statement. -/
theorem eventually_highProbability_initializedMMNN_sourceSelectedHorizon_of_stoppedRegion
    (target : RealTrigPolynomial)
    (expansion Kanc Q lambda deltaExp zeta energyCap : ℝ)
    (hKanc : 0 ≤ Kanc) (hQ : 0 < Q) (hlambda : 0 < lambda)
    (hdelta : 0 < deltaExp) (hzeta : 0 < zeta) (henergyCap : 0 < energyCap) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      ∀ certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
        target (etaKick n r expansion)
          (etaInfinity n (selectedStepExponent Kanc deltaExp))
          ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)))
          (logarithmicTailTolerance n zeta),
      (∀ z ∈ certificate.good,
        initializedMMNNPostEntryLoss target (etaKick n r expansion)
          (etaInfinity n (selectedStepExponent Kanc deltaExp)) z 0 ≤ energyCap) →
      1 - certificate.failure ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
          (initializedMMNNHeadlineEnergyCapEvent target (etaKick n r expansion)
              (etaInfinity n (selectedStepExponent Kanc deltaExp)) energyCap ∩
            (initializedMMNNHeadlineHittingEvent target (etaKick n r expansion)
                (etaInfinity n (selectedStepExponent Kanc deltaExp))
                (logarithmicTailTolerance n zeta)
                (logarithmicHorizon n
                  (selectedTimeExponent Kanc Q lambda deltaExp)) ∩
              initializedMMNNHeadlineGeometricEvent target (etaKick n r expansion)
                (etaInfinity n (selectedStepExponent Kanc deltaExp))
                ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)))
                (logarithmicTailTolerance n zeta))) := by
  filter_upwards
    [eventually_selected_paperHorizon_succ_le_selectedLogarithmicHorizon
      Kanc Q lambda deltaExp zeta energyCap hKanc hQ hlambda hdelta hzeta henergyCap]
      with n hn
  intro r certificate hentryUpper
  exact highProbability_initializedMMNN_sourceHitting_energy_geometric_of_stoppedRegion
    target (etaKick n r expansion) (etaInfinity n (selectedStepExponent Kanc deltaExp))
      ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda)))
      (logarithmicTailTolerance n zeta) energyCap certificate
      (logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp))
      hentryUpper hn.2.2.2

end

end MMNNTrain
