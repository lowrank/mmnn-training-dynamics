import MMNNTrain.HorizonComparison
import MMNNTrain.InitializationDirectTaylorH10ActualCovarianceHighShellHittingProbability

/-!
The fixed logarithmic-horizon bridge for the actual direct-Taylor covariance
high-shell route.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The deterministic post-entry energy conclusion, stated as an event so it
can be retained on the same samples as hitting and prefix decay. -/
def initializedMMNNPostEntryEnergyCapEvent {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity E : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E}

/-- The literal manuscript-indexed hitting event.  Post-entry time `t`
corresponds to source iterate `t + 1`, because iterate zero is pre-kick. -/
def initializedMMNNSourceHittingEvent {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity epsilon : ℝ) (horizon : ℕ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ m ≤ horizon,
    (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace m ≤ epsilon}

/-- The manuscript-indexed version of the deterministic post-entry energy
cap, whose left side is the first-kick loss. -/
def initializedMMNNSourceEnergyCapEvent {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity E : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace 1 ≤ E}

/-- The manuscript-indexed geometric conclusion.  It is a reindexing of the
post-entry prefix by `m = t + 1`; its exponent is therefore `m - 1`. -/
def initializedMMNNSourcePaperGeometricEvent {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity nmu epsilon : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ m, 1 ≤ m →
    m - 1 ≤ initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z →
    epsilon < (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace 1 →
    (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace m ≤
      Real.exp (-(etaInfinity * nmu / 2) * ((m - 1 : ℕ) : ℝ)) *
        (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace 1}

/-- A post-entry hit at `t` is the exact source-iterate hit at `t + 1`. -/
theorem initializedMMNN_mem_sourceHittingEvent_of_postEntry
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity epsilon : ℝ)
    (z : InitializationCoordinate n r → ℝ) {postEntryHorizon sourceHorizon : ℕ}
    (hhitting : HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      postEntryHorizon)
    (horizonBound : postEntryHorizon + 1 ≤ sourceHorizon) :
    z ∈ initializedMMNNSourceHittingEvent target etaKick etaInfinity epsilon sourceHorizon := by
  rcases hhitting with ⟨t, ht, hloss⟩
  refine ⟨t + 1, (Nat.succ_le_succ ht).trans horizonBound, ?_⟩
  simpa only [initializedMMNNPostEntryLoss, ScheduledMMNNRun.postEntryLossTrace] using hloss

/-- The post-entry energy event is exactly the source event at iterate one. -/
theorem initializedMMNN_mem_sourceEnergyCapEvent_of_postEntry
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity E : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hcap : z ∈ initializedMMNNPostEntryEnergyCapEvent target etaKick etaInfinity E) :
    z ∈ initializedMMNNSourceEnergyCapEvent target etaKick etaInfinity E := by
  simpa only [initializedMMNNPostEntryEnergyCapEvent, initializedMMNNSourceEnergyCapEvent,
    initializedMMNNPostEntryLoss, ScheduledMMNNRun.postEntryLossTrace] using hcap

/-- The post-entry prefix decay statement reindexes to the exact source
iterate convention in the manuscript. -/
theorem initializedMMNN_mem_sourcePaperGeometricEvent_of_postEntry
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity nmu epsilon : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hgeometric : z ∈ initializedMMNNPostEntryPaperGeometricEvent
      target etaKick etaInfinity nmu epsilon) :
    z ∈ initializedMMNNSourcePaperGeometricEvent target etaKick etaInfinity nmu epsilon := by
  intro m hm hprefix hentryAbove
  have hshift : m - 1 + 1 = m := Nat.sub_add_cancel hm
  simpa only [initializedMMNNSourcePaperGeometricEvent, initializedMMNNPostEntryPaperGeometricEvent,
    initializedMMNNPostEntryLoss, ScheduledMMNNRun.postEntryLossTrace, hshift] using
    hgeometric (m - 1) hprefix hentryAbove

/-- A direct-Taylor high-shell event gives fixed logarithmic hitting and the
paper-prefix geometric conclusion on the same samples once both eventwise
inputs are supplied. -/
theorem measureReal_initializedMMNN_logHitting_and_geometric_lower_of_directTaylorH10HighShell
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ) {d : ℝ}
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    (etaInfinity nmu epsilon failure timeExponent : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor))
    (hhighFull : ∀ z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent
      target n r M B A W H strictTau covarianceHighRadius covarianceComplementRadius d
        delta sourceTau projectionHighRadius amplitudeRadius residualFloor,
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M strictTau z).2‖ ≤
          covarianceHighRadius)
    (hhitting : ∀ z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor,
      HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
        (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z))
    (hhorizon : ∀ z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor,
      initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
        logarithmicHorizon n timeExponent)
    (hgeometric : ∀ z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent
      target n r M B A W H strictTau covarianceHighRadius covarianceComplementRadius d
        delta sourceTau projectionHighRadius amplitudeRadius residualFloor,
      ∀ t ≤ initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z,
        epsilon < initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 →
        initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z t ≤
          Real.exp (-(etaInfinity * nmu / 2) * (t : ℝ)) *
            initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0) :
    1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ({z | HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z)
            epsilon (logarithmicHorizon n timeExponent)} ∩
          initializedMMNNPostEntryPaperGeometricEvent target (etaKick n r expansion)
            etaInfinity nmu epsilon) := by
  calc
    1 - failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
            B A W H strictTau covarianceHighRadius covarianceComplementRadius d
              delta sourceTau
              projectionHighRadius amplitudeRadius residualFloor) := hgood
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          ({z | HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z)
              epsilon (logarithmicHorizon n timeExponent)} ∩
            initializedMMNNPostEntryPaperGeometricEvent target (etaKick n r expansion)
              etaInfinity nmu epsilon) := by
      apply measureReal_mono
      · intro z hz
        constructor
        · rcases hhitting z hz with ⟨t, ht, hloss⟩
          exact ⟨t, ht.trans (hhorizon z hz), hloss⟩
        · exact hgeometric z hz
      · exact measure_ne_top _ _

/-- An eventwise paper-horizon bound transfers the direct-Taylor common-event
probability to the manuscript's fixed logarithmic first-hitting horizon. -/
theorem measureReal_initializedMMNN_logHitting_lower_of_directTaylorH10HighShell
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ) {d : ℝ}
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    (etaInfinity nmu epsilon failure timeExponent : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor))
    (hhitting : ∀ z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor,
      HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
        (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z))
    (hhorizon : ∀ z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor,
      initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
        logarithmicHorizon n timeExponent) :
    1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z)
          epsilon (logarithmicHorizon n timeExponent)} := by
  calc
    1 - failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
            B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
              projectionHighRadius amplitudeRadius residualFloor) := hgood
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z)
            epsilon (logarithmicHorizon n timeExponent)} := by
      apply measureReal_mono
      · intro z hz
        rcases hhitting z hz with ⟨t, ht, hloss⟩
        exact ⟨t, ht.trans (hhorizon z hz), hloss⟩
      · exact measure_ne_top _ _

/-- Full entry supplies a deterministic energy cap, so the direct-Taylor
common event needs only one scalar logarithmic-horizon budget.  Samples that
already hit at post-entry time zero do not incur a paper-horizon comparison. -/
theorem measureReal_initializedMMNN_logHitting_lower_of_directTaylorH10HighShell_of_energyCap
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ) {d : ℝ}
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    (etaInfinity nmu epsilon failure timeExponent : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor))
    (hhitting : ∀ z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor,
      HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
        (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z))
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hepsilon : 0 < epsilon)
    (hfirstKick : etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1)
    (horizonBudget :
      (2 / (etaInfinity * nmu / 2)) *
          Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon) + 1 ≤
        (Real.log (n : ℝ)) ^ timeExponent) :
    1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z)
          epsilon (logarithmicHorizon n timeExponent)} := by
  calc
    1 - failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
            B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
              projectionHighRadius amplitudeRadius residualFloor) := hgood
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z)
            epsilon (logarithmicHorizon n timeExponent)} := by
      apply measureReal_mono
      · intro z hz
        by_cases hcaptured :
            initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ epsilon
        · exact ⟨0, Nat.zero_le _, hcaptured⟩
        · rcases hhitting z hz with ⟨t, ht, hloss⟩
          have hzFull : z ∈ fullEntryEvent n r B A W H := hz.1.1.1.1
          have hentryUpper :
              initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
                fullEntryPostEntryEnergyCap target n B A := by
            exact fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
              target B A W H (etaKick n r expansion) etaInfinity hB hA hW hetaInfinity
                hetaInfinity_lt_kick z hzFull hfirstKick
          have hentryAbove : epsilon <
              initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 :=
            lt_of_not_ge hcaptured
          have henergy : epsilon < fullEntryPostEntryEnergyCap target n B A :=
            hentryAbove.trans_le hentryUpper
          have hrate : 0 < etaInfinity * nmu / 2 := by positivity
          have hpaper :
              initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
                paperHorizon (fullEntryPostEntryEnergyCap target n B A) epsilon
                  (etaInfinity * nmu / 2) := by
            unfold initializedMMNNPaperHorizon
            exact paperHorizon_mono_of_target_lt hepsilon hentryAbove hentryUpper hrate
          have hfixed :
              paperHorizon (fullEntryPostEntryEnergyCap target n B A) epsilon
                  (etaInfinity * nmu / 2) ≤ logarithmicHorizon n timeExponent := by
            exact paperHorizon_le_logarithmicHorizon_of_pos hepsilon henergy hrate horizonBudget
          exact ⟨t, ht.trans (hpaper.trans hfixed), hloss⟩
      · exact measure_ne_top _ _

/-- Full entry transfers the direct-Taylor common event to the literal
manuscript-indexed logarithmic hit and geometric-decay conclusions together.
The zero-time captured branch needs no paper-horizon comparison. -/
theorem measureReal_directTaylorH10HighShell_sourceHitting_and_geometric_of_energyCap
    (target : RealTrigPolynomial) {n r M : ℕ}
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ) {d : ℝ}
    (delta sourceTau projectionHighRadius amplitudeRadius residualFloor : ℝ)
    (etaInfinity nmu epsilon failure timeExponent : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor))
    (hhitting : ∀ z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
      B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
        projectionHighRadius amplitudeRadius residualFloor,
      HitsBy (initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z) epsilon
        (initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z))
    (hgeometric : ∀ z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent
      target n r M B A W H strictTau covarianceHighRadius covarianceComplementRadius d
        delta sourceTau projectionHighRadius amplitudeRadius residualFloor,
      ∀ t ≤ initializedMMNNPaperHorizon target (etaKick n r expansion) etaInfinity nmu epsilon z,
        epsilon < initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 →
        initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z t ≤
          Real.exp (-(etaInfinity * nmu / 2) * (t : ℝ)) *
            initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hepsilon : 0 < epsilon)
    (hfirstKick : etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1)
    (horizonNontrivial : 1 ≤ (Real.log (n : ℝ)) ^ timeExponent)
    (horizonBudget :
      (2 / (etaInfinity * nmu / 2)) *
          Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon) + (1 : ℝ) + 1 ≤
        (Real.log (n : ℝ)) ^ timeExponent) :
    1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializedMMNNSourceEnergyCapEvent target (etaKick n r expansion) etaInfinity
          (fullEntryPostEntryEnergyCap target n B A) ∩
          (initializedMMNNSourceHittingEvent target (etaKick n r expansion) etaInfinity epsilon
            (logarithmicHorizon n timeExponent) ∩
              initializedMMNNSourcePaperGeometricEvent target (etaKick n r expansion)
              etaInfinity nmu epsilon)) := by
  have horizonOne : 1 ≤ logarithmicHorizon n timeExponent :=
    one_le_logarithmicHorizon horizonNontrivial
  calc
    1 - failure ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
            B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
              projectionHighRadius amplitudeRadius residualFloor) := hgood
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializedMMNNSourceEnergyCapEvent target (etaKick n r expansion) etaInfinity
            (fullEntryPostEntryEnergyCap target n B A) ∩
            (initializedMMNNSourceHittingEvent target (etaKick n r expansion) etaInfinity epsilon
              (logarithmicHorizon n timeExponent) ∩
              initializedMMNNSourcePaperGeometricEvent target (etaKick n r expansion)
                etaInfinity nmu epsilon)) := by
      apply measureReal_mono
      · intro z hz
        constructor
        · apply initializedMMNN_mem_sourceEnergyCapEvent_of_postEntry
            target (etaKick n r expansion) etaInfinity (fullEntryPostEntryEnergyCap target n B A) z
          change initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
            fullEntryPostEntryEnergyCap target n B A
          exact fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
            target B A W H (etaKick n r expansion) etaInfinity hB hA hW hetaInfinity
              hetaInfinity_lt_kick z hz.1.1.1.1 hfirstKick
        · constructor
          · by_cases hcaptured : initializedMMNNPostEntryLoss
              target (etaKick n r expansion) etaInfinity z 0 ≤ epsilon
            · apply initializedMMNN_mem_sourceHittingEvent_of_postEntry
                target (etaKick n r expansion) etaInfinity epsilon z
                  (postEntryHorizon := 0)
              · exact ⟨0, Nat.zero_le _, hcaptured⟩
              · simpa only [Nat.zero_add] using horizonOne
            ·
              have hzFull : z ∈ fullEntryEvent n r B A W H := hz.1.1.1.1
              have hentryUpper :
                  initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤
                    fullEntryPostEntryEnergyCap target n B A := by
                exact fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_energyCap
                  target B A W H (etaKick n r expansion) etaInfinity hB hA hW hetaInfinity
                    hetaInfinity_lt_kick z hzFull hfirstKick
              have hentryAbove : epsilon <
                  initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 :=
                lt_of_not_ge hcaptured
              have henergy : epsilon < fullEntryPostEntryEnergyCap target n B A :=
                hentryAbove.trans_le hentryUpper
              have hrate : 0 < etaInfinity * nmu / 2 := by positivity
              have hpaper : initializedMMNNPaperHorizon
                  target (etaKick n r expansion) etaInfinity nmu epsilon z ≤
                    paperHorizon (fullEntryPostEntryEnergyCap target n B A) epsilon
                      (etaInfinity * nmu / 2) := by
                unfold initializedMMNNPaperHorizon
                exact paperHorizon_mono_of_target_lt hepsilon hentryAbove hentryUpper hrate
              have hfixed :
                  paperHorizon (fullEntryPostEntryEnergyCap target n B A) epsilon
                      (etaInfinity * nmu / 2) + 1 ≤ logarithmicHorizon n timeExponent := by
                exact paperHorizon_add_le_logarithmicHorizon_of_pos
                  (n := n) (offset := 1) hepsilon henergy hrate
                    (by simpa only [Nat.cast_one] using horizonBudget)
              apply initializedMMNN_mem_sourceHittingEvent_of_postEntry
                target (etaKick n r expansion) etaInfinity epsilon z
              · exact hhitting z hz
              · exact (Nat.add_le_add_right hpaper 1).trans hfixed
          · exact initializedMMNN_mem_sourcePaperGeometricEvent_of_postEntry
              target (etaKick n r expansion) etaInfinity nmu epsilon z (hgeometric z hz)
      · exact measure_ne_top _ _

/-- The canonical direct-Taylor `H^10` stopped-region scalars turn a high-shell
probability estimate into the manuscript-indexed joint conclusion. -/
theorem measureReal_directTaylorH10HighShell_sourceHitting_and_geometric_canonical
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius : ℝ) {d : ℝ}
    (hd : 0 ≤ d) (delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta : ℝ)
    (etaInfinity nmu epsilon failure timeExponent : ℝ)
    (hgood : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent target n r M
          B A W H strictTau covarianceHighRadius covarianceComplementRadius d delta sourceTau
            projectionHighRadius amplitudeRadius residualFloor))
    (hhighFull : ∀ z ∈ initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent
      target n r M B A W H strictTau covarianceHighRadius covarianceComplementRadius d
        delta sourceTau projectionHighRadius amplitudeRadius residualFloor,
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationDirectTaylorH10StrictEnvironmentHigh n r M strictTau z).2‖ ≤
          covarianceHighRadius)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 < delta) (hsourceTau : 0 < sourceTau)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hbeta_lt_one : beta < 1)
    (hetaInfinity : 0 < etaInfinity) (hetaInfinity_lt_kick : etaInfinity < etaKick n r expansion)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hfirstKick : etaKick n r expansion *
      fullEntryCandidateCurvatureCap target n r B A W (etaKick n r expansion) ≤ 1)
    (hbudgetStep : etaInfinity * nmu ≤ 1 / 4)
    (hbudgetLog : 1 / 2 ≤ Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon))
    (hinitialBudget : projectionHighRadius + (delta + sourceTau) * amplitudeRadius ≤
      alpha * residualFloor)
    (htransport :
      alpha * (B + (n : ℝ) * A + target.coefficientSum) +
          2 * fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4) ≤
        beta * (residualFloor -
          fullEntryResidualL2StoppedBallMovementCap n r A W
            (etaKick n r expansion * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
              3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4)))
    (hmargin : 0 ≤ initializationDirectTaylorH10ActualCovarianceMargin
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d)
    (hplScale : nmu ≤ initializationDirectTaylorH10ActualCovarianceHighShellBallPLConstant
      target n r B W covarianceHighRadius covarianceComplementRadius expansion d beta
        (3 * paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 4))
    (hstepMargin : 4 * etaInfinity ^ 2 *
      (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W (etaKick n r expansion)
        (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) *
          fullEntryPostEntryEnergyCap target n B A) ≤
        (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu / 10) ^ 2)
    (hstable : 2 * etaInfinity *
      initializationDirectTaylorH10ActualCovarianceHighShellBallCurvature
        target n r B A W expansion
          (paperStoppedRadius (fullEntryPostEntryEnergyCap target n B A) epsilon nmu) ≤ 1)
    (horizonNontrivial : 1 ≤ (Real.log (n : ℝ)) ^ timeExponent)
    (horizonBudget :
      (2 / (etaInfinity * nmu / 2)) *
          Real.log (2 * fullEntryPostEntryEnergyCap target n B A / epsilon) + (1 : ℝ) + 1 ≤
        (Real.log (n : ℝ)) ^ timeExponent) :
    1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializedMMNNSourceEnergyCapEvent target (etaKick n r expansion) etaInfinity
          (fullEntryPostEntryEnergyCap target n B A) ∩
          (initializedMMNNSourceHittingEvent target (etaKick n r expansion) etaInfinity epsilon
            (logarithmicHorizon n timeExponent) ∩
            initializedMMNNSourcePaperGeometricEvent target (etaKick n r expansion)
              etaInfinity nmu epsilon)) := by
  apply measureReal_directTaylorH10HighShell_sourceHitting_and_geometric_of_energyCap
    target B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius delta
      sourceTau projectionHighRadius amplitudeRadius residualFloor etaInfinity nmu epsilon failure
      timeExponent hgood
  · intro z hz
    exact initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_canonicalHitting
      target hn B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius hd
        delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta etaInfinity
        nmu epsilon hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity
        hetaInfinity_lt_kick hnmu hrate hepsilon hfirstKick hbudgetStep hbudgetLog hinitialBudget
        htransport hmargin hplScale hstepMargin hstable hz (hhighFull z hz)
  · intro z hz t ht hentryAbove
    exact initializationDirectTaylorH10ActualCovarianceHighShellGoodEvent_canonicalExponential
      target hn B A W H strictTau expansion covarianceHighRadius covarianceComplementRadius hd
        delta sourceTau projectionHighRadius amplitudeRadius residualFloor alpha beta etaInfinity
        nmu epsilon hB hA hW hH hdelta hsourceTau halpha hbeta hbeta_lt_one hetaInfinity
        hetaInfinity_lt_kick hnmu hrate hepsilon hfirstKick hbudgetStep hbudgetLog hinitialBudget
        htransport hmargin hplScale hstepMargin hstable hz (hhighFull z hz) hentryAbove ht
  · exact hB
  · exact hA
  · exact hW
  · exact hetaInfinity
  · exact hetaInfinity_lt_kick
  · exact hnmu
  · exact hepsilon
  · exact hfirstKick
  · exact horizonNontrivial
  · exact horizonBudget

end RealTrigPolynomial

end

end MMNNTrain
