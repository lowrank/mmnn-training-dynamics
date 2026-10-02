import MMNNTrain.InitializationPostKickAnalyticCurveNetSafeCoreAnalyticHeadline
import MMNNTrain.InitializationPostKickRefinedPhysicalShellCoreAdapter
import MMNNTrain.InitializationPostKickNormalizedSharpEntryAdapter

/-!
# Analytic headline for the intersected refined safe core

The refined safe-core certificate already charges and contains the derivative
event.  The headline adapter below therefore intersects its good event only
with the sharp-entry event; the refined shell is not charged a second time.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A certificate whose good event is already `core ∩ refined` needs only the
sharp-entry intersection to reach the energy-two headline. -/
theorem measureReal_headline_lower_of_intersectedCoreCertificate_sharpEntry
    {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity nmu epsilon : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    (core refined sharpEntry : Set (InitializationCoordinate n r → ℝ))
    (coreFailure refinedFailure sharpFailure : ℝ)
    (hcertificateGood : certificate.good = core ∩ refined)
    (hcore : 1 - coreFailure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real core)
    (hrefinedTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real refinedᶜ ≤ refinedFailure)
    (hsharpTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real sharpEntryᶜ ≤ sharpFailure)
    (hsharp : ∀ z ∈ sharpEntry,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ 2)
    (sourceHorizon : ℕ)
    (hhorizon : paperHorizon 2 epsilon (etaInfinity * nmu / 2) + 1 ≤ sourceHorizon) :
    1 - (coreFailure + refinedFailure + sharpFailure) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializedMMNNHeadlineEnergyCapEvent target etaKick etaInfinity 2 ∩
          (initializedMMNNHeadlineHittingEvent target etaKick etaInfinity epsilon sourceHorizon ∩
            initializedMMNNHeadlineGeometricEvent
              target etaKick etaInfinity nmu epsilon)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hrefined := measureReal_inter_compl_lower_of_measure_le
    μ core refinedᶜ hcore hrefinedTail
  have hrefined' : 1 - (coreFailure + refinedFailure) ≤ μ.real (core ∩ refined) := by
    simpa only [compl_compl, sub_sub] using hrefined
  have hjoint := measureReal_inter_compl_lower_of_measure_le
    μ (core ∩ refined) sharpEntryᶜ hrefined' hsharpTail
  have hjoint' : 1 - (coreFailure + refinedFailure + sharpFailure) ≤
      μ.real ((core ∩ refined) ∩ sharpEntry) := by
    simpa only [compl_compl, sub_sub] using hjoint
  exact hjoint'.trans (measureReal_mono (by
    intro z hz
    have hzGood : z ∈ certificate.good := by
      rw [hcertificateGood]
      exact hz.1
    have hentry := hsharp z hz.2
    have hrate : 0 < etaInfinity * nmu / 2 := by
      exact div_pos (mul_pos certificate.etaInfinity_pos certificate.nmu_pos) (by norm_num)
    have hpaper : initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
        paperHorizon 2 epsilon (etaInfinity * nmu / 2) := by
      unfold initializedMMNNPaperHorizon
      exact paperHorizon_mono_of_nonneg_of_le
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryLossTrace_nonneg 0)
        hentry certificate.epsilon_pos hrate
    have hhitting : HitsBy
        (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
        (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) := by
      simpa only [initializedMMNNPaperHorizon] using
        initializedMMNNPostEntry_captureBy_paperHorizon_of_local_stoppedRegion_and_entry
          target etaKick etaInfinity nmu epsilon z (certificate.energy z)
          (certificate.radius z) certificate.etaInfinity_pos
          certificate.etaInfinity_lt_kick certificate.nmu_pos certificate.rate_le_one
          certificate.epsilon_pos (certificate.entry_upper z hzGood)
          (certificate.radius_nonneg z hzGood) (certificate.radius_budget z hzGood)
          (certificate.entry z hzGood) (certificate.half_descent z hzGood)
          (certificate.pl_succ z hzGood)
    refine ⟨?_, ?_, ?_⟩
    · change (initializedPopulationGradientRun target etaKick etaInfinity z).lossTrace 1 ≤ 2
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
        certificate.exponential_bound target etaKick etaInfinity nmu epsilon hzGood
          hentryAbove hprefix) (measure_ne_top _ _))

/-- Eventual logarithmic-rank headline wrapper for a refined safe-core
certificate.  Its equality premise matches the good event built by
`initializedMMNNStoppedRegionCertificate_of_analyticCurveNetRefinedSafeCore`,
so the refined failure appears exactly once in the displayed ledger. -/
theorem exists_pos_eventually_measureReal_refinedSafeCoreHeadline_lower_of_analyticCore
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {rankExponent : ℝ} (hrankExponent : 2 ≤ rankExponent)
    (B A W H expansion step sourceRadius : ℝ)
    (determinantFloor covarianceRadius biasCap envelopeRadius amplitudeCap radius : ℝ)
    (energyExponent scoreExponent shellExponent : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hsourceRadius : 0 < sourceRadius)
    (hdeterminantFloor : 0 < determinantFloor)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
    (hamplitudeCap : 0 < amplitudeCap) (hradius : 0 < radius)
    (hshellExponent : 0 < shellExponent) :
    ∃ determinantScale shellSigma : ℝ,
      0 < determinantScale ∧ 0 < shellSigma ∧
      shellSigma ^ 2 ≤ (determinantScale / 2500) ^ 5 / 1875 ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank rankExponent n
        let coreFailure := target.initializationAnalyticSafeCoreFailureCharge
          n K M N₀ Dnet rankExponent B A W H determinantFloor covarianceRadius biasCap
            envelopeRadius amplitudeCap radius energyExponent scoreExponent shellExponent
              shellSigma sourceRadius
        ∀ (etaInfinity nmu epsilon fieldFailure refinedFailure nodeBound energyBound
            kickBound : ℝ) (refinedN sourceHorizon : ℕ)
          (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
            target (etaKick n r expansion) etaInfinity nmu epsilon),
          certificate.good =
              target.initializationAnalyticSafeCoreEvent
                n K M N₀ Dnet rankExponent B A W H expansion step scoreExponent
                  shellExponent shellSigma sourceRadius ∩
              initializationPostFirstKickRefinedSecondDerivativeGoodEvent
                n r refinedN target expansion nodeBound energyBound kickBound →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
              (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
                target n r (etaKick n r expansion) (3 / 4)) ≤ fieldFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
              (initializationPostFirstKickRefinedSecondDerivativeGoodEvent
                n r refinedN target expansion nodeBound energyBound kickBound)ᶜ ≤ refinedFailure →
          B ≤ 1 / 8 →
          populationNormSq target.eval = 1 →
          |etaKick n r expansion| * ((n : ℝ) + 1) *
              (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 8 →
          paperHorizon 2 epsilon (etaInfinity * nmu / 2) + 1 ≤ sourceHorizon →
          1 - (coreFailure + refinedFailure +
              (fullEntryGaussianFailureBudget n r B A W H + fieldFailure)) ≤
            (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).real
              (initializedMMNNHeadlineEnergyCapEvent target
                  (etaKick n r expansion) etaInfinity 2 ∩
                (initializedMMNNHeadlineHittingEvent target
                    (etaKick n r expansion) etaInfinity epsilon sourceHorizon ∩
                  initializedMMNNHeadlineGeometricEvent target
                    (etaKick n r expansion) etaInfinity nmu epsilon)) := by
  let curveRadius : ℕ → ℝ := fun n ↦
    let r := logarithmicHiddenRank rankExponent n
    initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B A W H target expansion
  obtain ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma,
      hshellSigmaSq, hcore⟩ :=
    target.exists_pos_eventually_measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower_of_generalWidthScore
      K M N₀ Dnet hrankExponent B A W H step sourceRadius curveRadius determinantFloor
        covarianceRadius biasCap envelopeRadius amplitudeCap radius energyExponent scoreExponent
        shellExponent hB hA hW hH hsourceRadius hdeterminantFloor hcovarianceRadius hbiasCap
        henvelopeRadius hamplitudeCap hradius hshellExponent
  refine ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma,
    hshellSigmaSq, ?_⟩
  filter_upwards [eventually_gt_atTop 1, hcore] with n hn hcore
  dsimp only
  intro etaInfinity nmu epsilon fieldFailure refinedFailure nodeBound energyBound kickBound
    refinedN sourceHorizon certificate hcertificateGood hfieldTail hrefinedTail
    hBsharp hpopulationNorm hcorrections hhorizon
  let r := logarithmicHiddenRank rankExponent n
  let core := target.initializationAnalyticSafeCoreEvent
    n K M N₀ Dnet rankExponent B A W H expansion step scoreExponent shellExponent
      shellSigma sourceRadius
  let refined := initializationPostFirstKickRefinedSecondDerivativeGoodEvent
    n r refinedN target expansion nodeBound energyBound kickBound
  let sharpEntry := initializationPostKickSharpEntryEnergyGoodEvent
    target n r B A W H (etaKick n r expansion)
  have hcore' : 1 - target.initializationAnalyticSafeCoreFailureCharge
      n K M N₀ Dnet rankExponent B A W H determinantFloor covarianceRadius biasCap
        envelopeRadius amplitudeCap radius energyExponent scoreExponent shellExponent
          shellSigma sourceRadius ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real core := by
    simpa only [initializationAnalyticSafeCoreFailureCharge,
      initializationAnalyticSafeCoreEvent, curveRadius, core, r] using hcore
  have hsharpTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real sharpEntryᶜ ≤
        fullEntryGaussianFailureBudget n r B A W H + fieldFailure := by
    simpa only [sharpEntry, r] using
      measureReal_initializationPostKickSharpEntryEnergyGoodEvent_compl_le
        target B A W H (etaKick n r expansion) fieldFailure hB hA hW hH.le hfieldTail
  apply target.measureReal_headline_lower_of_intersectedCoreCertificate_sharpEntry
    (etaKick n r expansion) etaInfinity nmu epsilon certificate core refined sharpEntry
      (target.initializationAnalyticSafeCoreFailureCharge
        n K M N₀ Dnet rankExponent B A W H determinantFloor covarianceRadius biasCap
          envelopeRadius amplitudeCap radius energyExponent scoreExponent shellExponent
            shellSigma sourceRadius)
      refinedFailure (fullEntryGaussianFailureBudget n r B A W H + fieldFailure)
      (by simpa only [core, refined, r] using hcertificateGood) hcore'
      (by simpa only [refined, r] using hrefinedTail) hsharpTail
      (by
        intro z hz
        exact initializedMMNNPostEntryLoss_zero_le_two_of_mem_sharpEntryEnergyGoodEvent_normalized
          target (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) B A W H (etaKick n r expansion)
            etaInfinity hBsharp
            (target.norm_evalL2_eq_one_of_populationNormSq_eq_one hpopulationNorm).le
            hcorrections (by simpa only [sharpEntry] using hz))
      sourceHorizon hhorizon

end RealTrigPolynomial

end

end MMNNTrain
