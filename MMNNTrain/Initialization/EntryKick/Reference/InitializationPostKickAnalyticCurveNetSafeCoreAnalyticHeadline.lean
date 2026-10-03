import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetCoreGeneralWidthScoreProbability
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetCoreChordJetProbability
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickSharpEntryEnergyConditionalTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickRefinedPhysicalShellTailReduction
import MMNNTrain.Initialization.Trajectory.InitializationStoppedRegionHeadlineAssembly
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickNormalizedSharpEntryAdapter

/-!
# Analytic core probability in the safe-core headline ledger

This adapter spends the unconditional logarithmic-rank core charge before
intersecting the sharp entry-energy and refined physical-shell events.  Thus
the score and residual-shell probabilities no longer occur as premises;
the initialized-field and refined-shell tails remain explicit.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- The real-valued localized strict-reference charge for the sharp initialized
field.  The three named scalar failures are respectively the environment-shell
complement, strict-high field, and actual/reference comparison-error tails. -/
def initializationLocalizedStrictReferenceFieldFailureCharge
    (environmentShellFailure strictHighFieldFailure comparisonErrorFailure
      c threshold mu : ℝ) : ℝ :=
  environmentShellFailure + strictHighFieldFailure + comparisonErrorFailure +
    Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹)

/-- The environment-localized conditional Gaussian estimate gives the global
sharp initialized-field tail once the environment-shell complement is charged.
Only the strict-high and comparison-error scalar tails remain as component
inputs; the frozen-reference component is discharged by the Gaussian bound. -/
theorem
    measureReal_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_localizedStrictReference
    {n r M : ℕ} (target : RealTrigPolynomial) {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (hn : n ≠ 0)
    (highRadius errorRadius referenceRadius threshold c covarianceBound : ℝ)
    (hreferenceRadius : 0 ≤ referenceRadius) (hc : 0 ≤ c)
    (hcomponentBudget : highRadius + referenceRadius + errorRadius ≤ 3 / 4)
    (environmentShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (henvironmentShell : MeasurableSet environmentShell)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentShell →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound)
    (hhalf : c * (covarianceBound / mu) / 3 ≤ 1 / 8)
    (hnormBudget : (covarianceBound + mu) * threshold ≤ referenceRadius ^ 2)
    (environmentShellFailure strictHighFieldFailure comparisonErrorFailure : ℝ)
    (henvironmentShellFailure : 0 ≤ environmentShellFailure)
    (hstrictHighFieldFailure : 0 ≤ strictHighFieldFailure)
    (hcomparisonErrorFailure : 0 ≤ comparisonErrorFailure)
    (henvironmentShellTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∉
          environmentShell} ≤ ENNReal.ofReal environmentShellFailure)
    (hstrictHighFieldTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ({z | highRadius <
          ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖} ∩
          {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
            environmentShell}) ≤ ENNReal.ofReal strictHighFieldFailure)
    (hcomparisonErrorTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ({z | errorRadius <
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ∩
          {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
            environmentShell}) ≤ ENNReal.ofReal comparisonErrorFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
        target n r eta (3 / 4)) ≤
      initializationLocalizedStrictReferenceFieldFailureCharge
        environmentShellFailure strictHighFieldFailure comparisonErrorFailure c threshold mu := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let fieldTail := initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
    target n r eta (3 / 4)
  let environmentEvent := {z : InitializationCoordinate n r → ℝ |
    initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ environmentShell}
  have hlocalized :=
    measure_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_inter_environmentHigh_le_components
      condition hreference hn highRadius errorRadius referenceRadius threshold c covarianceBound
        hreferenceRadius hc hcomponentBudget environmentShell henvironmentShell hcovariance hhalf
        hnormBudget (ENNReal.ofReal strictHighFieldFailure)
          (ENNReal.ofReal comparisonErrorFailure) hstrictHighFieldTail hcomparisonErrorTail
  have hsubset : fieldTail ⊆ (fieldTail ∩ environmentEvent) ∪
      {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∉
        environmentShell} := by
    intro z hz
    by_cases hzenvironment : z ∈ environmentEvent
    · exact Or.inl ⟨hz, hzenvironment⟩
    · exact Or.inr hzenvironment
  have htotalNonneg : 0 ≤ environmentShellFailure + strictHighFieldFailure +
      comparisonErrorFailure +
        Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹) :=
    add_nonneg
      (add_nonneg (add_nonneg henvironmentShellFailure hstrictHighFieldFailure)
        hcomparisonErrorFailure)
      (Real.exp_pos _).le
  have hENN : μ fieldTail ≤ ENNReal.ofReal
      (environmentShellFailure + strictHighFieldFailure + comparisonErrorFailure +
        Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹)) := by
    calc
      μ fieldTail ≤ μ ((fieldTail ∩ environmentEvent) ∪
          {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∉
            environmentShell}) := measure_mono hsubset
      _ ≤ μ (fieldTail ∩ environmentEvent) +
          μ {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∉
            environmentShell} := measure_union_le _ _
      _ ≤ (ENNReal.ofReal strictHighFieldFailure + ENNReal.ofReal comparisonErrorFailure +
          ENNReal.ofReal
            (Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹))) +
          ENNReal.ofReal environmentShellFailure :=
        add_le_add hlocalized henvironmentShellTail
      _ = ENNReal.ofReal
          (environmentShellFailure + strictHighFieldFailure + comparisonErrorFailure +
            Real.exp (-(c * threshold / 2) + (4 / 21 : ℝ) * c * mu⁻¹)) := by
        rw [← ENNReal.ofReal_add hstrictHighFieldFailure hcomparisonErrorFailure,
          ← ENNReal.ofReal_add
            (add_nonneg hstrictHighFieldFailure hcomparisonErrorFailure) (Real.exp_pos _).le,
          add_comm, ← ENNReal.ofReal_add henvironmentShellFailure
            (add_nonneg (add_nonneg hstrictHighFieldFailure hcomparisonErrorFailure)
              (Real.exp_pos _).le)]
        congr 1
        ring
  change (μ fieldTail).toReal ≤ _
  simpa only [initializationLocalizedStrictReferenceFieldFailureCharge,
    ENNReal.toReal_ofReal htotalNonneg] using
      (ENNReal.toReal_le_toReal (measure_ne_top μ fieldTail) ENNReal.ofReal_ne_top).2 hENN

/-- The unconditional analytic-core charge used by the safe-core headline
adapter at the manuscript degree, grid, and logarithmic-rank schedules. -/
def initializationAnalyticSafeCoreFailureCharge
    (target : RealTrigPolynomial) (n K M N₀ Dnet : ℕ) (rankExponent : ℝ)
    (B A W H determinantFloor covarianceRadius biasCap envelopeRadius
      amplitudeCap radius energyExponent scoreExponent shellExponent shellSigma
      sourceRadius : ℝ) : ℝ :=
  let r := logarithmicHiddenRank rankExponent n
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let N := n - 1
  let q := logarithmicTailTolerance n shellExponent
  let scoreCharge := target.initializationGeneralWidthLogarithmicRankScoreCharge
    n M rankExponent B A W H determinantFloor covarianceRadius biasCap envelopeRadius
      amplitudeCap radius energyExponent scoreExponent
  fullEntryGaussianFailureBudget n r B A W H +
    postKickAnalyticCurveNetFailureBudget n r d L N 1 + scoreCharge.toReal +
    (fullEntryGaussianFailureBudget n r B A W H + 2 * q) +
    (1 / 3 : ℝ) / sourceRadius ^ 2

/-- Safe-core failure charge when the score-small event is paid by the
scheduled chord-jet tail at radius `logarithmicTailTolerance n (D + 4)`.
The two full-entry charges have distinct roles: entry into the common score
event, and the residual-shell ledger. -/
def initializationChordJetAnalyticSafeCoreFailureCharge
    (_target : RealTrigPolynomial) (n K M N₀ Dnet : ℕ) (rankExponent D : ℝ)
    (B A W H shellExponent sourceRadius : ℝ) : ℝ :=
  let r := logarithmicHiddenRank rankExponent n
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let N := n - 1
  let q := logarithmicTailTolerance n shellExponent
  fullEntryGaussianFailureBudget n r B A W H +
    postKickAnalyticCurveNetFailureBudget n r d L N 1 +
    9 * logarithmicTailTolerance n D +
    (fullEntryGaussianFailureBudget n r B A W H + 2 * q) +
    (1 / 3 : ℝ) / sourceRadius ^ 2

/-- The literal analytic core underlying the safe stopped-region certificate
at the schedules used by `initializationAnalyticSafeCoreFailureCharge`. -/
def initializationAnalyticSafeCoreEvent
    (target : RealTrigPolynomial) (n K M N₀ Dnet : ℕ) (rankExponent : ℝ)
    (B A W H expansion step scoreExponent shellExponent shellSigma sourceRadius : ℝ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank rankExponent n) → ℝ) :=
  let r := logarithmicHiddenRank rankExponent n
  let d := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let N := n - 1
  let scoreRadius := logarithmicTailTolerance n scoreExponent
  let q := logarithmicTailTolerance n shellExponent
  let residualFloor := initializationResidualFloorSharedQuantile shellSigma q
  target.initializationPostKickAnalyticCurveNetCoreGoodEvent
    n r d L N B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion) step 1 scoreRadius residualFloor sourceRadius

/-- A real-valued probability ledger for a safe-core certificate intersected
with the sharp entry event and the refined physical shell. -/
theorem measureReal_headline_lower_of_core_sharpEntry_refinedShell
    {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity nmu epsilon : ℝ)
    (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
      target etaKick etaInfinity nmu epsilon)
    (core sharpEntry refinedShell : Set (InitializationCoordinate n r → ℝ))
    (coreFailure sharpFailure refinedFailure : ℝ)
    (hcertificateGood : certificate.good = core)
    (hcore : 1 - coreFailure ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real core)
    (hsharpTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real sharpEntryᶜ ≤ sharpFailure)
    (hrefinedTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real refinedShellᶜ ≤ refinedFailure)
    (hsharp : ∀ z ∈ sharpEntry,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ 2)
    (sourceHorizon : ℕ)
    (hhorizon : paperHorizon 2 epsilon (etaInfinity * nmu / 2) + 1 ≤ sourceHorizon) :
    1 - (coreFailure + sharpFailure + refinedFailure) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializedMMNNHeadlineEnergyCapEvent target etaKick etaInfinity 2 ∩
          (initializedMMNNHeadlineHittingEvent target etaKick etaInfinity epsilon sourceHorizon ∩
            initializedMMNNHeadlineGeometricEvent
              target etaKick etaInfinity nmu epsilon)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hcoreSharp := measureReal_inter_compl_lower_of_measure_le
    μ core sharpEntryᶜ hcore hsharpTail
  have hcoreSharp' : 1 - (coreFailure + sharpFailure) ≤ μ.real (core ∩ sharpEntry) := by
    simpa only [compl_compl, sub_sub] using hcoreSharp
  have hjoint := measureReal_inter_compl_lower_of_measure_le
    μ (core ∩ sharpEntry) refinedShellᶜ hcoreSharp' hrefinedTail
  have hjoint' : 1 - (coreFailure + sharpFailure + refinedFailure) ≤
      μ.real ((core ∩ sharpEntry) ∩ refinedShell) := by
    simpa only [compl_compl, sub_sub] using hjoint
  exact hjoint'.trans (measureReal_mono (by
    intro z hz
    have hzGood : z ∈ certificate.good := by
      rw [hcertificateGood]
      exact hz.1.1
    have hentry := hsharp z hz.1.2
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

/-- At logarithmic rank, the unconditional analytic core can be intersected
with the literal sharp-entry and refined-shell events and fed directly to a
safe-core stopped-region certificate.  The only remaining probability
premises are the initialized-amplitude field tail and refined-shell tail. -/
theorem
    exists_pos_eventually_measureReal_safeCoreHeadline_lower_of_analyticCore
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
          certificate.good = target.initializationAnalyticSafeCoreEvent
            n K M N₀ Dnet rankExponent B A W H expansion step scoreExponent shellExponent
              shellSigma sourceRadius →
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
          1 - (coreFailure +
              (fullEntryGaussianFailureBudget n r B A W H + fieldFailure) +
              refinedFailure) ≤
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
  let sharpEntry := initializationPostKickSharpEntryEnergyGoodEvent
    target n r B A W H (etaKick n r expansion)
  let refinedShell := initializationPostFirstKickRefinedSecondDerivativeGoodEvent
    n r refinedN target expansion nodeBound energyBound kickBound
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
  apply target.measureReal_headline_lower_of_core_sharpEntry_refinedShell
    (etaKick n r expansion) etaInfinity nmu epsilon certificate core sharpEntry refinedShell
      (target.initializationAnalyticSafeCoreFailureCharge
        n K M N₀ Dnet rankExponent B A W H determinantFloor covarianceRadius biasCap
          envelopeRadius amplitudeCap radius energyExponent scoreExponent shellExponent
            shellSigma sourceRadius)
      (fullEntryGaussianFailureBudget n r B A W H + fieldFailure) refinedFailure
      (by simpa only [core, r] using hcertificateGood) hcore' hsharpTail
      (by simpa only [refinedShell, r] using hrefinedTail) (by
        intro z hz
        exact initializedMMNNPostEntryLoss_zero_le_two_of_mem_sharpEntryEnergyGoodEvent_normalized
          target (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) B A W H (etaKick n r expansion)
            etaInfinity hBsharp
            (target.norm_evalL2_eq_one_of_populationNormSq_eq_one hpopulationNorm).le
            hcorrections (by simpa only [sharpEntry] using hz))
      sourceHorizon hhorizon

/-- Manuscript-facing safe-core headline using the unconditional chord-jet
exact-score tail and the existing five-row determinant residual-shell tail.
Unlike the selected-mean route above, this route needs no covariance,
small-ball, or finite-net calibration parameters.  Its score radius is fixed
to the aligned inverse-log schedule `D + 4`. -/
theorem
    exists_pos_eventually_measureReal_safeCoreHeadline_lower_of_chordJetScore
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {rankExponent D : ℝ} (hrankExponent : 2 ≤ rankExponent) (hD : 0 < D)
    (B A W H expansion step sourceRadius shellExponent : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hsourceRadius : 0 < sourceRadius) (hshellExponent : 0 < shellExponent) :
    ∃ determinantScale shellSigma : ℝ,
      0 < determinantScale ∧ 0 < shellSigma ∧
      shellSigma ^ 2 ≤ (determinantScale / 2500) ^ 5 / 1875 ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank rankExponent n
        let coreFailure := target.initializationChordJetAnalyticSafeCoreFailureCharge
          n K M N₀ Dnet rankExponent D B A W H shellExponent sourceRadius
        ∀ (etaInfinity nmu epsilon fieldFailure refinedFailure nodeBound energyBound
            kickBound : ℝ) (refinedN sourceHorizon : ℕ)
          (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
            target (etaKick n r expansion) etaInfinity nmu epsilon),
          certificate.good = target.initializationAnalyticSafeCoreEvent
            n K M N₀ Dnet rankExponent B A W H expansion step (D + 4) shellExponent
              shellSigma sourceRadius →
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
          1 - (coreFailure +
              (fullEntryGaussianFailureBudget n r B A W H + fieldFailure) +
              refinedFailure) ≤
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
  obtain ⟨determinantScale, hdeterminantScale, hrow⟩ :=
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_lt_logarithmicRank
      hrankExponent hshellExponent.le
  let determinantShellFloor : ℝ := (determinantScale / 2500) ^ 5
  let shellSigma : ℝ := Real.sqrt (determinantShellFloor / 1875) / 2
  have hdeterminantShellFloor : 0 < determinantShellFloor := by
    dsimp only [determinantShellFloor]
    positivity
  have hshellSigma : 0 < shellSigma := by
    dsimp only [shellSigma]
    positivity
  have hshellSigmaSq : shellSigma ^ 2 ≤ determinantShellFloor / 1875 := by
    have hnonneg : 0 ≤ determinantShellFloor / 1875 := by positivity
    have hsqrt : (Real.sqrt (determinantShellFloor / 1875)) ^ 2 =
        determinantShellFloor / 1875 := Real.sq_sqrt hnonneg
    dsimp only [shellSigma]
    nlinarith
  have hresidual :=
    target.eventually_measureReal_compl_initializationFullEntryResidualL2LowerShellEvent_le_logarithmicRank_of_rowGramDetTail
      (show 0 < shellExponent by exact hshellExponent) B A W H determinantScale shellSigma
      hB hA hW hH.le hdeterminantScale hshellSigma
      (by simpa only [determinantShellFloor] using hshellSigmaSq) hrow
  let shellFailure : ℕ → ℝ := fun n ↦
    fullEntryGaussianFailureBudget n (logarithmicHiddenRank rankExponent n) B A W H +
      2 * logarithmicTailTolerance n shellExponent
  have hcore :=
    target.eventually_measureReal_initializationPostKickAnalyticCurveNetCoreGoodEvent_lower_of_chordJetScore
      K M N₀ Dnet hrankExponent hD B A W H step sourceRadius curveRadius shellSigma
      shellExponent shellFailure hB hA hW hH hsourceRadius (by
        simpa only [shellFailure] using hresidual)
  refine ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma, ?_, ?_⟩
  · simpa only [determinantShellFloor] using hshellSigmaSq
  filter_upwards [eventually_gt_atTop 1, hcore] with n hn hcore
  dsimp only
  intro etaInfinity nmu epsilon fieldFailure refinedFailure nodeBound energyBound kickBound
    refinedN sourceHorizon certificate hcertificateGood hfieldTail hrefinedTail
    hBsharp hpopulationNorm hcorrections hhorizon
  let r := logarithmicHiddenRank rankExponent n
  let core := target.initializationAnalyticSafeCoreEvent
    n K M N₀ Dnet rankExponent B A W H expansion step (D + 4) shellExponent
      shellSigma sourceRadius
  let sharpEntry := initializationPostKickSharpEntryEnergyGoodEvent
    target n r B A W H (etaKick n r expansion)
  let refinedShell := initializationPostFirstKickRefinedSecondDerivativeGoodEvent
    n r refinedN target expansion nodeBound energyBound kickBound
  have hcore' :
      1 - target.initializationChordJetAnalyticSafeCoreFailureCharge
        n K M N₀ Dnet rankExponent D B A W H shellExponent sourceRadius ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real core := by
    simpa only [initializationChordJetAnalyticSafeCoreFailureCharge,
      initializationAnalyticSafeCoreEvent, curveRadius, shellFailure, core, r] using hcore
  have hsharpTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real sharpEntryᶜ ≤
        fullEntryGaussianFailureBudget n r B A W H + fieldFailure := by
    simpa only [sharpEntry, r] using
      measureReal_initializationPostKickSharpEntryEnergyGoodEvent_compl_le
        target B A W H (etaKick n r expansion) fieldFailure hB hA hW hH.le hfieldTail
  apply target.measureReal_headline_lower_of_core_sharpEntry_refinedShell
    (etaKick n r expansion) etaInfinity nmu epsilon certificate core sharpEntry refinedShell
      (target.initializationChordJetAnalyticSafeCoreFailureCharge
        n K M N₀ Dnet rankExponent D B A W H shellExponent sourceRadius)
      (fullEntryGaussianFailureBudget n r B A W H + fieldFailure) refinedFailure
      (by simpa only [core, r] using hcertificateGood) hcore' hsharpTail
      (by simpa only [refinedShell, r] using hrefinedTail) (by
        intro z hz
        exact initializedMMNNPostEntryLoss_zero_le_two_of_mem_sharpEntryEnergyGoodEvent_normalized
          target (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) B A W H (etaKick n r expansion)
            etaInfinity hBsharp
            (target.norm_evalL2_eq_one_of_populationNormSq_eq_one hpopulationNorm).le
            hcorrections (by simpa only [sharpEntry] using hz))
      sourceHorizon hhorizon

/-- The complement of the refined derivative shell has the same real measure
as the union of the explicit mesh and kick-correction failures, up to the
almost-sure frequency support event.  This gives the complement tail directly;
it does not infer it from a lower bound without measurability. -/
private theorem eventually_measureReal_compl_refinedSecondDerivativeGoodEvent_le_manuscriptSchedule
    (target : RealTrigPolynomial) (expansion : ℝ)
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      let T := fullEntryGaussianTrainableThreshold n r δ
      let O := fullEntryGaussianOuterThreshold n r δ
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold n r 1 2 δ
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
      let kickBound :=
        initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
          n r T T O target expansion
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickRefinedSecondDerivativeGoodEvent
          n r n target expansion nodeBound energyBound kickBound)ᶜ ≤ 2 * δ := by
  exact
    eventually_measureReal_refinedSecondDerivativeGoodEvent_compl_le_scheduled
      target expansion hR hD

/-- Chord-jet safe-core headline with the arbitrary refined-shell threshold
and complement-tail premises replaced by the explicit manuscript schedule.
The refined-shell charge is derived from its mesh and exact kick-correction
tails; the score and row-Gram residual-shell route is unchanged. -/
theorem
    exists_pos_eventually_measureReal_safeCoreHeadline_lower_of_chordJetScore_and_manuscriptRefinedShell
    (target : RealTrigPolynomial) (K M N₀ Dnet : ℕ)
    {rankExponent D : ℝ} (hrankExponent : 2 ≤ rankExponent) (hD : 0 < D)
    (B A W H expansion step sourceRadius shellExponent : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hsourceRadius : 0 < sourceRadius) (hshellExponent : 0 < shellExponent) :
    ∃ determinantScale shellSigma : ℝ,
      0 < determinantScale ∧ 0 < shellSigma ∧
      shellSigma ^ 2 ≤ (determinantScale / 2500) ^ 5 / 1875 ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank rankExponent n
        let δ := logarithmicTailTolerance n D
        let coreFailure := target.initializationChordJetAnalyticSafeCoreFailureCharge
          n K M N₀ Dnet rankExponent D B A W H shellExponent sourceRadius
        ∀ (etaInfinity nmu epsilon fieldFailure : ℝ) (sourceHorizon : ℕ)
          (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
            target (etaKick n r expansion) etaInfinity nmu epsilon),
          certificate.good = target.initializationAnalyticSafeCoreEvent
            n K M N₀ Dnet rankExponent B A W H expansion step (D + 4) shellExponent
              shellSigma sourceRadius →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
              (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
                target n r (etaKick n r expansion) (3 / 4)) ≤ fieldFailure →
          B ≤ 1 / 8 →
          populationNormSq target.eval = 1 →
          |etaKick n r expansion| * ((n : ℝ) + 1) *
              (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 8 →
          paperHorizon 2 epsilon (etaInfinity * nmu / 2) + 1 ≤ sourceHorizon →
          1 - (coreFailure +
              (fullEntryGaussianFailureBudget n r B A W H + fieldFailure) +
              2 * δ) ≤
            (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).real
              (initializedMMNNHeadlineEnergyCapEvent target
                  (etaKick n r expansion) etaInfinity 2 ∩
                (initializedMMNNHeadlineHittingEvent target
                    (etaKick n r expansion) etaInfinity epsilon sourceHorizon ∩
                  initializedMMNNHeadlineGeometricEvent target
                    (etaKick n r expansion) etaInfinity nmu epsilon)) := by
  have hR : 0 < rankExponent := lt_of_lt_of_le (by norm_num) hrankExponent
  obtain ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma,
      hshellSigmaSq, hheadline⟩ :=
    target.exists_pos_eventually_measureReal_safeCoreHeadline_lower_of_chordJetScore
      K M N₀ Dnet hrankExponent hD B A W H expansion step sourceRadius shellExponent
      hB hA hW hH hsourceRadius hshellExponent
  have hrefinedTail :=
    eventually_measureReal_compl_refinedSecondDerivativeGoodEvent_le_manuscriptSchedule
      target expansion hR hD
  refine ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma, hshellSigmaSq, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 1, hheadline, hrefinedTail] with
      n hn hheadline hrefinedTail
  dsimp only
  intro etaInfinity nmu epsilon fieldFailure sourceHorizon certificate
    hcertificateGood hfieldTail hBsharp hpopulationNorm hcorrections hhorizon
  let r := logarithmicHiddenRank rankExponent n
  let δ := logarithmicTailTolerance n D
  let T := fullEntryGaussianTrainableThreshold n r δ
  let O := fullEntryGaussianOuterThreshold n r δ
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold n r 1 2 δ
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
  let kickBound :=
    initializationPostFirstKickPhysicalSecondDerivativeCorrectionFullEntryCap
      n r T T O target expansion
  have hrefinedTail' :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickRefinedSecondDerivativeGoodEvent
          n r n target expansion nodeBound energyBound kickBound)ᶜ ≤ 2 * δ := by
    simpa only [r, δ, T, O, nodeBound, energyBound, kickBound] using hrefinedTail
  exact hheadline etaInfinity nmu epsilon fieldFailure (2 * δ) nodeBound energyBound
    kickBound n sourceHorizon certificate hcertificateGood hfieldTail hrefinedTail'
    hBsharp hpopulationNorm hcorrections hhorizon

/-- Manuscript-aligned analytic safe-core headline with the initialized-field
tail discharged by the localized strict-reference Gaussian ledger.  The only
remaining scalar component tails are the strict-high field and the
actual/reference comparison error; the environment-shell complement and the
refined physical shell retain their own explicit charges. -/
theorem
    exists_pos_eventually_measureReal_safeCoreHeadline_lower_of_analyticCore_and_localizedStrictReference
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
        ∀ (etaInfinity nmu epsilon refinedFailure nodeBound energyBound kickBound : ℝ)
          (refinedN sourceHorizon strictM : ℕ) (strictTau strictMu : ℝ)
          (hstrictMu : 0 < strictMu)
          (strictShell : Set (InitializationCoordinate n r → ℝ))
          (strictDimensionBound strictCovarianceError : ℝ)
          (condition : InitializationPostFirstKickStrictReferenceCondition
            target (etaKick n r expansion) strictM strictTau strictMu hstrictMu strictShell
              strictDimensionBound strictCovarianceError)
          (highRadius errorRadius referenceRadius threshold c strictCovarianceBound : ℝ)
          (environmentShell : Set
            (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
          (environmentShellFailure strictHighFieldFailure comparisonErrorFailure : ℝ)
          (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
            target (etaKick n r expansion) etaInfinity nmu epsilon),
          certificate.good = target.initializationAnalyticSafeCoreEvent
            n K M N₀ Dnet rankExponent B A W H expansion step scoreExponent shellExponent
              shellSigma sourceRadius →
          condition.referenceFeatureMap =
            initializationPostFirstKickStrictReferenceCandidateFeatureMap
              target (etaKick n r expansion) →
          0 ≤ referenceRadius →
          0 ≤ c →
          highRadius + referenceRadius + errorRadius ≤ 3 / 4 →
          MeasurableSet environmentShell →
          (∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
            (e, high) ∈ environmentShell →
            ‖finiteSourceFeatureCovariance
              (initializationPostFirstKickStrictReferenceCandidateFeatureMap
                target (etaKick n r expansion) e high)‖ ≤ strictCovarianceBound) →
          c * (strictCovarianceBound / strictMu) / 3 ≤ 1 / 8 →
          (strictCovarianceBound + strictMu) * threshold ≤ referenceRadius ^ 2 →
          0 ≤ environmentShellFailure →
          0 ≤ strictHighFieldFailure →
          0 ≤ comparisonErrorFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              {z | initializationActualStrictEnvironmentHigh
                (n := n) (r := r) strictM strictTau z ∉ environmentShell} ≤
            ENNReal.ofReal environmentShellFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              ({z | highRadius <
                ‖initializationPostFirstKickOutputStrictHighField target
                  (M := strictM) (etaKick n r expansion) strictTau z‖} ∩
                {z | initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) strictM strictTau z ∈ environmentShell}) ≤
            ENNReal.ofReal strictHighFieldFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              ({z | errorRadius <
                ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ∩
                {z | initializationActualStrictEnvironmentHigh
                  (n := n) (r := r) strictM strictTau z ∈ environmentShell}) ≤
            ENNReal.ofReal comparisonErrorFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
              (initializationPostFirstKickRefinedSecondDerivativeGoodEvent
                n r refinedN target expansion nodeBound energyBound kickBound)ᶜ ≤ refinedFailure →
          B ≤ 1 / 8 →
          populationNormSq target.eval = 1 →
          |etaKick n r expansion| * ((n : ℝ) + 1) *
              (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 8 →
          paperHorizon 2 epsilon (etaInfinity * nmu / 2) + 1 ≤ sourceHorizon →
          1 - (coreFailure +
              (fullEntryGaussianFailureBudget n r B A W H +
                initializationLocalizedStrictReferenceFieldFailureCharge
                  environmentShellFailure strictHighFieldFailure comparisonErrorFailure
                    c threshold strictMu) +
              refinedFailure) ≤
            (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).real
              (initializedMMNNHeadlineEnergyCapEvent target
                  (etaKick n r expansion) etaInfinity 2 ∩
                (initializedMMNNHeadlineHittingEvent target
                    (etaKick n r expansion) etaInfinity epsilon sourceHorizon ∩
                  initializedMMNNHeadlineGeometricEvent target
                    (etaKick n r expansion) etaInfinity nmu epsilon)) := by
  obtain ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma,
      hshellSigmaSq, hheadline⟩ :=
    target.exists_pos_eventually_measureReal_safeCoreHeadline_lower_of_analyticCore
      K M N₀ Dnet hrankExponent B A W H expansion step sourceRadius determinantFloor
        covarianceRadius biasCap envelopeRadius amplitudeCap radius energyExponent scoreExponent
        shellExponent hB hA hW hH hsourceRadius hdeterminantFloor hcovarianceRadius hbiasCap
        henvelopeRadius hamplitudeCap hradius hshellExponent
  refine ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma, hshellSigmaSq, ?_⟩
  filter_upwards [eventually_gt_atTop 1, hheadline] with n hn hheadline
  dsimp only
  intro etaInfinity nmu epsilon refinedFailure nodeBound energyBound kickBound refinedN
    sourceHorizon strictM strictTau strictMu hstrictMu strictShell strictDimensionBound
    strictCovarianceError condition highRadius errorRadius referenceRadius threshold c
    strictCovarianceBound environmentShell environmentShellFailure strictHighFieldFailure
    comparisonErrorFailure certificate hcertificateGood hreference hreferenceRadius hc
    hcomponentBudget henvironmentShell hcovariance hhalf hnormBudget
    henvironmentShellFailure hstrictHighFieldFailure hcomparisonErrorFailure
    henvironmentShellTail hstrictHighFieldTail hcomparisonErrorTail hrefinedTail hBsharp
    hpopulationNorm hcorrections hhorizon
  let r := logarithmicHiddenRank rankExponent n
  let fieldFailure := initializationLocalizedStrictReferenceFieldFailureCharge
    environmentShellFailure strictHighFieldFailure comparisonErrorFailure c threshold strictMu
  apply hheadline etaInfinity nmu epsilon fieldFailure refinedFailure nodeBound energyBound
    kickBound refinedN sourceHorizon certificate hcertificateGood
  · simpa only [fieldFailure, r] using
      target.measureReal_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_localizedStrictReference
        condition hreference (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) highRadius errorRadius
          referenceRadius threshold c strictCovarianceBound hreferenceRadius hc hcomponentBudget
          environmentShell henvironmentShell hcovariance hhalf hnormBudget environmentShellFailure
          strictHighFieldFailure comparisonErrorFailure henvironmentShellFailure
          hstrictHighFieldFailure hcomparisonErrorFailure henvironmentShellTail
          hstrictHighFieldTail hcomparisonErrorTail
  · exact hrefinedTail
  · exact hBsharp
  · exact hpopulationNorm
  · exact hcorrections
  · exact hhorizon

end RealTrigPolynomial

end

end MMNNTrain

-- AUTO_AXIOM_CHECK_MARKER_DO_NOT_COMMIT
#print axioms MMNNTrain.RealTrigPolynomial.initializationLocalizedStrictReferenceFieldFailureCharge
#print axioms MMNNTrain.RealTrigPolynomial.initializationAnalyticSafeCoreFailureCharge
#print axioms MMNNTrain.RealTrigPolynomial.initializationChordJetAnalyticSafeCoreFailureCharge
#print axioms MMNNTrain.RealTrigPolynomial.initializationAnalyticSafeCoreEvent
#print axioms MMNNTrain.RealTrigPolynomial.measureReal_headline_lower_of_core_sharpEntry_refinedShell
