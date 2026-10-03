import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickAnalyticCurveNetSafeCoreAnalyticHeadline
import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickSharpEntryGaussianScalarSchedule

/-!
# Canonical Gaussian specialization of the analytic safe-core headline

This adapter installs reference radius `2 / 3`, square-root ridge, unit
Chernoff parameter, and the canonical resolvent-energy threshold.  The two
elementary Gaussian inequalities are discharged by the scalar schedule.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RealTrigPolynomial

/-- Failure charge after installing the canonical sharp-entry Gaussian
schedule. -/
def initializationCanonicalGaussianFieldFailureCharge
    (environmentShellFailure strictHighFieldFailure comparisonErrorFailure
      covarianceBound : ℝ) : ℝ :=
  environmentShellFailure + strictHighFieldFailure + comparisonErrorFailure +
    Real.exp (-(1 / (200 * Real.sqrt covarianceBound)))

/-- The canonical conditional Gaussian schedule closes the reference-field
component of the sharp initialized-field tail. -/
theorem
    measureReal_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_canonicalGaussian
    {n r M : ℕ} (target : RealTrigPolynomial) {eta tau : ℝ}
    (covarianceBound : ℝ) (hcovarianceBound : 0 < covarianceBound)
    (hsmall : covarianceBound ≤ 1 / 64)
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau (sharpEntryReferenceRidge covarianceBound)
        (Real.sqrt_pos.2 hcovarianceBound) shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (hn : n ≠ 0) (highRadius errorRadius : ℝ)
    (hcomponentBudget : highRadius + (2 / 3 : ℝ) + errorRadius ≤ 3 / 4)
    (environmentShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (henvironmentShell : MeasurableSet environmentShell)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentShell →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)‖ ≤
          covarianceBound)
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
      initializationCanonicalGaussianFieldFailureCharge environmentShellFailure
        strictHighFieldFailure comparisonErrorFailure covarianceBound := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let fieldTail := initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
    target n r eta (3 / 4)
  let environmentEvent := {z : InitializationCoordinate n r → ℝ |
    initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈ environmentShell}
  let highEvent := {z : InitializationCoordinate n r → ℝ | highRadius <
    ‖initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z‖}
  let errorEvent := {z : InitializationCoordinate n r → ℝ | errorRadius <
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖}
  let referenceEvent :=
    initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
      target n r M eta tau (2 / 3)
  have hfieldSubset :=
    initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_subset_components
      condition hreference highRadius errorRadius (2 / 3) hcomponentBudget
  have hsubset : fieldTail ⊆
      (highEvent ∩ environmentEvent) ∪ (errorEvent ∩ environmentEvent) ∪
        (referenceEvent ∩ environmentEvent) ∪
          {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∉
            environmentShell} := by
    intro z hz
    by_cases hzenvironment : z ∈ environmentEvent
    · rcases hfieldSubset hz with (hhigh | herror) | hreference
      · exact Or.inl (Or.inl (Or.inl ⟨hhigh, hzenvironment⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨herror, hzenvironment⟩))
      · exact Or.inl (Or.inr ⟨hreference, hzenvironment⟩)
    · exact Or.inr hzenvironment
  have hreferenceTail : μ (referenceEvent ∩ environmentEvent) ≤
      ENNReal.ofReal (Real.exp (-(1 / (200 * Real.sqrt covarianceBound)))) := by
    simpa only [μ, referenceEvent, environmentEvent, sharpEntryReferenceRidge] using
      measure_initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent_inter_environmentHigh_le_canonical
        target hn eta tau covarianceBound hcovarianceBound hsmall environmentShell
          henvironmentShell hcovariance
  have htotalNonneg : 0 ≤ environmentShellFailure + strictHighFieldFailure +
      comparisonErrorFailure + Real.exp (-(1 / (200 * Real.sqrt covarianceBound))) :=
    add_nonneg
      (add_nonneg (add_nonneg henvironmentShellFailure hstrictHighFieldFailure)
        hcomparisonErrorFailure)
      (Real.exp_pos _).le
  have hENN : μ fieldTail ≤ ENNReal.ofReal
      (environmentShellFailure + strictHighFieldFailure + comparisonErrorFailure +
        Real.exp (-(1 / (200 * Real.sqrt covarianceBound)))) := by
    calc
      μ fieldTail ≤ μ ((highEvent ∩ environmentEvent) ∪ (errorEvent ∩ environmentEvent) ∪
          (referenceEvent ∩ environmentEvent) ∪
            {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∉
              environmentShell}) := measure_mono hsubset
      _ ≤ μ (highEvent ∩ environmentEvent) + μ (errorEvent ∩ environmentEvent) +
          μ (referenceEvent ∩ environmentEvent) +
            μ {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∉
              environmentShell} := by
        calc
          _ ≤ μ ((highEvent ∩ environmentEvent) ∪ (errorEvent ∩ environmentEvent) ∪
                (referenceEvent ∩ environmentEvent)) +
              μ {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∉
                environmentShell} := measure_union_le _ _
          _ ≤ (μ ((highEvent ∩ environmentEvent) ∪ (errorEvent ∩ environmentEvent)) +
                μ (referenceEvent ∩ environmentEvent)) +
              μ {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∉
                environmentShell} := by
            gcongr
            exact measure_union_le _ _
          _ ≤ (μ (highEvent ∩ environmentEvent) + μ (errorEvent ∩ environmentEvent) +
                μ (referenceEvent ∩ environmentEvent)) +
              μ {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∉
                environmentShell} := by
            gcongr
            exact measure_union_le _ _
      _ ≤ (ENNReal.ofReal strictHighFieldFailure + ENNReal.ofReal comparisonErrorFailure +
          ENNReal.ofReal (Real.exp (-(1 / (200 * Real.sqrt covarianceBound))))) +
          ENNReal.ofReal environmentShellFailure :=
        add_le_add (add_le_add (add_le_add hstrictHighFieldTail hcomparisonErrorTail)
          hreferenceTail) henvironmentShellTail
      _ = ENNReal.ofReal
          (environmentShellFailure + strictHighFieldFailure + comparisonErrorFailure +
            Real.exp (-(1 / (200 * Real.sqrt covarianceBound)))) := by
        rw [← ENNReal.ofReal_add hstrictHighFieldFailure hcomparisonErrorFailure,
          ← ENNReal.ofReal_add
            (add_nonneg hstrictHighFieldFailure hcomparisonErrorFailure) (Real.exp_pos _).le,
          add_comm, ← ENNReal.ofReal_add henvironmentShellFailure
            (add_nonneg (add_nonneg hstrictHighFieldFailure hcomparisonErrorFailure)
              (Real.exp_pos _).le)]
        congr 1
        ring
  change (μ fieldTail).toReal ≤ _
  simpa only [initializationCanonicalGaussianFieldFailureCharge,
    ENNReal.toReal_ofReal htotalNonneg] using
      (ENNReal.toReal_le_toReal (measure_ne_top μ fieldTail) ENNReal.ofReal_ne_top).2 hENN

/-- The analytic safe-core headline with the canonical sharp-entry Gaussian
schedule installed.  Its Gaussian hypotheses are only positivity and the
manuscript smallness bound for the localized covariance. -/
theorem
    exists_pos_eventually_measureReal_safeCoreHeadline_lower_of_analyticCore_and_canonicalGaussian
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
          (refinedN sourceHorizon strictM : ℕ) (strictTau covarianceBound : ℝ)
          (hcovarianceBound : 0 < covarianceBound)
          (strictShell : Set (InitializationCoordinate n r → ℝ))
          (strictDimensionBound strictCovarianceError : ℝ)
          (condition : InitializationPostFirstKickStrictReferenceCondition
            target (etaKick n r expansion) strictM strictTau
              (sharpEntryReferenceRidge covarianceBound) (Real.sqrt_pos.2 hcovarianceBound)
              strictShell strictDimensionBound strictCovarianceError)
          (highRadius errorRadius : ℝ)
          (environmentShell : Set
            (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
          (environmentShellFailure strictHighFieldFailure comparisonErrorFailure : ℝ)
          (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
            target (etaKick n r expansion) etaInfinity nmu epsilon),
          covarianceBound ≤ 1 / 64 →
          certificate.good = target.initializationAnalyticSafeCoreEvent
            n K M N₀ Dnet rankExponent B A W H expansion step scoreExponent shellExponent
              shellSigma sourceRadius →
          condition.referenceFeatureMap =
            initializationPostFirstKickStrictReferenceCandidateFeatureMap
              target (etaKick n r expansion) →
          highRadius + (2 / 3 : ℝ) + errorRadius ≤ 3 / 4 →
          MeasurableSet environmentShell →
          (∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
            (e, high) ∈ environmentShell →
            ‖finiteSourceFeatureCovariance
              (initializationPostFirstKickStrictReferenceCandidateFeatureMap
                target (etaKick n r expansion) e high)‖ ≤ covarianceBound) →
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
                initializationCanonicalGaussianFieldFailureCharge environmentShellFailure
                  strictHighFieldFailure comparisonErrorFailure covarianceBound) +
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
    sourceHorizon strictM strictTau covarianceBound hcovarianceBound strictShell
    strictDimensionBound strictCovarianceError condition highRadius errorRadius environmentShell
    environmentShellFailure strictHighFieldFailure comparisonErrorFailure certificate hsmall
    hcertificateGood hreference hcomponentBudget henvironmentShell hcovariance
    henvironmentShellFailure hstrictHighFieldFailure hcomparisonErrorFailure
    henvironmentShellTail hstrictHighFieldTail hcomparisonErrorTail hrefinedTail hBsharp
    hpopulationNorm hcorrections hhorizon
  let r := logarithmicHiddenRank rankExponent n
  let fieldFailure := initializationCanonicalGaussianFieldFailureCharge environmentShellFailure
    strictHighFieldFailure comparisonErrorFailure covarianceBound
  apply hheadline etaInfinity nmu epsilon fieldFailure refinedFailure nodeBound energyBound
    kickBound refinedN sourceHorizon certificate hcertificateGood
  · simpa only [fieldFailure, r] using
      target.measureReal_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_canonicalGaussian
        covarianceBound hcovarianceBound hsmall condition hreference
          (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) highRadius errorRadius hcomponentBudget
          environmentShell henvironmentShell hcovariance environmentShellFailure
          strictHighFieldFailure comparisonErrorFailure henvironmentShellFailure
          hstrictHighFieldFailure hcomparisonErrorFailure henvironmentShellTail
          hstrictHighFieldTail hcomparisonErrorTail
  · exact hrefinedTail
  · exact hBsharp
  · exact hpopulationNorm
  · exact hcorrections
  · exact hhorizon

/-- The uniform chord-jet score route and manuscript refined-shell schedule
compose directly with the localized canonical Gaussian field tail.  This
avoids the legacy fixed-net score charge in the paper-facing safe-core ledger.
-/
theorem
    exists_pos_eventually_measureReal_safeCoreHeadline_lower_of_chordJetScore_and_canonicalGaussianField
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
        ∀ (etaInfinity nmu epsilon : ℝ)
          (sourceHorizon strictM : ℕ) (strictTau covarianceBound : ℝ)
          (hcovarianceBound : 0 < covarianceBound)
          (strictShell : Set (InitializationCoordinate n r → ℝ))
          (strictDimensionBound strictCovarianceError : ℝ)
          (condition : InitializationPostFirstKickStrictReferenceCondition
            target (etaKick n r expansion) strictM strictTau
              (sharpEntryReferenceRidge covarianceBound) (Real.sqrt_pos.2 hcovarianceBound)
              strictShell strictDimensionBound strictCovarianceError)
          (highRadius errorRadius : ℝ)
          (environmentShell : Set
            (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
          (environmentShellFailure strictHighFieldFailure comparisonErrorFailure : ℝ)
          (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
            target (etaKick n r expansion) etaInfinity nmu epsilon),
          covarianceBound ≤ 1 / 64 →
          certificate.good = target.initializationAnalyticSafeCoreEvent
            n K M N₀ Dnet rankExponent B A W H expansion step (D + 4) shellExponent
              shellSigma sourceRadius →
          condition.referenceFeatureMap =
            initializationPostFirstKickStrictReferenceCandidateFeatureMap
              target (etaKick n r expansion) →
          highRadius + (2 / 3 : ℝ) + errorRadius ≤ 3 / 4 →
          MeasurableSet environmentShell →
          (∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
            (e, high) ∈ environmentShell →
            ‖finiteSourceFeatureCovariance
              (initializationPostFirstKickStrictReferenceCandidateFeatureMap
                target (etaKick n r expansion) e high)‖ ≤ covarianceBound) →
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
          B ≤ 1 / 8 →
          populationNormSq target.eval = 1 →
          |etaKick n r expansion| * ((n : ℝ) + 1) *
              (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 8 →
          paperHorizon 2 epsilon (etaInfinity * nmu / 2) + 1 ≤ sourceHorizon →
          let fieldFailure := initializationCanonicalGaussianFieldFailureCharge
            environmentShellFailure strictHighFieldFailure comparisonErrorFailure
              covarianceBound
          1 - (coreFailure +
              (fullEntryGaussianFailureBudget n r B A W H + fieldFailure) + 2 * δ) ≤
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
    target.exists_pos_eventually_measureReal_safeCoreHeadline_lower_of_chordJetScore_and_manuscriptRefinedShell
      K M N₀ Dnet hrankExponent hD B A W H expansion step sourceRadius shellExponent
      hB hA hW hH hsourceRadius hshellExponent
  refine ⟨determinantScale, shellSigma, hdeterminantScale, hshellSigma, hshellSigmaSq, ?_⟩
  filter_upwards [eventually_gt_atTop 1, hheadline] with n hn hheadline
  dsimp only
  intro etaInfinity nmu epsilon sourceHorizon strictM
    strictTau covarianceBound hcovarianceBound strictShell strictDimensionBound
    strictCovarianceError condition highRadius errorRadius environmentShell
    environmentShellFailure strictHighFieldFailure comparisonErrorFailure certificate hsmall
    hcertificateGood hreference hcomponentBudget henvironmentShell hcovariance
    henvironmentShellFailure hstrictHighFieldFailure hcomparisonErrorFailure
    henvironmentShellTail hstrictHighFieldTail hcomparisonErrorTail hBsharp hpopulationNorm
    hcorrections hhorizon
  let r := logarithmicHiddenRank rankExponent n
  let fieldFailure := initializationCanonicalGaussianFieldFailureCharge
    environmentShellFailure strictHighFieldFailure comparisonErrorFailure covarianceBound
  have hfieldTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
            target n r (etaKick n r expansion) (3 / 4)) ≤ fieldFailure := by
    simpa only [fieldFailure] using
      target.measureReal_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_canonicalGaussian
        covarianceBound hcovarianceBound hsmall condition hreference
          (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)) highRadius errorRadius hcomponentBudget
          environmentShell henvironmentShell hcovariance environmentShellFailure
          strictHighFieldFailure comparisonErrorFailure henvironmentShellFailure
          hstrictHighFieldFailure hcomparisonErrorFailure henvironmentShellTail
          hstrictHighFieldTail hcomparisonErrorTail
  simpa only [r] using
    hheadline etaInfinity nmu epsilon fieldFailure sourceHorizon certificate
      hcertificateGood hfieldTail hBsharp hpopulationNorm hcorrections hhorizon

end RealTrigPolynomial

end

end MMNNTrain
