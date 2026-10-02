import MMNNTrain.InitializationPostKickStrictReferenceLedgerFullEntryBounds
import MMNNTrain.InitializationPostKickAnalyticCurveNetSafeCoreCanonicalGaussianHeadline
import MMNNTrain.InitializationActualStrictHighMixedOperatorBridge
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertGrid
import MMNNTrain.InitializationPositiveStrictLocalizedDegreeSubpower
import MMNNTrain.InitializationPositiveStrictCutoffComplementTail
import MMNNTrain.InitializationFullEntryGaussianBudgetNonneg

/-!
# Localized canonical Gaussian component tails

The canonical sharp-field ledger only asks for the strict-high and
actual/reference error tails on an environment shell.  The existing source
decomposition proves stronger global estimates.  These two adapters restrict
those estimates to an arbitrary environment event, with no new probability
charge.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

private instance {r M : ℕ} : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
  finiteDimensional_shiftedLegendreL2HilbertSubspace r M

private instance {r M : ℕ} : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
  FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)

/-- The source-tail inputs for the paper's disk chord can be selected
simultaneously: the high radius is cubic, while the positive cutoff is
balanced to the direct-Taylor tolerance so the complementary radius remains
`n⁻¹⁰`. -/
theorem eventually_measure_chordSchedule_strictSourceTails_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let deltaSource := q / 4
      let M := generalDeltaStrictTailDegree n r deltaSource 1 (1 / (n : ℝ) ^ 20)
      let tau := positiveStrictTailCutoff n r deltaSource 1 (1 / (n : ℝ) ^ 20)
      let highRadius := (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10
      let complementRadius := 1 / (n : ℝ) ^ 10
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      μ (initializationActualStrictHighSourceTailEvent n r M tau highRadius) ≤
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B) +
            ENNReal.ofReal deltaSource ∧
        μ (initializationActualStrictComplementSourceTailEvent
          n r M tau complementRadius) ≤
          ENNReal.ofReal (2 * deltaSource) +
            ENNReal.ofReal ((4 / 3 : ℝ) / (n : ℝ) ^ 20) := by
  have hdegree := eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower
    hR hD
  have hqOne := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) zero_lt_one
  have hrankPos := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (Filter.eventually_gt_atTop 0)
  filter_upwards [hdegree, hqOne, Filter.eventually_ge_atTop 2, hrankPos] with
    n hdegree hqOne hn hrankPos
  dsimp only at hdegree ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let deltaSource := q / 4
  let M := generalDeltaStrictTailDegree n r deltaSource 1 (1 / (n : ℝ) ^ 20)
  let tau := positiveStrictTailCutoff n r deltaSource 1 (1 / (n : ℝ) ^ 20)
  let highRadius := (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10
  let complementRadius := 1 / (n : ℝ) ^ 10
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hn0 : n ≠ 0 := by omega
  have hr0 : r ≠ 0 := Nat.ne_of_gt (by simpa only [r] using hrankPos)
  have hq : 0 < q := logarithmicTailTolerance_pos (by omega) (D + 5)
  have hqOne' : q < 1 := by simpa only [q] using hqOne
  have hdelta : 0 < deltaSource := by
    dsimp only [deltaSource]
    exact div_pos hq (by norm_num)
  have hdeltaOne : deltaSource ≤ 1 := by
    dsimp only [deltaSource]
    linarith
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hnrealOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 40) ≤ (n : ℝ) ^ 3 := by
    calc
      (n : ℝ) ^ ((1 : ℝ) / 40) ≤ (n : ℝ) ^ ((3 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnrealOne (by norm_num)
      _ = (n : ℝ) ^ 3 := by rw [Real.rpow_natCast]
  have hradius :
      initializationStrictHighFiniteRankGaussianSourceRadius r M W deltaSource ≤ highRadius := by
    have hcap := hdegree
    dsimp only [highRadius]
    have hcap' := hcap.trans hpow
    have hsmall : 0 ≤ 1 / (n : ℝ) ^ 10 := by positivity
    linarith
  have hhighBase :=
    measure_initializationActualStrictHighSourceTailEvent_le_explicitFiniteRankBudget
      (n := n) (r := r) (M := M) hn0 tau B B W B hB hB hW hB hdelta hdeltaOne
  have hhighSubset :
      initializationActualStrictHighSourceTailEvent n r M tau highRadius ⊆
        initializationActualStrictHighSourceTailEvent n r M tau
          (initializationStrictHighFiniteRankGaussianSourceRadius r M W deltaSource) := by
    intro z hz
    exact hradius.trans hz
  have hhigh :
      μ (initializationActualStrictHighSourceTailEvent n r M tau highRadius) ≤
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B) +
          ENNReal.ofReal deltaSource := by
    exact (measure_mono hhighSubset).trans hhighBase
  have hcomplement :=
    measure_initializationActualStrictComplementSourceTailEvent_positiveCutoff_sharp
      n r hn0 hr0 hdelta hdeltaOne
  refine ⟨?_, ?_⟩
  · simpa only [μ] using hhigh
  · simpa only [M, tau, complementRadius, deltaSource,
      generalDeltaStrictTailDegree] using hcomplement

#print axioms eventually_measure_chordSchedule_strictSourceTails_le

namespace RealTrigPolynomial

/-- The global strict-high output estimate immediately supplies its
environment-localized version. -/
theorem measure_initializationPostFirstKickOutputStrictHighField_badEvent_inter_le
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0) (eta tau : ℝ)
    (htau : 0 < tau) (fullRadius complementRadius : ℝ)
    (environmentEvent : Set (InitializationCoordinate n r → ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        ({z | (fullRadius + complementRadius) / tau <
          ‖initializationPostFirstKickOutputStrictHighField
            target (M := M) eta tau z‖} ∩ environmentEvent) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementSourceTailEvent
            n r M tau complementRadius) := by
  exact (measure_mono inter_subset_left).trans
    (measure_initializationPostFirstKickOutputStrictHighField_badEvent_le
      target hn eta tau htau fullRadius complementRadius)

/-- Localize the actual strict-high tail to an arbitrary event on which the
mixed operator estimate holds, then charge that event's complement using its
real-measure failure ledger.  The good event must imply full entry, and the
operator estimate remains an explicit hypothesis. -/
theorem
    measure_initializationPostFirstKickOutputStrictHighField_badEvent_inter_le_of_mixedOperator_goodEvent
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0)
    (eta tau : ℝ) (htau : 0 < tau)
    (B A W H C radius : ℝ) (hC : 0 ≤ C)
    {goodEvent : Set (InitializationCoordinate n r → ℝ)}
    (hgoodSubset : goodEvent ⊆ fullEntryEvent n r B A W H)
    {delta failure : ℝ} (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hfailure : 0 ≤ failure)
    (hmixed : ∀ z ∈ goodEvent,
      ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z).comp
        (sourceShiftedLegendreL2HilbertEuclideanCompression
          (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤ C)
    (hradius : (tau⁻¹ * C) * Real.sqrt
      ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2)) < radius)
    (hgoodFailure : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real goodEventᶜ ≤ failure)
    (environmentEvent : Set (InitializationCoordinate n r → ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        ({z | radius < ‖initializationPostFirstKickOutputStrictHighField
          target (M := M) eta tau z‖} ∩ environmentEvent) ≤
      ENNReal.ofReal (failure + delta) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hgoodFailureENN : μ goodEventᶜ ≤ ENNReal.ofReal failure := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by simpa only [μ] using hgoodFailure)
  have hbad :=
    measure_initializationPostFirstKickOutputStrictHighField_badEvent_le_of_mixedOperator_on_goodEvent
      (M := M) target hn eta tau htau B A W H C radius hC hgoodSubset
      hdelta hdeltaOne hmixed hradius
  calc
    μ ({z | radius < ‖initializationPostFirstKickOutputStrictHighField
        target (M := M) eta tau z‖} ∩ environmentEvent) ≤
        μ {z | radius < ‖initializationPostFirstKickOutputStrictHighField
          target (M := M) eta tau z‖} := measure_mono inter_subset_left
    _ ≤ μ goodEventᶜ + ENNReal.ofReal delta := by
      simpa only [μ] using hbad
    _ ≤ ENNReal.ofReal failure + ENNReal.ofReal delta :=
      add_le_add hgoodFailureENN le_rfl
    _ = ENNReal.ofReal (failure + delta) :=
      (ENNReal.ofReal_add hfailure hdelta.le).symm

/-- The Hilbert-renewal good event is a canonical instance of the general
event-restricted strict-high tail adapter. -/
theorem
    measure_initializationPostFirstKickOutputStrictHighField_badEvent_inter_le_of_hilbertRenewalGoodEvent
    {n r M d L : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0)
    (eta tau : ℝ) (htau : 0 < tau)
    (B A W H C radius Rnew Rold step x : ℝ) (hC : 0 ≤ C)
    {delta failureRenewal : ℝ} (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hfailureRenewal : 0 ≤ failureRenewal)
    (hmixed : ∀ z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d L B A W H Rnew Rold step x,
      ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z).comp
        (sourceShiftedLegendreL2HilbertEuclideanCompression
          (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤ C)
    (hradius : (tau⁻¹ * C) * Real.sqrt
      ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2)) < radius)
    (hrenewal : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickHilbertRenewalGoodEvent
          n r d L B A W H Rnew Rold step x)ᶜ ≤ failureRenewal)
    (environmentEvent : Set (InitializationCoordinate n r → ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        ({z | radius < ‖initializationPostFirstKickOutputStrictHighField
          target (M := M) eta tau z‖} ∩ environmentEvent) ≤
      ENNReal.ofReal (failureRenewal + delta) := by
  exact measure_initializationPostFirstKickOutputStrictHighField_badEvent_inter_le_of_mixedOperator_goodEvent
    target hn eta tau htau B A W H C radius hC
    (goodEvent := initializationPostKickHilbertRenewalGoodEvent
      n r d L B A W H Rnew Rold step x)
    (by
      intro z hz
      exact hz.1)
    hdelta hdeltaOne hfailureRenewal hmixed hradius hrenewal environmentEvent

/-- The global actual/reference comparison-error estimate immediately
supplies its environment-localized version. -/
theorem
    measure_initializationPostFirstKickStrictComplementFieldError_badEvent_inter_le_of_fullEntry_sourceTails
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius errorBound : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (herrorBound : errorBound = ((n : ℝ) * A) * ((r : ℝ) * W *
      (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius)))))
    (environmentEvent : Set (InitializationCoordinate n r → ℝ)) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        ({z | errorBound <
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ∩
          environmentEvent) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementSourceTailEvent
            n r M tau complementRadius) := by
  exact (measure_mono inter_subset_left).trans
    (measure_initializationPostFirstKickStrictComplementFieldError_badEvent_le_of_fullEntry_sourceTails
      expansion condition hreference hn B A W H fullRadius complementRadius hA hW
        errorBound herrorBound)

/-- Canonical sharp-field tail with the strict-high and comparison-error
components reduced all the way to the existing full-entry and two source-tail
budgets.  Thus no separate localized component-tail assumptions remain. -/
theorem
    measureReal_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_canonicalGaussian_of_sourceTails
    {n r M : ℕ} (target : RealTrigPolynomial) {tau : ℝ}
    (covarianceBound : ℝ) (hcovarianceBound : 0 < covarianceBound)
    (hsmall : covarianceBound ≤ 1 / 64)
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau
        (sharpEntryReferenceRidge covarianceBound)
        (Real.sqrt_pos.2 hcovarianceBound) shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (htau : 0 < tau)
    (B A W H fullRadius complementRadius : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (environmentShell : Set
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
    (henvironmentShell : MeasurableSet environmentShell)
    (hcovariance : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n), (e, high) ∈ environmentShell →
      ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target (etaKick n r expansion) e high)‖ ≤ covarianceBound)
    (environmentShellFailure fullEntryFailure fullSourceFailure
      complementFailure : ℝ)
    (henvironmentShellFailure : 0 ≤ environmentShellFailure)
    (hfullEntryFailure : 0 ≤ fullEntryFailure)
    (hfullSourceFailure : 0 ≤ fullSourceFailure)
    (hcomplementFailure : 0 ≤ complementFailure)
    (henvironmentShellTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          {z | initializationActualStrictEnvironmentHigh
            (n := n) (r := r) M tau z ∉ environmentShell} ≤
        ENNReal.ofReal environmentShellFailure)
    (hfullEntryTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ ≤ ENNReal.ofReal fullEntryFailure)
    (hfullSourceTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationSourceInitialAmplitudeL2HilbertTailEvent
            n r fullRadius) ≤ ENNReal.ofReal fullSourceFailure)
    (hcomplementTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementSourceTailEvent
            n r M tau complementRadius) ≤ ENNReal.ofReal complementFailure)
    (hcomponentBudget :
      (fullRadius + complementRadius) / tau + (2 / 3 : ℝ) +
        ((n : ℝ) * A) * ((r : ℝ) * W *
          (Real.sqrt (r : ℝ) * |expansion| *
            (2 * complementRadius *
              (B + target.coefficientSum +
                2 * (fullRadius + complementRadius) + complementRadius)))) ≤ 3 / 4) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
          target n r (etaKick n r expansion) (3 / 4)) ≤
      initializationCanonicalGaussianFieldFailureCharge environmentShellFailure
        (fullSourceFailure + complementFailure)
        (fullEntryFailure + fullSourceFailure + complementFailure)
        covarianceBound := by
  let environmentEvent : Set (InitializationCoordinate n r → ℝ) :=
    {z | initializationActualStrictEnvironmentHigh
      (n := n) (r := r) M tau z ∈ environmentShell}
  let highRadius := (fullRadius + complementRadius) / tau
  let errorRadius := ((n : ℝ) * A) * ((r : ℝ) * W *
    (Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementRadius *
        (B + target.coefficientSum +
          2 * (fullRadius + complementRadius) + complementRadius))))
  have hstrictHighTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          ({z | highRadius <
            ‖initializationPostFirstKickOutputStrictHighField target
              (M := M) (etaKick n r expansion) tau z‖} ∩ environmentEvent) ≤
        ENNReal.ofReal (fullSourceFailure + complementFailure) := by
    have hraw := measure_initializationPostFirstKickOutputStrictHighField_badEvent_inter_le
      (M := M) target hn (etaKick n r expansion) tau htau fullRadius complementRadius
        environmentEvent
    calc
      _ ≤ (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
            (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              (initializationActualStrictComplementSourceTailEvent
                n r M tau complementRadius) := by
          simpa only [highRadius] using hraw
      _ ≤ ENNReal.ofReal fullSourceFailure + ENNReal.ofReal complementFailure :=
        add_le_add hfullSourceTail hcomplementTail
      _ = ENNReal.ofReal (fullSourceFailure + complementFailure) := by
        rw [ENNReal.ofReal_add hfullSourceFailure hcomplementFailure]
  have hcomparisonErrorTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          ({z | errorRadius <
            ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ∩
            environmentEvent) ≤
        ENNReal.ofReal (fullEntryFailure + fullSourceFailure + complementFailure) := by
    have hraw :=
      measure_initializationPostFirstKickStrictComplementFieldError_badEvent_inter_le_of_fullEntry_sourceTails
        expansion condition hreference hn B A W H fullRadius complementRadius
          errorRadius hA hW (by rfl) environmentEvent
    calc
      _ ≤ (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
            (fullEntryEvent n r B A W H)ᶜ +
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) +
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              (initializationActualStrictComplementSourceTailEvent
                n r M tau complementRadius) := hraw
      _ ≤ (ENNReal.ofReal fullEntryFailure + ENNReal.ofReal fullSourceFailure) +
          ENNReal.ofReal complementFailure :=
        add_le_add (add_le_add hfullEntryTail hfullSourceTail) hcomplementTail
      _ = ENNReal.ofReal
          (fullEntryFailure + fullSourceFailure + complementFailure) := by
        rw [← ENNReal.ofReal_add hfullEntryFailure hfullSourceFailure,
          ← ENNReal.ofReal_add (add_nonneg hfullEntryFailure hfullSourceFailure)
            hcomplementFailure]
  apply target.measureReal_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_canonicalGaussian
    covarianceBound hcovarianceBound hsmall condition hreference hn highRadius errorRadius
      (by simpa only [highRadius, errorRadius] using hcomponentBudget)
      environmentShell henvironmentShell hcovariance environmentShellFailure
      (fullSourceFailure + complementFailure)
      (fullEntryFailure + fullSourceFailure + complementFailure)
      henvironmentShellFailure (add_nonneg hfullSourceFailure hcomplementFailure)
      (add_nonneg (add_nonneg hfullEntryFailure hfullSourceFailure) hcomplementFailure)
      henvironmentShellTail
      (by simpa only [environmentEvent] using hstrictHighTail)
      (by simpa only [environmentEvent] using hcomparisonErrorTail)

/-- The scheduled chord-jet score and refined-shell ledger now compose with
the canonical Gaussian field estimate after reducing its strict-high and
comparison errors to the existing full-entry and source-tail budgets. -/
theorem
    exists_pos_eventually_measureReal_safeCoreHeadline_lower_of_chordJetScore_and_canonicalGaussianSourceTails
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
        ∀ (etaInfinity nmu epsilon fullRadius complementRadius : ℝ)
          (sourceHorizon strictM : ℕ) (strictTau covarianceBound : ℝ)
          (hcovarianceBound : 0 < covarianceBound)
          (strictShell : Set (InitializationCoordinate n r → ℝ))
          (strictDimensionBound strictCovarianceError : ℝ)
          (condition : InitializationPostFirstKickStrictReferenceCondition
            target (etaKick n r expansion) strictM strictTau
              (sharpEntryReferenceRidge covarianceBound) (Real.sqrt_pos.2 hcovarianceBound)
              strictShell strictDimensionBound strictCovarianceError)
          (environmentShell : Set
            (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n))
          (environmentShellFailure fullSourceFailure complementFailure : ℝ)
          (certificate : InitializedMMNNStoppedRegionCertificate (n := n) (r := r)
            target (etaKick n r expansion) etaInfinity nmu epsilon),
          covarianceBound ≤ 1 / 64 →
          certificate.good = target.initializationAnalyticSafeCoreEvent
            n K M N₀ Dnet rankExponent B A W H expansion step (D + 4) shellExponent
              shellSigma sourceRadius →
          condition.referenceFeatureMap =
            initializationPostFirstKickStrictReferenceCandidateFeatureMap
              target (etaKick n r expansion) →
          0 < strictTau →
          (fullRadius + complementRadius) / strictTau + (2 / 3 : ℝ) +
            ((n : ℝ) * A) * ((r : ℝ) * W *
              (Real.sqrt (r : ℝ) * |expansion| *
                (2 * complementRadius *
                  (B + target.coefficientSum +
                    2 * (fullRadius + complementRadius) + complementRadius)))) ≤ 3 / 4 →
          MeasurableSet environmentShell →
          (∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
            (e, high) ∈ environmentShell →
            ‖finiteSourceFeatureCovariance
              (initializationPostFirstKickStrictReferenceCandidateFeatureMap
                target (etaKick n r expansion) e high)‖ ≤ covarianceBound) →
          0 ≤ environmentShellFailure →
          0 ≤ fullSourceFailure →
          0 ≤ complementFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              {z | initializationActualStrictEnvironmentHigh
                (n := n) (r := r) strictM strictTau z ∉ environmentShell} ≤
            ENNReal.ofReal environmentShellFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
            ENNReal.ofReal fullSourceFailure →
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
              (initializationActualStrictComplementSourceTailEvent
                n r strictM strictTau complementRadius) ≤ ENNReal.ofReal complementFailure →
          B ≤ 1 / 8 →
          populationNormSq target.eval = 1 →
          |etaKick n r expansion| * ((n : ℝ) + 1) *
              (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 8 →
          paperHorizon 2 epsilon (etaInfinity * nmu / 2) + 1 ≤ sourceHorizon →
          let fieldFailure := initializationCanonicalGaussianFieldFailureCharge
            environmentShellFailure (fullSourceFailure + complementFailure)
              (fullEntryGaussianFailureBudget n r B A W H +
                fullSourceFailure + complementFailure) covarianceBound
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
  filter_upwards [eventually_gt_atTop (1 : ℕ), hheadline] with n hnlarge hheadlineAtN
  dsimp only
  intro etaInfinity nmu epsilon fullRadius complementRadius sourceHorizon strictM strictTau
    covarianceBound hcovarianceBound strictShell strictDimensionBound strictCovarianceError
    condition environmentShell environmentShellFailure fullSourceFailure complementFailure
    certificate hsmall hcertificateGood hreference htau hcomponentBudget henvironmentShell
    hcovariance henvironmentShellFailure hfullSourceFailure hcomplementFailure
    henvironmentShellTail hfullSourceTail hcomplementTail hBsharp hpopulationNorm
    hcorrections hhorizon
  let r := logarithmicHiddenRank rankExponent n
  let fullEntryFailure := fullEntryGaussianFailureBudget n r B A W H
  let fieldFailure := initializationCanonicalGaussianFieldFailureCharge
    environmentShellFailure (fullSourceFailure + complementFailure)
      (fullEntryFailure + fullSourceFailure + complementFailure) covarianceBound
  have hfullEntryFailure : 0 ≤ fullEntryFailure := by
    simpa only [fullEntryFailure] using fullEntryGaussianFailureBudget_nonneg n r B A W H
  have hfullEntryGood := initialization_fullEntry_measure_lower_bound_calibrated
    n r hB hA hW hH.le
  have hfullEntrySum :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (fullEntryEvent n r B A W H) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
            (fullEntryEvent n r B A W H)ᶜ = 1 :=
    probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B A W H)
  have hfullEntryReal :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (fullEntryEvent n r B A W H)ᶜ ≤ fullEntryFailure := by
    linarith
  have hfullEntryTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ ≤ ENNReal.ofReal fullEntryFailure := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hfullEntryReal
  have hfieldTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
            target n r (etaKick n r expansion) (3 / 4)) ≤ fieldFailure := by
    simpa only [fieldFailure, fullEntryFailure] using
      target.measureReal_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_canonicalGaussian_of_sourceTails
        covarianceBound hcovarianceBound hsmall expansion condition hreference
          (Nat.ne_of_gt (Nat.zero_lt_of_lt hnlarge)) htau B A W H fullRadius complementRadius
          hA hW environmentShell henvironmentShell hcovariance environmentShellFailure
          fullEntryFailure fullSourceFailure complementFailure henvironmentShellFailure
          hfullEntryFailure hfullSourceFailure hcomplementFailure henvironmentShellTail
          hfullEntryTail hfullSourceTail hcomplementTail hcomponentBudget
  have hresult := hheadlineAtN etaInfinity nmu epsilon fieldFailure sourceHorizon certificate
    hcertificateGood hfieldTail hBsharp hpopulationNorm hcorrections hhorizon
  simpa only [r] using hresult

end RealTrigPolynomial

end

end MMNNTrain
