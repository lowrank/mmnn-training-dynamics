import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceGoodEvent
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceLedgerFullEntryBounds
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidateHilbertSchmidtBound
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceFiniteRankTail
import MMNNTrain.Initialization.Trajectory.InitializationRenewalScalePositiveStrictCutoffTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetNonneg
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceMapErrorSchedule
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickStrictProjectionChordDistanceShell

/-!
The strict-reference shell with the full Hilbert source tail made explicit.

The older shell controls the output projection tail used by the conditional
source Markov estimate.  The actual/reference error estimate additionally
needs the full Hilbert source norm, so this file intersects that shell with
the corresponding Hilbert-tail complement and keeps its charge as an explicit
input.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory Set

noncomputable section

/-- The strict-reference shell augmented by the full source Hilbert-tail
complement needed for the actual/reference error adapter. -/
def initializationPostKickStrictReferenceHilbertGoodEvent
    (n r M : ℕ) (B A W H tau fullRadius complementRadius : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
    fullRadius complementRadius ∩
      (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)ᶜ

/-- Membership in the augmented shell exposes every tail exclusion consumed by
the deterministic strict-reference component adapter. -/
theorem mem_initializationPostKickStrictReferenceHilbertGoodEvent
    {n r M : ℕ} (B A W H tau fullRadius complementRadius : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
      fullRadius complementRadius) :
    z ∈ fullEntryEvent n r B A W H ∧
      z ∉ initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius ∧
        z ∉ initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius ∧
          z ∉ initializationActualStrictComplementSourceTailEvent n r M tau
            complementRadius := by
  have hgood := mem_initializationPostKickStrictReferenceGoodEvent
    B A W H tau fullRadius complementRadius hz.1
  exact ⟨hgood.1, hgood.2.1, hz.2, hgood.2.2⟩

/-- Finite-rank high-field and complement caps give the full Hilbert shell
at the sum of their radii. The output-coordinate cap follows from the same
Hilbert bound and incurs no additional failure charge. -/
theorem mem_initializationPostKickStrictReferenceHilbertGoodEvent_of_actualHigh_and_complement
    {n r M : ℕ} {B A W H tau highRadius complementRadius : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (hhigh : z ∉ initializationActualStrictHighSourceTailEvent n r M tau highRadius)
    (hcomplement : z ∉ initializationActualStrictComplementSourceTailEvent
      n r M tau complementRadius) :
    z ∈ initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
      (highRadius + complementRadius) complementRadius := by
  have hfull : z ∉ initializationSourceInitialAmplitudeL2HilbertTailEvent n r
      (highRadius + complementRadius) := by
    intro hz
    rcases initializationSourceInitialAmplitudeL2HilbertTailEvent_subset_actualStrictHigh_or_complement
      tau highRadius complementRadius hz with hz | hz
    · exact hhigh hz
    · exact hcomplement hz
  refine ⟨⟨⟨hentry, ?_⟩, hcomplement⟩, hfull⟩
  intro hz
  apply hfull
  change highRadius + complementRadius ≤
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖
  change highRadius + complementRadius ≤ sourceInitialAmplitudeOutputL2Norm
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z) at hz
  apply hz.trans
  rw [sourceInitialAmplitudeOutputL2Norm_eq]
  change ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    (nonAmplitudeEnvironmentTuple n r z)
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) none‖ ≤ _
  exact PiLp.norm_apply_le _ none

/-- The finite-rank source charges simultaneously control the Hilbert
shell and the actual high/complement comparison-shell failure. -/
theorem eventually_measureReal_postKickStrictReference_finiteRank_shell_bounds
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
      1 - logarithmicTailTolerance n D ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickStrictReferenceHilbertGoodEvent n r M B B W B tau
            (H + C) C) ∧
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictProjectionChordDistanceGoodEvent
          n r M B B W B tau H C)ᶜ ≤ logarithmicTailTolerance n D := by
  have hbudget := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (R := R) (D := D + 5) (by linarith) (by linarith)
  have hmarkov := eventually_renewalScaleCutoffMarkovCharge_le_half_logTail (D + 5)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) zero_lt_one
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_gt_atTop 0)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    4 (D + 4) (by norm_num)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hbudget, hmarkov, hqOne, hrank, hscale, hlog,
    eventually_gt_atTop 1] with n hbudget hmarkov hqOne hrank hscale hlog hn
  dsimp only at hbudget hmarkov hqOne hscale ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := fullEntryEvent n r B B W B
  let highBad := initializationActualStrictHighSourceTailEvent n r M tau H
  let complementBad := initializationActualStrictComplementSourceTailEvent n r M tau C
  have hq : 0 < q := logarithmicTailTolerance_pos hn (D + 5)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hdeltaOne : delta ≤ 1 := by dsimp [delta, q]; linarith
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hentry : 1 - q ≤ P.real E := by
    exact (sub_le_sub_left hbudget 1).trans
      (initialization_fullEntry_measure_lower_bound_calibrated n r hB hB hW hB)
  have hhighENN : P highBad ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B B W B) +
        ENNReal.ofReal delta :=
    measure_initializationActualStrictHighSourceTailEvent_le_explicitFiniteRankBudget
      (by omega) tau B B W B hB hB hW hB hdelta hdeltaOne
  have hhigh : P.real highBad ≤ q + delta := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hhighENN
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (fullEntryGaussianFailureBudget_nonneg n r B B W B),
      ENNReal.toReal_ofReal hdelta.le] at h
    exact h.trans (add_le_add hbudget (le_refl delta))
  have hcompENN : P complementBad ≤ ENNReal.ofReal (2 * delta) +
      ENNReal.ofReal ((4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)) :=
    measure_initializationActualStrictComplementSourceTailEvent_renewalScaleCutoff
      n r (by omega) (by dsimp [r]; omega) hdelta hdeltaOne
      (by exact_mod_cast (show 1 ≤ n by omega))
  have hcomp : P.real complementBad ≤ q := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hcompENN
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * delta),
      ENNReal.toReal_ofReal (by positivity :
        0 ≤ (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20))] at h
    change P.real complementBad ≤
      2 * delta + (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) at h
    dsimp only [delta, q] at h ⊢
    linarith
  have hfirst := measureReal_inter_compl_lower_of_measure_le P E complementBad hentry hcomp
  have hsecond := measureReal_inter_compl_lower_of_measure_le P (E ∩ complementBadᶜ)
    highBad hfirst hhigh
  have hsubset : (E ∩ complementBadᶜ) ∩ highBadᶜ ⊆
      initializationPostKickStrictReferenceHilbertGoodEvent n r M B B W B tau (H + C) C := by
    intro z hz
    exact mem_initializationPostKickStrictReferenceHilbertGoodEvent_of_actualHigh_and_complement
      hz.1.1 hz.2 hz.1.2
  have hscale' : 4 * q ≤ logarithmicTailTolerance n D := by
    exact (show 4 * q ≤ logarithmicTailTolerance n (D + 4) by
      simpa only [q, show D + 4 + 1 = D + 5 by ring] using hscale.le).trans
        (logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith))
  refine ⟨(show 1 - logarithmicTailTolerance n D ≤ (1 - q - q) - (q + delta) by
    dsimp only [delta]; linarith).trans (hsecond.trans (measureReal_mono hsubset)), ?_⟩
  have hentrySum : P.real E + P.real Eᶜ = 1 :=
    probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B B W B)
  have hentryComp : P.real Eᶜ ≤ q := by linarith
  have hbadSubset : (initializationPostKickStrictProjectionChordDistanceGoodEvent
      n r M B B W B tau H C)ᶜ ⊆ Eᶜ ∪ highBad ∪ complementBad := by
    intro z hz
    by_cases he : z ∈ E
    · by_cases hh : z ∈ highBad
      · exact Or.inl (Or.inr hh)
      · by_cases hc : z ∈ complementBad
        · exact Or.inr hc
        · exact False.elim (hz ⟨⟨he, hh⟩, hc⟩)
    · exact Or.inl (Or.inl he)
  have hbad : P.real (initializationPostKickStrictProjectionChordDistanceGoodEvent
      n r M B B W B tau H C)ᶜ ≤ q + (q + delta) + q := by
    calc
      _ ≤ P.real (Eᶜ ∪ highBad ∪ complementBad) := measureReal_mono hbadSubset
      _ ≤ P.real Eᶜ + P.real highBad + P.real complementBad :=
        (measureReal_union_le _ _).trans
          (add_le_add (measureReal_union_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add hentryComp hhigh) hcomp
  exact hbad.trans ((show q + (q + delta) + q ≤ 4 * q by
    dsimp [delta]; linarith [hq.le]).trans hscale')


/-- The small-radius Hilbert shell has the same inverse-log confidence
schedule as the coarse cubic shell. All radii and failure charges are
instantiated from the existing finite-rank Gaussian and renewal tails. -/
theorem eventually_measureReal_postKickStrictReferenceHilbertGoodEvent_finiteRank_lower
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
      1 - logarithmicTailTolerance n D ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickStrictReferenceHilbertGoodEvent n r M B B W B tau
            (H + C) C) := by
  filter_upwards [eventually_measureReal_postKickStrictReference_finiteRank_shell_bounds
    hR hD] with n hn
  exact hn.1

#print axioms eventually_measureReal_postKickStrictReferenceHilbertGoodEvent_finiteRank_lower

/-- The augmented shell loses only the displayed full Hilbert-tail charge in
addition to the three charges already used for the output strict-reference
shell. -/
theorem measureReal_initializationPostKickStrictReferenceHilbertGoodEvent_lower
    {n r M : ℕ} (B A W H tau fullRadius complementRadius : ℝ)
    {entryFailure outputFailure complementFailure hilbertFailure : ℝ}
    (hgood : 1 - (entryFailure + outputFailure + complementFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
          fullRadius complementRadius))
    (hhilbert :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
      hilbertFailure) :
    1 - (entryFailure + outputFailure + complementFailure + hilbertFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius) := by
  have hinter := measureReal_inter_compl_lower_of_measure_le
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
      fullRadius complementRadius)
    (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)
    hgood hhilbert
  calc
    1 - (entryFailure + outputFailure + complementFailure + hilbertFailure) =
        (1 - (entryFailure + outputFailure + complementFailure)) - hilbertFailure := by ring
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
          fullRadius complementRadius ∩
          (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius)ᶜ) := hinter
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius) := by rfl

/-- Install the frozen-high strict-reference condition on the augmented shell.
The high-field bound is derived from the full Hilbert and strict-complement
tail exclusions, so the only independent analytic input is the effective
dimension estimate. -/
noncomputable def initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (B A W H : ℝ) (hW : 0 ≤ W)
    (dimensionBound fullRadius complementRadius : ℝ)
    (heffectiveDimension : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      finiteSourceRidgeEffectiveDimension
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target (etaKick n r expansion) e high)
        mu hmu ≤ dimensionBound) :
    InitializationPostFirstKickStrictReferenceCondition target (etaKick n r expansion) M tau mu hmu
      (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
        fullRadius complementRadius)
      dimensionBound
      (2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius))))) :=
  initializationPostKickStrictReferenceCondition_of_fullEntryTailBounds
    target hn tau expansion mu hmu B A W H hW
    (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
      fullRadius complementRadius)
    dimensionBound fullRadius complementRadius
    (fun z hz ↦ (mem_initializationPostKickStrictReferenceHilbertGoodEvent
      B A W H tau fullRadius complementRadius hz).1)
    (fun z hz ↦
      (norm_sourceInitialAmplitude_actualStrictHigh_lt_add_of_not_tails
        tau fullRadius complementRadius z
        (mem_initializationPostKickStrictReferenceHilbertGoodEvent
          B A W H tau fullRadius complementRadius hz).2.2.1
        (mem_initializationPostKickStrictReferenceHilbertGoodEvent
          B A W H tau fullRadius complementRadius hz).2.2.2).le)
    (fun z hz ↦ (mem_initializationPostKickStrictReferenceHilbertGoodEvent
      B A W H tau fullRadius complementRadius hz).2.1)
    (fun z hz ↦ (mem_initializationPostKickStrictReferenceHilbertGoodEvent
      B A W H tau fullRadius complementRadius hz).2.2.2)
    heffectiveDimension

/-- Specialize the augmented-shell constructor to the standard inverse-ridge
effective-dimension bound of the literal frozen-high candidate. -/
noncomputable def initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent_inv
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (B A W H : ℝ) (hW : 0 ≤ W)
    (fullRadius complementRadius : ℝ) :
    InitializationPostFirstKickStrictReferenceCondition target (etaKick n r expansion) M tau mu hmu
      (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
        fullRadius complementRadius)
      mu⁻¹
      (2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum +
            2 * (fullRadius + complementRadius) + complementRadius))))) :=
  initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent
    target hn tau expansion mu hmu B A W H hW mu⁻¹ fullRadius complementRadius
    (fun e high ↦
      initializationPostFirstKickStrictReferenceCandidate_effectiveDimension_le_inv
        target hn (etaKick n r expansion) mu hmu e high)

/-- The finite-rank shell supplies a strict-reference condition, half-ridge
covariance accuracy, and its probability bound for independently chosen kick,
ridge, and confidence exponents. The dimension bound here is only the coarse
inverse-ridge bound; a localized trace estimate is still needed for capture. -/
theorem eventually_exists_postKickStrictReferenceHilbertCondition_finiteRank_halfRidge
    (target : RealTrigPolynomial) (lambda p : ℝ) {R D : ℝ}
    (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 1 < n,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
      let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let mu := logarithmicTailTolerance n p
      let hmu := logarithmicTailTolerance_pos hn p
      let shell := initializationPostKickStrictReferenceHilbertGoodEvent
        n r M B B W B tau (H + C) C
      let error := 2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * C * (B + target.coefficientSum + 2 * ((H + C) + C) + C))))
      ∃ condition : InitializationPostFirstKickStrictReferenceCondition
          target (etaKick n r expansion) M tau mu hmu shell mu⁻¹ error,
        error ≤ mu / 2 ∧
          1 - logarithmicTailTolerance n D ≤
            (initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).real shell := by
  have hprob := eventually_measureReal_postKickStrictReferenceHilbertGoodEvent_finiteRank_lower
    hR hD
  have hcov := eventually_strictReferenceHilbertCovarianceError_le_half_logTail
    target lambda p hR hD
  filter_upwards [hprob, hcov] with n hp hc
  intro hn
  dsimp only
  refine ⟨initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent_inv
    target (by omega) _ _ _ (logarithmicTailTolerance_pos hn p) _ _ _ _
    (Real.sqrt_nonneg _) _ _, ?_, ?_⟩
  · exact hc
  · exact hp

#print axioms eventually_exists_postKickStrictReferenceHilbertCondition_finiteRank_halfRidge

/-- Package the usual scalar covariance budget together with the inverse-ridge
strict-reference condition.  This is the small deterministic handoff needed
by the ridge comparison: the displayed covariance error is at most `mu / 2`
whenever its four-times budget is at most `mu`. -/
theorem initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent_inv_of_covariance_budget
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion mu : ℝ) (hmu : 0 < mu)
    (B A W H : ℝ) (hW : 0 ≤ W)
    (fullRadius complementRadius : ℝ)
    (hbudget : 4 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementRadius *
        (B + target.coefficientSum +
          2 * (fullRadius + complementRadius) + complementRadius)))) ≤ mu) :
    ∃ covarianceError : ℝ,
      ∃ condition : InitializationPostFirstKickStrictReferenceCondition
        target (etaKick n r expansion) M tau mu hmu
          (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
            fullRadius complementRadius)
          mu⁻¹ covarianceError,
        covarianceError ≤ mu / 2 := by
  let covarianceError : ℝ :=
    2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementRadius *
        (B + target.coefficientSum +
          2 * (fullRadius + complementRadius) + complementRadius))))
  have herror : covarianceError ≤ mu / 2 := by
    dsimp only [covarianceError]
    linarith
  exact ⟨covarianceError,
    initializationPostKickStrictReferenceCondition_of_hilbertGoodEvent_inv
      target hn tau expansion mu hmu B A W H hW fullRadius complementRadius,
    herror⟩

/-- On the augmented shell, excluding the frozen complementary-energy event
is exactly the remaining pointwise input for the canonical component event. -/
theorem mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_mem_hilbertGoodEvent_not_frozenEnergy
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
      fullRadius complementRadius)
    (hfrozen : z ∉ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
      condition (mu / 2) (by linarith) threshold) :
    z ∈ initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
      B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
      ((fullRadius + complementRadius) / tau)
      (((n : ℝ) * A) * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum +
              2 * (fullRadius + complementRadius) + complementRadius))))) := by
  have hparts := mem_initializationPostKickStrictReferenceHilbertGoodEvent
    B A W H tau fullRadius complementRadius hz
  exact mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_fullEntry_sourceTails_not_frozenEnergy
    expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau
    hparts.1 hparts.2.2.1 hparts.2.2.2 hfrozen

/-- The final finite common event is the augmented source shell with the
frozen complementary-energy failure removed. -/
noncomputable def initializationPostKickStrictReferenceHalfRidgeGoodEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H fullRadius complementRadius threshold : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
    fullRadius complementRadius ∩
      (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition (mu / 2) (by linarith) threshold)ᶜ

/-- The augmented source shell and the frozen-energy tail splice into one
real-measure lower bound.  The four source/entry charges and the Gaussian
energy charge stay as explicit caller-provided quantities. -/
theorem measureReal_initializationPostKickStrictReferenceHalfRidgeGoodEvent_lower
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H fullRadius complementRadius threshold : ℝ)
    {sourceFailure energyFailure : ℝ}
    (hsource : 1 - sourceFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius))
    (henergy :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
          condition (mu / 2) (by linarith) threshold) ≤ energyFailure) :
    1 - (sourceFailure + energyFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
          fullRadius complementRadius threshold) := by
  have hinter := measureReal_inter_compl_lower_of_measure_le
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
    (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
      fullRadius complementRadius)
    (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
      condition (mu / 2) (by linarith) threshold)
    hsource henergy
  calc
    1 - (sourceFailure + energyFailure) = (1 - sourceFailure) - energyFailure := by ring
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius ∩
          (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
            condition (mu / 2) (by linarith) threshold)ᶜ) := hinter
    _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
          fullRadius complementRadius threshold) := by rfl

/-- Intersect a capture event already contained in full entry with the
strict-reference half-ridge event. The output, complement, Hilbert, and frozen
energy tails are charged on top of the capture event, so the shared full-entry
failure is not paid a second time. -/
theorem measureReal_inter_strictReferenceHalfRidgeGoodEvent_lower_of_subset_fullEntry
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (B A W H fullRadius complementRadius threshold : ℝ)
    (good : Set (InitializationCoordinate n r → ℝ))
    {goodFailure outputFailure complementFailure hilbertFailure energyFailure : ℝ}
    (hgood : 1 - goodFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real good)
    (hgoodEntry : good ⊆ fullEntryEvent n r B A W H)
    (houtput :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) ≤
        outputFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
        complementFailure)
    (hhilbert :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
        hilbertFailure)
    (henergy :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
          condition (mu / 2) (by linarith) threshold) ≤ energyFailure) :
    1 - (goodFailure + outputFailure + complementFailure + hilbertFailure + energyFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (good ∩ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
          fullRadius complementRadius threshold) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let outputTail := initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius
  let complementTail :=
    initializationActualStrictComplementSourceTailEvent n r M tau complementRadius
  let hilbertTail := initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius
  let energyTail := initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
    condition (mu / 2) (by linarith) threshold
  let goodOutput := good ∩ outputTailᶜ
  let goodOutputComplement := goodOutput ∩ complementTailᶜ
  let goodHilbert := goodOutputComplement ∩ hilbertTailᶜ
  let goodHalfRidge := goodHilbert ∩ energyTailᶜ
  have hgoodOutput : 1 - (goodFailure + outputFailure) ≤ μ.real goodOutput := by
    have h := measureReal_inter_compl_lower_of_measure_le μ good outputTail hgood houtput
    calc
      1 - (goodFailure + outputFailure) = (1 - goodFailure) - outputFailure := by ring
      _ ≤ μ.real goodOutput := by simpa only [goodOutput, outputTail] using h
  have hgoodOutputComplement :
      1 - (goodFailure + outputFailure + complementFailure) ≤
        μ.real goodOutputComplement := by
    have h := measureReal_inter_compl_lower_of_measure_le μ goodOutput complementTail
      hgoodOutput hcomplement
    calc
      1 - (goodFailure + outputFailure + complementFailure) =
          (1 - (goodFailure + outputFailure)) - complementFailure := by ring
      _ ≤ μ.real goodOutputComplement := by
        simpa only [goodOutputComplement, goodOutput, complementTail] using h
  have hgoodHilbert :
      1 - (goodFailure + outputFailure + complementFailure + hilbertFailure) ≤
        μ.real goodHilbert := by
    have h := measureReal_inter_compl_lower_of_measure_le μ goodOutputComplement hilbertTail
      hgoodOutputComplement hhilbert
    calc
      1 - (goodFailure + outputFailure + complementFailure + hilbertFailure) =
          (1 - (goodFailure + outputFailure + complementFailure)) - hilbertFailure := by ring
      _ ≤ μ.real goodHilbert := by
        simpa only [goodHilbert, goodOutputComplement, hilbertTail] using h
  have hgoodHalfRidge :
      1 - (goodFailure + outputFailure + complementFailure + hilbertFailure + energyFailure) ≤
        μ.real goodHalfRidge := by
    have h := measureReal_inter_compl_lower_of_measure_le μ goodHilbert energyTail
      hgoodHilbert henergy
    calc
      1 - (goodFailure + outputFailure + complementFailure + hilbertFailure + energyFailure) =
          (1 - (goodFailure + outputFailure + complementFailure + hilbertFailure)) -
            energyFailure := by ring
      _ ≤ μ.real goodHalfRidge := by
        simpa only [goodHalfRidge, goodHilbert, energyTail] using h
  have hsubset : goodHalfRidge ⊆
      good ∩ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
        fullRadius complementRadius threshold := by
    intro z hz
    rcases hz with ⟨⟨⟨⟨hg, hout⟩, hcomp⟩, hhilbert⟩, henergy⟩
    refine ⟨hg, ?_⟩
    change z ∈ initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
        fullRadius complementRadius ∧ z ∉ energyTail at ⊢
    refine ⟨?_, henergy⟩
    change z ∈ initializationPostKickStrictReferenceGoodEvent n r M B A W H tau
        fullRadius complementRadius ∧ z ∉ hilbertTail at ⊢
    refine ⟨?_, hhilbert⟩
    change z ∈ ((fullEntryEvent n r B A W H ∩ outputTailᶜ) ∩ complementTailᶜ)
    exact ⟨⟨hgoodEntry hg, hout⟩, hcomp⟩
  calc
    1 - (goodFailure + outputFailure + complementFailure + hilbertFailure + energyFailure) ≤
        μ.real goodHalfRidge := hgoodHalfRidge
    _ ≤ μ.real (good ∩ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition
        B A W H fullRadius complementRadius threshold) := measureReal_mono hsubset

/-- Every point in the finite common event lies in the canonical component
event at the deterministic target budget and the displayed source/error
budgets, once the reference map is the literal frozen-high candidate. -/
theorem mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_mem_halfRidgeGoodEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
      fullRadius complementRadius threshold) :
    z ∈ initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
      B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
      ((fullRadius + complementRadius) / tau)
      (((n : ℝ) * A) * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum +
              2 * (fullRadius + complementRadius) + complementRadius))))) := by
  exact mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_mem_hilbertGoodEvent_not_frozenEnergy
    expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau
    hz.1 hz.2

/-- Transfer the finite common-event probability lower bound to the canonical
component event by monotonicity. -/
theorem measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_halfRidgeGoodEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    {sourceFailure energyFailure : ℝ}
    (hsource : 1 - sourceFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickStrictReferenceHilbertGoodEvent n r M B A W H tau
          fullRadius complementRadius))
    (henergy :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
          condition (mu / 2) (by linarith) threshold) ≤ energyFailure) :
    1 - (sourceFailure + energyFailure) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
          B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
          ((fullRadius + complementRadius) / tau)
          (((n : ℝ) * A) * ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                (B + target.coefficientSum +
                  2 * (fullRadius + complementRadius) + complementRadius)))))) := by
  have hgood := measureReal_initializationPostKickStrictReferenceHalfRidgeGoodEvent_lower
    condition B A W H fullRadius complementRadius threshold hsource henergy
  calc
    1 - (sourceFailure + energyFailure) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
            fullRadius complementRadius threshold) := hgood
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
          B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
          ((fullRadius + complementRadius) / tau)
          (((n : ℝ) * A) * ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                (B + target.coefficientSum +
                  2 * (fullRadius + complementRadius) + complementRadius)))))) := by
      apply measureReal_mono
      intro z hz
      exact mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_mem_halfRidgeGoodEvent
        expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau hz
      exact measure_ne_top _ _

/-- A single ledger-facing theorem collecting the four source/entry charges
and the existing Gaussian complementary-energy charge. -/
theorem measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_explicit_charges
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    {entryFailure outputFailure complementFailure hilbertFailure : ℝ}
    (hentry : 1 - entryFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H))
    (houtput :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) ≤
      outputFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
      complementFailure)
    (hhilbert :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
      hilbertFailure) :
    1 - (entryFailure + outputFailure + complementFailure + hilbertFailure +
      Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
          B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
          ((fullRadius + complementRadius) / tau)
          (((n : ℝ) * A) * ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                (B + target.coefficientSum +
                  2 * (fullRadius + complementRadius) + complementRadius)))))) := by
  have hgood := measureReal_initializationPostKickStrictReferenceGoodEvent_lower
    B A W H tau fullRadius complementRadius hentry houtput hcomplement
  have hsource := measureReal_initializationPostKickStrictReferenceHilbertGoodEvent_lower
    B A W H tau fullRadius complementRadius hgood hhilbert
  have henergy := measureReal_initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent_le_exp
    condition hreference hn (mu / 2) (by linarith) threshold
  have hcomponent :=
    measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_halfRidgeGoodEvent
      expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau
      (energyFailure :=
        Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3))
      hsource henergy
  calc
    1 - (entryFailure + outputFailure + complementFailure + hilbertFailure +
        Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3)) =
        1 - ((entryFailure + outputFailure + complementFailure + hilbertFailure) +
          Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3)) := by ring
    _ ≤ _ := hcomponent

/-- Insert the canonical Hilbert--Schmidt environment charge into the complete
component-event ledger. -/
theorem measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_HSEvent_charge
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hfullRadius : 0 < fullRadius) (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    (hilbertScale : ℝ)
    {entryFailure outputFailure complementFailure hsFailure : ℝ}
    (hentry : 1 - entryFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H))
    (houtput :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) ≤
      outputFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
      complementFailure)
    (hhsFailure :
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
          (initializationSourceInitialAmplitudeL2HilbertHSEvent n r hilbertScale)ᶜ) ≤
      hsFailure) :
    1 - (entryFailure + outputFailure + complementFailure +
      (hsFailure + (1 / 3 : ℝ) * hilbertScale ^ 2 / fullRadius ^ 2) +
      Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
          B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
          ((fullRadius + complementRadius) / tau)
          (((n : ℝ) * A) * ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                (B + target.coefficientSum +
                  2 * (fullRadius + complementRadius) + complementRadius)))))) := by
  have hhilbert := measureReal_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_HSEvent
    hn hilbertScale hfullRadius hhsFailure
  exact measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_explicit_charges
    expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau
    hentry houtput hcomplement hhilbert

/- The full-entry envelope now supplies the canonical Hilbert--Schmidt
   environment charge.  Thus callers need only the existing full-entry
   failure budget; no independent analytic-tail premise is required. -/
theorem measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_fullEntry_HSEvent_charge
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hfullRadius : 0 < fullRadius) (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    {entryFailure outputFailure complementFailure : ℝ}
    (hentry : 1 - entryFailure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H))
    (houtput :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationSourceInitialAmplitudeOutputL2NormTailEvent n r fullRadius) ≤
      outputFailure)
    (hcomplement :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
      complementFailure) :
    1 - (entryFailure + outputFailure + complementFailure +
      (entryFailure + (1 / 3 : ℝ) *
        (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) ^ 2 /
          fullRadius ^ 2) +
      Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (mu / 2)⁻¹ / 3)) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent condition
          B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
          ((fullRadius + complementRadius) / tau)
          (((n : ℝ) * A) * ((r : ℝ) * W *
            (Real.sqrt (r : ℝ) * |expansion| *
              (2 * complementRadius *
                (B + target.coefficientSum +
                  2 * (fullRadius + complementRadius) + complementRadius)))))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hmap := measureReal_map_initializationSourceInitialAmplitudeL2HilbertHSEvent_compl_le_fullEntryEvent_compl
    (n := n) (r := r) hn B A W H hW
  have hcomplementEntry : μ.real (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure := by
    have hsum : μ.real (fullEntryEvent n r B A W H) +
        μ.real (fullEntryEvent n r B A W H)ᶜ = 1 :=
      probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B A W H)
    have hentry' : 1 - entryFailure ≤ μ.real (fullEntryEvent n r B A W H) := by
      simpa only [μ] using hentry
    linarith
  have hhsFailure :
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
          (initializationSourceInitialAmplitudeL2HilbertHSEvent n r
            (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)))ᶜ) ≤
      entryFailure := by
    exact hmap.trans (by simpa only [μ] using hcomplementEntry)
  exact measureReal_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_lower_of_HSEvent_charge
    expansion condition hreference hn B A W H fullRadius complementRadius threshold hfullRadius hA hW htau
    (Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)) hentry houtput hcomplement hhsFailure

/-- Once the displayed scalar ledger budget is met, the finite common event
implies the literal half-ridge ledger event pointwise. -/
theorem mem_initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent_of_mem_halfRidgeGoodEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu zeta : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (B A W H fullRadius complementRadius threshold : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (htau : 0 < tau)
    (hbudget :
      16 * (2 * target.coefficientSum ^ 2) + 8 * (mu * threshold) +
        16 * ((fullRadius + complementRadius) / tau) ^ 2 +
        16 * (((n : ℝ) * A) * ((r : ℝ) * W *
          (Real.sqrt (r : ℝ) * |expansion| *
            (2 * complementRadius *
              (B + target.coefficientSum +
                2 * (fullRadius + complementRadius) + complementRadius))))) ^ 2 +
        32 * B ^ 2 +
        8 * (|etaKick n r expansion| * (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 +
        8 * (|etaKick n r expansion| *
          ((n : ℝ) * (B + (n : ℝ) * A + target.coefficientSum))) ^ 2 ≤ zeta ^ 2 / 2)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickStrictReferenceHalfRidgeGoodEvent condition B A W H
      fullRadius complementRadius threshold) :
    z ∈ initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent condition zeta := by
  have hcomponent :=
    mem_initializationPostFirstKickStrictReferenceHalfRidgeComponentEvent_of_mem_halfRidgeGoodEvent
      expansion condition hreference hn B A W H fullRadius complementRadius threshold hA hW htau hz
  exact mem_initializationPostFirstKickStrictReferenceHalfRidgeLedgerEvent_of_memComponentEvent
    condition B A W H (2 * target.coefficientSum ^ 2) (mu * threshold)
      ((fullRadius + complementRadius) / tau)
      (((n : ℝ) * A) * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum +
              2 * (fullRadius + complementRadius) + complementRadius))))) hB hA hbudget
    hcomponent

end

end MMNNTrain
