import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceHighSourceErrorBound
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceFiniteRankTail
import MMNNTrain.Initialization.Reference.InitializationPositiveStrictCutoffComplementTail
import MMNNTrain.Initialization.Trajectory.InitializationRenewalScalePositiveStrictCutoffTail
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskStrictLocalizedSharpTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickStrictProjectionAnalyticKernelEvent
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedAmplitudeNormBound

/-!
# Shell-local charge for the strict-high map discrepancy

The same actual/reference feature-map Hilbert--Schmidt estimate controls its
action on either projected source block.  This module records the high-block
bound and charges the event that either block error exceeds a caller-supplied
cap.  The scalar inequality putting the displayed source/row schedule below
that cap remains an explicit premise; no TeX-scale calibration is asserted.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The actual-minus-frozen-high feature-map discrepancy applied to the
literal strict-high source vector. -/
noncomputable def initializationPostFirstKickStrictHighBlockMapError
    (target : RealTrigPolynomial) {n r M : ℕ} (expansion tau : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  let e := nonAmplitudeEnvironmentTuple n r z
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high := (sourceActualCompressionStrictHighProjectionMatrix
    (M := M) e tau).toEuclideanLin xi
  (initializationPostFirstKickOutputFeatureEuclideanSynthesis target
      (etaKick n r expansion) z -
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target
      (etaKick n r expansion) e high) high

/-- Explicit map-error scale: `r * W` is the outer-row `ell¹` envelope,
`highRadius` and `complementRadius` are the two source radii, and `n*A` is
the standardized-amplitude norm cap from full entry. -/
noncomputable def initializationPostFirstKickStrictReferenceMapErrorScale
    {n r : ℕ} (target : RealTrigPolynomial) (expansion B A W highRadius
      complementRadius : ℝ) : ℝ :=
  ((n : ℝ) * A) * ((r : ℝ) * W *
    (Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementRadius *
        (B + target.coefficientSum + 2 * highRadius + complementRadius))))

/-- Sharper scale for the strict-high block alone: its prefactor is the
finite-rank amplitude radius, not the full-entry `n * A` bound. -/
noncomputable def initializationPostFirstKickStrictHighMapErrorScale
    {n r : ℕ} (target : RealTrigPolynomial) (expansion B W highRadius
      complementRadius amplitudeRadius : ℝ) : ℝ :=
  amplitudeRadius * ((r : ℝ) * W *
      (Real.sqrt (r : ℝ) * |expansion| *
      (2 * complementRadius *
        (B + target.coefficientSum + 2 * highRadius + complementRadius))))

/-- Full entry and the two source-radius events control the high-block
map discrepancy by the same scale as the complementary discrepancy.  The
small source radius enters the map difference; the high source radius enters
its frozen-curve envelope. -/
theorem norm_initializationPostFirstKickStrictHighBlockMapError_le_of_sourceTails
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0)
    (expansion tau : ℝ) (z : InitializationCoordinate n r → ℝ)
    (B A W H highRadius complementRadius : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (hhighTail : z ∉ initializationActualStrictHighSourceTailEvent
      n r M tau highRadius)
    (hcomplementTail : z ∉ initializationActualStrictComplementSourceTailEvent
      n r M tau complementRadius) :
    ‖initializationPostFirstKickStrictHighBlockMapError (n := n) (r := r) (M := M)
        target expansion tau z‖ ≤
      initializationPostFirstKickStrictReferenceMapErrorScale (n := n) (r := r)
        target expansion B A W
        highRadius complementRadius := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high : InitialAmplitudeEuclideanSpace n :=
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
  have hD : ‖initialResidualOffsetL2 e target.eval target.continuous_eval‖ ≤
      B + target.coefficientSum :=
    target.norm_initialResidualOffsetL2_le_fullEntry B A W H z hentry
  have hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖ ≤
      highRadius := by
    have htail := hhighTail
    change ¬ highRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      e ((sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin
        xi)‖ at htail
    exact (lt_of_not_ge htail).le
  have hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤
      complementRadius := by
    have htail := hcomplementTail
    change ¬ complementRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      e (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ at htail
    exact (lt_of_not_ge htail).le
  have hxi : ‖xi‖ ≤ (n : ℝ) * A :=
    norm_initializationStandardizedOutputAmplitudeEuclideanVector_le z hA
      (fun k ↦ (fullEntryEvent_decoded_outputBlock_bounds B A W H z hentry).2 k)
  have hhigh : ‖high‖ ≤ (n : ℝ) * A := by
    exact (norm_sourceActualCompressionStrictHighProjection_apply_le e tau xi).trans hxi
  have hL : 0 ≤ (r : ℝ) * W := mul_nonneg (Nat.cast_nonneg _) hW
  have hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ (r : ℝ) * W := by
    intro k
    calc
      (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤
          ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hentry k i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmap :=
    euclideanBasisHilbertSchmidtNorm_initializationPostFirstKickOutputFeature_sub_candidate_le
      target hn tau expansion z (B + target.coefficientSum) highRadius complementRadius
      ((r : ℝ) * W) hD hH hE hL hrow
  have hfactor : 0 ≤ (r : ℝ) * W *
      (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius))) := by
    have hD0 : 0 ≤ B + target.coefficientSum := (norm_nonneg _).trans hD
    have hH0 : 0 ≤ highRadius := (norm_nonneg _).trans hH
    have hE0 : 0 ≤ complementRadius := (norm_nonneg _).trans hE
    positivity
  change ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target
      (etaKick n r expansion) z -
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target
      (etaKick n r expansion) e high) high‖ ≤ _
  calc
    _ ≤ ‖high‖ * euclideanBasisHilbertSchmidtNorm
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target
          (etaKick n r expansion) z -
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target
            (etaKick n r expansion) e high) :=
      norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm _ _
    _ ≤ ‖high‖ * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius)))) :=
      mul_le_mul_of_nonneg_left hmap (norm_nonneg _)
    _ ≤ ((n : ℝ) * A) * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius)))) :=
      mul_le_mul_of_nonneg_right hhigh hfactor
    _ = _ := rfl

/-- The strict-high map discrepancy admits a sharper bound when its exposed
finite-rank Gaussian amplitude is controlled directly. Full entry is needed
for the residual and outer-row envelopes, while the two source-tail events
control the hidden-coordinate comparison. -/
theorem norm_initializationPostFirstKickStrictHighBlockMapError_le_of_sourceTails_and_amplitudeBound
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0)
    (expansion tau : ℝ) (z : InitializationCoordinate n r → ℝ)
    (B A W H highRadius complementRadius amplitudeRadius : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (hhighTail : z ∉ initializationActualStrictHighSourceTailEvent
      n r M tau highRadius)
    (hcomplementTail : z ∉ initializationActualStrictComplementSourceTailEvent
      n r M tau complementRadius)
    (hamplitude : ‖(sourceActualCompressionStrictHighProjectionMatrix
      (M := M) (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ amplitudeRadius) :
    ‖initializationPostFirstKickStrictHighBlockMapError (n := n) (r := r) (M := M)
        target expansion tau z‖ ≤
      initializationPostFirstKickStrictHighMapErrorScale (n := n) (r := r)
        target expansion B W highRadius complementRadius amplitudeRadius := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high : InitialAmplitudeEuclideanSpace n :=
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
  have hamplitude' : ‖high‖ ≤ amplitudeRadius := by
    simpa only [e, xi, high] using hamplitude
  have hD : ‖initialResidualOffsetL2 e target.eval target.continuous_eval‖ ≤
      B + target.coefficientSum :=
    target.norm_initialResidualOffsetL2_le_fullEntry B A W H z hentry
  have hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖ ≤
      highRadius := by
    have htail := hhighTail
    change ¬ highRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      e ((sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin
        xi)‖ at htail
    exact (lt_of_not_ge htail).le
  have hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤
      complementRadius := by
    have htail := hcomplementTail
    change ¬ complementRadius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      e (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ at htail
    exact (lt_of_not_ge htail).le
  have hL : 0 ≤ (r : ℝ) * W := mul_nonneg (Nat.cast_nonneg _) hW
  have hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ (r : ℝ) * W := by
    intro k
    calc
      (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤
          ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hentry k i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmap :=
    euclideanBasisHilbertSchmidtNorm_initializationPostFirstKickOutputFeature_sub_candidate_le
      target hn tau expansion z (B + target.coefficientSum) highRadius complementRadius
      ((r : ℝ) * W) hD hH hE hL hrow
  have hfactor : 0 ≤ (r : ℝ) * W *
      (Real.sqrt (r : ℝ) * |expansion| *
        (2 * complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius))) := by
    have hD0 : 0 ≤ B + target.coefficientSum := (norm_nonneg _).trans hD
    have hH0 : 0 ≤ highRadius := (norm_nonneg _).trans hH
    have hE0 : 0 ≤ complementRadius := (norm_nonneg _).trans hE
    positivity
  have hamp0 : 0 ≤ amplitudeRadius := (norm_nonneg _).trans hamplitude'
  change ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target
      (etaKick n r expansion) z -
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target
      (etaKick n r expansion) e high) high‖ ≤ _
  calc
    _ ≤ ‖high‖ * euclideanBasisHilbertSchmidtNorm
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target
          (etaKick n r expansion) z -
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target
            (etaKick n r expansion) e high) :=
      norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm _ _
    _ ≤ amplitudeRadius * ((r : ℝ) * W *
        (Real.sqrt (r : ℝ) * |expansion| *
          (2 * complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius)))) := by
      calc
        _ ≤ amplitudeRadius * euclideanBasisHilbertSchmidtNorm
            (initializationPostFirstKickOutputFeatureEuclideanSynthesis target
              (etaKick n r expansion) z -
              initializationPostFirstKickStrictReferenceCandidateFeatureMap target
                (etaKick n r expansion) e high) :=
          mul_le_mul_of_nonneg_right hamplitude' (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hmap hamp0
    _ = initializationPostFirstKickStrictHighMapErrorScale (n := n) (r := r)
        target expansion B W highRadius complementRadius amplitudeRadius := rfl

/-- Charge both reference-map errors at an arbitrary strict cutoff.  The
finite-rank Gaussian event bounds the projected amplitude directly, so full
entry is charged once (rather than again through a separately packaged
high-source tail).  The complement-source tail is left as an explicit input
so this ledger can be instantiated at the renewal-scale cutoff. -/
theorem measure_initializationPostFirstKickStrictReferenceBlockMapError_badEvent_inter_shell_le_of_finiteRankAmplitude_and_complementTail
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (delta errorCap B A W H complementRadius : ℝ)
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hscalar : initializationPostFirstKickStrictReferenceMapErrorScale (n := n) (r := r)
      target expansion B A W
      (initializationStrictHighFiniteRankGaussianSourceRadius r M W delta)
      complementRadius ≤ errorCap)
    {complementFailure : ℝ≥0∞}
    (hcomplementTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
          complementFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (({z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
            (n := n) (r := r) (M := M) target expansion tau z‖} ∪
          {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError condition z‖}) ∩
          shell) ≤
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal delta) + complementFailure := by
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
  let amplitudeRadius := initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let entryBad := (fullEntryEvent n r B A W H)ᶜ
  let q : ℝ := (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
    (Real.log delta⁻¹ + 1 / 2)
  let high := fun z : InitializationCoordinate n r → ℝ ↦
    (sourceActualCompressionStrictHighProjectionMatrix
      (M := M) (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let amplitudeBad := {z | q ≤ ‖high z‖ ^ 2}
  let complementBad := initializationActualStrictComplementSourceTailEvent
    n r M tau complementRadius
  let highMapBad := {z | errorCap <
    ‖initializationPostFirstKickStrictHighBlockMapError (n := n) (r := r) (M := M)
      target expansion tau z‖}
  let complementMapBad := {z | errorCap <
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖}
  have hscalar' : initializationPostFirstKickStrictReferenceMapErrorScale (n := n) (r := r)
      target expansion B A W highRadius complementRadius ≤ errorCap := by
    simpa only [highRadius] using hscalar
  have hq : 0 ≤ q := by
    dsimp only [q]
    have hinv : (1 : ℝ) ≤ delta⁻¹ := (one_le_inv₀ hdelta).2 hdeltaOne
    have hlog : 0 ≤ Real.log delta⁻¹ := Real.log_nonneg hinv
    positivity
  have hampRadiusNonneg : 0 ≤ amplitudeRadius := by
    unfold amplitudeRadius initializationStrictHighFiniteRankGaussianAmplitudeRadius
    exact Real.sqrt_nonneg _
  have hampRadiusSq : amplitudeRadius ^ 2 = q := by
    unfold amplitudeRadius initializationStrictHighFiniteRankGaussianAmplitudeRadius
    dsimp only [q]
    exact Real.sq_sqrt hq
  have hsourceScale :
      Real.sqrt (1 + (r : ℝ) * W ^ 2) * amplitudeRadius < highRadius := by
    unfold highRadius initializationStrictHighFiniteRankGaussianSourceRadius
    dsimp only [amplitudeRadius]
    linarith
  have hentryTail : μ entryBad ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) := by
    simpa only [μ, entryBad] using
      measure_fullEntryEvent_compl_le_gaussianBudget n r B A W H hB hA hW hH
  have hampTail : μ amplitudeBad ≤ ENNReal.ofReal delta := by
    simpa only [μ, amplitudeBad, q, high] using
      measure_initializationActualStrictHighAmplitude_norm_sq_ge_of_failureBudget
        (r := r) (M := M) hn tau hdelta
  have hsubset : (highMapBad ∪ complementMapBad) ∩ shell ⊆
      ((entryBad ∪ amplitudeBad) ∪ complementBad) := by
    intro z hz
    by_contra hnot
    have hnot' : (z ∉ entryBad ∧ z ∉ amplitudeBad) ∧ z ∉ complementBad := by
      simpa only [entryBad, amplitudeBad, complementBad, Set.mem_union, not_or] using hnot
    have hentry : z ∈ fullEntryEvent n r B A W H := by
      have hnotEntry : z ∉ (fullEntryEvent n r B A W H)ᶜ := hnot'.1.1
      exact not_not.mp hnotEntry
    have hsmall : ‖high z‖ ^ 2 < q := lt_of_not_ge hnot'.1.2
    have hhighNorm : ‖high z‖ ≤ amplitudeRadius := by
      apply (sq_le_sq₀ (norm_nonneg _) hampRadiusNonneg).mp
      rw [hampRadiusSq]
      exact hsmall.le
    have hsource := fullEntryEvent_norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_le
      hn B A W H z hentry (high z) hW
    have hfactor : 0 ≤ Real.sqrt (1 + (r : ℝ) * W ^ 2) := Real.sqrt_nonneg _
    have hhighSource :
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z) (high z)‖ < highRadius := by
      exact (hsource.trans
        (mul_le_mul_of_nonneg_left hhighNorm hfactor)).trans_lt hsourceScale
    have hhighNot : z ∉ initializationActualStrictHighSourceTailEvent n r M tau highRadius := by
      change ¬ highRadius ≤
        ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z) (high z)‖
      exact not_le_of_gt hhighSource
    have hcomplementNot : z ∉
        initializationActualStrictComplementSourceTailEvent n r M tau complementRadius :=
      hnot'.2
    rcases hz.1 with hhighError | hcomplementError
    · have hhighError' : errorCap <
          ‖initializationPostFirstKickStrictHighBlockMapError (n := n) (r := r) (M := M)
            target expansion tau z‖ := by
        simpa only [highMapBad, Set.mem_setOf_eq] using hhighError
      have hbound := norm_initializationPostFirstKickStrictHighBlockMapError_le_of_sourceTails
        (n := n) (r := r) (M := M) target hn expansion tau z B A W H highRadius
        complementRadius hA hW hentry hhighNot hcomplementNot
      have hbound' : ‖initializationPostFirstKickStrictHighBlockMapError (n := n) (r := r)
          (M := M) target expansion tau z‖ ≤ errorCap := hbound.trans hscalar'
      exact (not_lt_of_ge hbound') hhighError'
    · have hcomplementError' : errorCap <
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖ := by
        simpa only [complementMapBad, Set.mem_setOf_eq] using hcomplementError
      have hbound :=
        norm_initializationPostFirstKickStrictComplementFieldError_le_of_highSourceTails
          expansion condition hreference hn B A W H highRadius complementRadius hA hW z hentry
          hhighNot hcomplementNot
      have hbound' : ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤
          errorCap := hbound.trans hscalar'
      exact (not_lt_of_ge hbound') hcomplementError'
  calc
    μ ((highMapBad ∪ complementMapBad) ∩ shell) ≤
        μ ((entryBad ∪ amplitudeBad) ∪ complementBad) := measure_mono hsubset
    _ ≤ (μ entryBad + μ amplitudeBad) + μ complementBad := by
      calc
        μ ((entryBad ∪ amplitudeBad) ∪ complementBad) ≤
            μ (entryBad ∪ amplitudeBad) + μ complementBad := measure_union_le _ _
        _ ≤ (μ entryBad + μ amplitudeBad) + μ complementBad := by
          exact add_le_add_left (measure_union_le _ _) (μ complementBad)
    _ ≤ (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          ENNReal.ofReal delta) + complementFailure :=
      add_le_add (add_le_add hentryTail hampTail) hcomplementTail

/-- Paper-scale specialization of the amplitude/complement ledger.  It uses
the renewal cutoff and its `n^(-1/10)` complement-source radius, while paying
the strict-complement Markov tail at the matching `n^(-1/20)` scale. -/
theorem measure_initializationPostFirstKickStrictReferenceBlockMapError_badEvent_inter_shell_le_of_renewalScaleCutoff
    {n r : ℕ} {target : RealTrigPolynomial} {mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (expansion : ℝ) (hn : n ≠ 0) (hr : r ≠ 0)
    (delta errorCap B A W H : ℝ) (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (condition : InitializationPostFirstKickStrictReferenceCondition target
      (etaKick n r expansion)
      (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20))
      (renewalScalePositiveStrictCutoff n r
        (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)))
      mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hscalar : initializationPostFirstKickStrictReferenceMapErrorScale (n := n) (r := r)
      target expansion B A W
      (initializationStrictHighFiniteRankGaussianSourceRadius r
        (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)) W delta)
      ((n : ℝ) ^ (-(1 : ℝ) / 10)) ≤ errorCap) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (({z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError
            (n := n) (r := r)
            (M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20))
            target expansion (renewalScalePositiveStrictCutoff n r
              (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20))) z‖} ∪
          {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError condition z‖}) ∩
          shell) ≤
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal delta) +
        (ENNReal.ofReal (2 * delta) +
          ENNReal.ofReal ((4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20))) := by
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let complementRadius := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hone : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hcomplementTail : μ
      (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
      ENNReal.ofReal (2 * delta) +
        ENNReal.ofReal ((4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)) := by
    simpa only [μ, M, tau, complementRadius] using
      measure_initializationActualStrictComplementSourceTailEvent_renewalScaleCutoff
        n r hn hr hdelta hdeltaOne hone
  have hgeneric :=
    measure_initializationPostFirstKickStrictReferenceBlockMapError_badEvent_inter_shell_le_of_finiteRankAmplitude_and_complementTail
      (n := n) (r := r) (M := M) (tau := tau) (mu := mu) (hmu := hmu)
      (shell := shell) (dimensionBound := dimensionBound)
      (covarianceError := covarianceError) expansion condition hreference hn delta errorCap B A W H
      complementRadius hdelta hdeltaOne hB hA hW hH
      (by simpa only [M, complementRadius] using hscalar) hcomplementTail
  simpa only [μ, M, tau, complementRadius] using hgeneric

/-- On the selected positive-cutoff source schedule, the event that either
the strict-high or strict-complement actual/reference map discrepancy exceeds
`errorCap`, intersected with the declared shell, is charged by full entry and
the existing finite-rank/complement source tails.  The caller must supply the
displayed scalar-scale inequality; this theorem does not prove it eventually
or identify `errorCap` with a manuscript power. -/
theorem measure_initializationPostFirstKickStrictReferenceBlockMapError_badEvent_inter_shell_le
    {n r : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion mu : ℝ) (hmu : 0 < mu)
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (delta errorCap B A W H : ℝ)
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (condition : InitializationPostFirstKickStrictReferenceCondition target
      (etaKick n r expansion)
      (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20))
      (positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20))
      mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hscalar : initializationPostFirstKickStrictReferenceMapErrorScale (n := n) (r := r)
      target expansion B A W
      (initializationStrictHighFiniteRankGaussianSourceRadius
        r (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)) W delta)
      (1 / (n : ℝ) ^ 10) ≤ errorCap) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (({z | errorCap < ‖initializationPostFirstKickStrictHighBlockMapError (n := n) (r := r)
            (M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)) target expansion
            (positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20)) z‖} ∪
          {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError condition z‖}) ∩
          shell) ≤
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          ENNReal.ofReal delta)) +
        (ENNReal.ofReal (2 * delta) +
          ENNReal.ofReal ((4 / 3 : ℝ) / (n : ℝ) ^ 20)) := by
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20)
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M W delta
  let complementRadius := 1 / (n : ℝ) ^ 10
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let entryBad := (fullEntryEvent n r B A W H)ᶜ
  let highBad := initializationActualStrictHighSourceTailEvent n r M tau highRadius
  let complementBad := initializationActualStrictComplementSourceTailEvent
    n r M tau complementRadius
  let highMapBad := {z | errorCap <
    ‖initializationPostFirstKickStrictHighBlockMapError (n := n) (r := r) (M := M)
      target expansion tau z‖}
  let complementMapBad := {z | errorCap <
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖}
  have hscalar' : initializationPostFirstKickStrictReferenceMapErrorScale (n := n) (r := r)
      target expansion B A W highRadius complementRadius ≤ errorCap := by
    simpa only [M, highRadius, complementRadius] using hscalar
  have hentryTail : μ entryBad ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) := by
    simpa only [μ, entryBad] using
      measure_fullEntryEvent_compl_le_gaussianBudget n r B A W H hB hA hW hH
  have hhighTail : μ highBad ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal delta := by
    simpa only [μ, highBad, M, tau, highRadius] using
      measure_initializationActualStrictHighSourceTailEvent_le_explicitFiniteRankBudget
        (n := n) (r := r) (M := M) hn tau B A W H hB hA hW hH hdelta hdeltaOne
  have hcomplementTail : μ complementBad ≤
      ENNReal.ofReal (2 * delta) +
        ENNReal.ofReal ((4 / 3 : ℝ) / (n : ℝ) ^ 20) := by
    simpa only [μ, complementBad, M, tau, complementRadius] using
      measure_initializationActualStrictComplementSourceTailEvent_positiveCutoff_sharp
        n r hn hr hdelta hdeltaOne
  have hsubset : (highMapBad ∪ complementMapBad) ∩ shell ⊆
      (entryBad ∪ highBad) ∪ complementBad := by
    intro z hz
    by_contra hnot
    have hnot' : (z ∉ entryBad ∧ z ∉ highBad) ∧ z ∉ complementBad := by
      simpa only [entryBad, highBad, complementBad, Set.mem_union, not_or] using hnot
    have hentry : z ∈ fullEntryEvent n r B A W H := by
      have hnotEntry : z ∉ (fullEntryEvent n r B A W H)ᶜ := hnot'.1.1
      exact not_not.mp hnotEntry
    have hhighNot : z ∉ initializationActualStrictHighSourceTailEvent n r M tau highRadius :=
      hnot'.1.2
    have hcomplementNot : z ∉
        initializationActualStrictComplementSourceTailEvent n r M tau complementRadius :=
      hnot'.2
    rcases hz.1 with hhighError | hcomplementError
    · have hhighError' : errorCap <
          ‖initializationPostFirstKickStrictHighBlockMapError (n := n) (r := r) (M := M)
            target expansion tau z‖ := by
        simpa only [highMapBad, Set.mem_setOf_eq] using hhighError
      have hbound := norm_initializationPostFirstKickStrictHighBlockMapError_le_of_sourceTails
        (n := n) (r := r) (M := M) target hn expansion tau z B A W H highRadius complementRadius
        hA hW hentry
        hhighNot hcomplementNot
      have hbound' : ‖initializationPostFirstKickStrictHighBlockMapError (n := n) (r := r)
          (M := M) target expansion tau z‖ ≤ errorCap := hbound.trans hscalar'
      exact (not_lt_of_ge hbound') hhighError'
    · have hcomplementError' : errorCap <
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖ := by
        simpa only [complementMapBad, Set.mem_setOf_eq] using hcomplementError
      have hbound :=
        norm_initializationPostFirstKickStrictComplementFieldError_le_of_highSourceTails
        expansion condition hreference hn B A W H highRadius complementRadius hA hW z hentry
        hhighNot hcomplementNot
      have hbound' : ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤
          errorCap := hbound.trans hscalar'
      exact (not_lt_of_ge hbound') hcomplementError'
  calc
    μ ((highMapBad ∪ complementMapBad) ∩ shell) ≤
        μ ((entryBad ∪ highBad) ∪ complementBad) := measure_mono hsubset
    _ ≤ (μ entryBad + μ highBad) + μ complementBad := by
      calc
        μ ((entryBad ∪ highBad) ∪ complementBad) ≤
            μ (entryBad ∪ highBad) + μ complementBad := measure_union_le _ _
        _ ≤ (μ entryBad + μ highBad) + μ complementBad :=
          calc
            μ (entryBad ∪ highBad) + μ complementBad =
                μ complementBad + μ (entryBad ∪ highBad) := by ac_rfl
            _ ≤ μ complementBad + (μ entryBad + μ highBad) :=
              add_le_add_right (measure_union_le _ _) _
            _ = (μ entryBad + μ highBad) + μ complementBad := by ac_rfl
    _ ≤ (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
            ENNReal.ofReal delta)) +
        (ENNReal.ofReal (2 * delta) +
          ENNReal.ofReal ((4 / 3 : ℝ) / (n : ℝ) ^ 20)) :=
      add_le_add (add_le_add hentryTail hhighTail) hcomplementTail

end

end MMNNTrain
