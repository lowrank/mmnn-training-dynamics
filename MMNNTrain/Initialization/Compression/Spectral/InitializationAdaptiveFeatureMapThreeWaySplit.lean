import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickActualFeatureMap
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeThresholdSubspaces
import MMNNTrain.Initialization.Reference.InitializationActualStrictComplementSourceFiberMarkovTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFeatureMapSplitComparison

/-!
The adaptive three-way feature-map error split.

The entry argument cannot regard the actual/reference discrepancy as
conditionally Gaussian: the actual post-kick feature map depends on the
complementary amplitude.  The manuscript instead inserts an intermediate
small-sector feature map.  This file records that exact algebraic split, so
the three resulting terms can receive their proper deterministic or
conditional-Gaussian estimates separately.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Freezing both the high and small source components gives the intermediate
post-kick feature map in the adaptive comparison. -/
noncomputable def initializationPostFirstKickHighSmallFeatureMap
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r)
    (high small : InitialAmplitudeEuclideanSpace n) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e (high + small)

/-- The deterministic high-plus-small contribution to the adaptive
actual/reference feature-map error. -/
noncomputable def initializationPostFirstKickHighSmallActiveErrorField
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r)
    (high small : InitialAmplitudeEuclideanSpace n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (initializationPostFirstKickHighSmallFeatureMap target eta e high small -
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
      (high + small)

/-- The null-source contribution to the high-plus-small/reference feature
comparison.  Once high and small amplitudes are exposed, this is the sole
term to receive a conditional Gaussian estimate. -/
noncomputable def initializationPostFirstKickHighSmallNullErrorField
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r)
    (high small negligible : InitialAmplitudeEuclideanSpace n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (initializationPostFirstKickHighSmallFeatureMap target eta e high small -
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) negligible

/-- The fully adaptive map error relative to the high-plus-small candidate.
The negligible-sector comparison estimates this field deterministically. -/
noncomputable def initializationPostFirstKickActualHighSmallErrorField
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high small : InitialAmplitudeEuclideanSpace n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
    initializationPostFirstKickHighSmallFeatureMap target eta
      (nonAmplitudeEnvironmentTuple n r z) high small)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)

/-- Freezing all standardized amplitude coordinates recovers the literal
initialization sample.  This lets the adaptive three-sector argument compare
three frozen feature maps with the actual post-kick map without introducing a
second network model. -/
theorem initializationPostFirstKickStrictFrozenHighSample_eq_self
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    initializationPostFirstKickStrictFrozenHighSample
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) = z := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let a : Fin n → ℝ := initializationOutputAmplitudeVector n r z
  have hpos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hphysical : (Real.sqrt (n : ℝ))⁻¹ • EuclideanSpace.equiv (Fin n) ℝ xi = a := by
    dsimp only [xi, a]
    rw [initializationStandardizedOutputAmplitudeEuclideanVector_eq_sqrt_smul,
      (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply, smul_smul,
      inv_mul_cancel₀ hsqrt, one_smul]
  have hreconstruct : nonAmplitudeEnvironmentAmplitudeLift n r e a = z := by
    simpa only [e, a] using nonAmplitudeEnvironmentAmplitudeLift_reconstruct z
  change nonAmplitudeEnvironmentAmplitudeLift n r e
    ((Real.sqrt (n : ℝ))⁻¹ • EuclideanSpace.equiv (Fin n) ℝ xi) = z
  rw [hphysical]
  exact hreconstruct

/-- The literal actual post-kick feature map is the candidate feature map
obtained by freezing the entire standardized amplitude. -/
theorem initializationPostFirstKickOutputFeatureEuclideanSynthesis_eq_fullFrozenCandidate
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  change initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z =
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e xi
  have hfrozen : initializationPostFirstKickStrictFrozenHighSample e xi = z := by
    simpa only [e, xi] using initializationPostFirstKickStrictFrozenHighSample_eq_self hn z
  rw [← hfrozen]
  rfl

/-- If an amplitude is decomposed into high, small, and negligible sectors,
the actual/reference feature-map discrepancy splits into the two
intermediate/reference terms and the actual/intermediate term.  This is the
literal algebra behind the adaptive entry-field estimate; it makes no
probabilistic claim. -/
theorem featureMap_sub_reference_apply_threeWay_split
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (actual intermediate reference : E →L[ℝ] H)
    (high small negligible amplitude : E)
    (hamplitude : amplitude = high + small + negligible) :
    (actual - reference) amplitude =
      (intermediate - reference) (high + small) +
        (intermediate - reference) negligible +
          (actual - intermediate) amplitude := by
  rw [hamplitude]
  simp only [sub_apply, map_add]
  module

/-- The corresponding norm ledger isolates the only term that still depends
on the fully adaptive feature map.  In the intended application the first
term is controlled deterministically, the second by a conditional Gaussian
tail, and the last by a separate negligible-sector comparison. -/
theorem norm_featureMap_sub_reference_apply_threeWay_split_le
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (actual intermediate reference : E →L[ℝ] H)
    (high small negligible amplitude : E)
    (hamplitude : amplitude = high + small + negligible) :
    ‖(actual - reference) amplitude‖ ≤
      ‖(intermediate - reference) (high + small)‖ +
        ‖(intermediate - reference) negligible‖ +
          ‖(actual - intermediate) amplitude‖ := by
  rw [featureMap_sub_reference_apply_threeWay_split
    actual intermediate reference high small negligible amplitude hamplitude]
  calc
    ‖(intermediate - reference) (high + small) +
        (intermediate - reference) negligible +
          (actual - intermediate) amplitude‖ ≤
        ‖(intermediate - reference) (high + small) +
          (intermediate - reference) negligible‖ +
          ‖(actual - intermediate) amplitude‖ := norm_add_le _ _
    _ ≤ (‖(intermediate - reference) (high + small)‖ +
          ‖(intermediate - reference) negligible‖) +
          ‖(actual - intermediate) amplitude‖ :=
      by
        have hnorm : ‖(intermediate - reference) (high + small) +
            (intermediate - reference) negligible‖ ≤
            ‖(intermediate - reference) (high + small)‖ +
              ‖(intermediate - reference) negligible‖ := norm_add_le _ _
        linarith
    _ = _ := by ring

/-- The literal post-kick feature-map discrepancy has the manuscript's
three-sector form whenever the standardized amplitude is split into high,
small, and negligible source components.  The actual map is represented by
the frozen candidate at the full amplitude, the intermediate map by the
high-plus-small candidate, and the reference by the high candidate. -/
theorem initializationPostFirstKickOutputFeature_sub_frozenHigh_apply_threeWay_split
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high small negligible : InitialAmplitudeEuclideanSpace n)
    (hsplit : initializationStandardizedOutputAmplitudeEuclideanVector n r z =
      high + small + negligible) :
    (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
        (nonAmplitudeEnvironmentTuple n r z) high)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      (initializationPostFirstKickHighSmallFeatureMap target eta
        (nonAmplitudeEnvironmentTuple n r z) high small -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
          (nonAmplitudeEnvironmentTuple n r z) high) (high + small) +
        (initializationPostFirstKickHighSmallFeatureMap target eta
          (nonAmplitudeEnvironmentTuple n r z) high small -
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
            (nonAmplitudeEnvironmentTuple n r z) high) negligible +
          (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
            initializationPostFirstKickHighSmallFeatureMap target eta
              (nonAmplitudeEnvironmentTuple n r z) high small)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
  rw [initializationPostFirstKickOutputFeatureEuclideanSynthesis_eq_fullFrozenCandidate
    target hn eta z]
  exact featureMap_sub_reference_apply_threeWay_split
    (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    (initializationPostFirstKickHighSmallFeatureMap target eta
      (nonAmplitudeEnvironmentTuple n r z) high small)
    (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
      (nonAmplitudeEnvironmentTuple n r z) high)
    high small negligible
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z) hsplit

/-- The named adaptive error fields reassemble the literal actual/reference
discrepancy.  This is the entry-tail ledger used to keep the conditional
Gaussian null term separate from the two deterministic comparisons. -/
theorem initializationPostFirstKickOutputFeature_sub_frozenHigh_eq_adaptiveErrorFields
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high small negligible : InitialAmplitudeEuclideanSpace n)
    (hsplit : initializationStandardizedOutputAmplitudeEuclideanVector n r z =
      high + small + negligible) :
    (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
        (nonAmplitudeEnvironmentTuple n r z) high)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      initializationPostFirstKickHighSmallActiveErrorField target eta
        (nonAmplitudeEnvironmentTuple n r z) high small +
        initializationPostFirstKickHighSmallNullErrorField target eta
          (nonAmplitudeEnvironmentTuple n r z) high small negligible +
          initializationPostFirstKickActualHighSmallErrorField target eta z high small := by
  simpa only [initializationPostFirstKickHighSmallActiveErrorField,
    initializationPostFirstKickHighSmallNullErrorField,
    initializationPostFirstKickActualHighSmallErrorField] using
    initializationPostFirstKickOutputFeature_sub_frozenHigh_apply_threeWay_split
      target hn eta z high small negligible hsplit

/-- At a fixed environment and exposed high/small pair, a Hilbert--Schmidt
bound on the null-field map gives the standard dimension-free Gaussian Markov
tail for the middle adaptive error term.  This is deliberately a fibrewise
result: transporting it through the high/small conditional kernel still
requires the hard-projector measurability interface. -/
theorem measureReal_norm_initializationPostFirstKickHighSmallNullErrorField_ge_le_markov_of_hs
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau rho : ℝ)
    (high small : InitialAmplitudeEuclideanSpace n) {radius : ℝ}
    (hradius : 0 < radius)
    (hhs : euclideanBasisHilbertSchmidtNorm
      ((initializationPostFirstKickHighSmallFeatureMap target eta e high small -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high).comp
          (sourceNullSingularProjection e M)) ≤ rho) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖initializationPostFirstKickHighSmallNullErrorField target eta e high small
        (sourceNullSingularProjection e M
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
      (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
  let T : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    (initializationPostFirstKickHighSmallFeatureMap target eta e high small -
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high).comp
      (sourceNullSingularProjection e M)
  simpa only [T, initializationPostFirstKickHighSmallNullErrorField,
    ContinuousLinearMap.comp_apply] using
    (measureReal_norm_apply_initializationStandardizedOutputAmplitude_ge_le_markov_of_hs
      hn T rho hradius hhs)

/-- The generic split comparison applied to the frozen high-plus-small sample
is the deterministic Hilbert--Schmidt estimate for `X_s-X_ref`.  Its source
complement is exactly the small sector, so the bound has the desired small
radius rather than the full complementary Gaussian radius. -/
theorem postKickHighSmallFeatureMapHS_sub_candidate_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (expansion : ℝ)
    (e : NonAmplitudeEnvironment n r)
    (high small : InitialAmplitudeEuclideanSpace n)
    (D H E L : ℝ)
    (hD : ‖initialResidualOffsetL2 e target.eval target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e small‖ ≤ E)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSample e (high + small))).1.outerWeight k i|
        ≤ L) :
    euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickHighSmallFeatureMap target (etaKick n r expansion) e high small -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high) ≤
      L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))) := by
  let z := initializationPostFirstKickStrictFrozenHighSample e (high + small)
  have henv : nonAmplitudeEnvironmentTuple n r z = e := by
    dsimp only [z]
    exact nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample e (high + small)
  have hsplit : high + small =
      initializationStandardizedOutputAmplitudeEuclideanVector n r z := by
    dsimp only [z]
    exact
      (initializationStandardizedOutputAmplitudeEuclideanVector_postFirstKickStrictFrozenHighSample
      hn e (high + small)).symm
  have hgeneric := postKickFeatureMapHS_sub_candidate_of_split_le
      target hn expansion z high small hsplit D H E L
      (by simpa only [z,
        nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample] using hD)
      (by simpa only [z,
        nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample] using hH)
      (by simpa only [z,
        nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample] using hE)
      hL
      (by simpa only [z] using hrow)
  have hactual : initializationPostFirstKickOutputFeatureEuclideanSynthesis target
      (etaKick n r expansion) z =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) e (high + small) := by
    rw [initializationPostFirstKickOutputFeatureEuclideanSynthesis_eq_fullFrozenCandidate
      target hn (etaKick n r expansion) z, henv, ← hsplit]
  change euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) e (high + small) -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) e high) ≤ _
  rwa [hactual, henv] at hgeneric

/-- Hilbert--Schmidt control of the high-plus-small/reference map difference
immediately controls the first adaptive field. -/
theorem norm_postKickHighSmallActiveError_le_of_hs
    (target : RealTrigPolynomial) {n r : ℕ} (eta rho : ℝ)
    (e : NonAmplitudeEnvironment n r)
    (high small : InitialAmplitudeEuclideanSpace n)
    (hhs : euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickHighSmallFeatureMap target eta e high small -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) ≤ rho) :
    ‖initializationPostFirstKickHighSmallActiveErrorField target eta e high small‖ ≤
      ‖high + small‖ * rho := by
  unfold initializationPostFirstKickHighSmallActiveErrorField
  calc
    ‖(initializationPostFirstKickHighSmallFeatureMap target eta e high small -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        (high + small)‖ ≤
        ‖high + small‖ * euclideanBasisHilbertSchmidtNorm
          (initializationPostFirstKickHighSmallFeatureMap target eta e high small -
            initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) :=
      norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm _ _
    _ ≤ ‖high + small‖ * rho :=
      mul_le_mul_of_nonneg_left hhs (norm_nonneg _)

/-- The score-comparison Hilbert--Schmidt estimate yields the explicit first
adaptive field bound used in the manuscript after the high/small source norms
and row envelope have been supplied. -/
theorem norm_postKickHighSmallActiveError_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (expansion : ℝ)
    (e : NonAmplitudeEnvironment n r)
    (high small : InitialAmplitudeEuclideanSpace n)
    (D H E L : ℝ)
    (hD : ‖initialResidualOffsetL2 e target.eval target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e small‖ ≤ E)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization
        (initializationPostFirstKickStrictFrozenHighSample e (high + small))).1.outerWeight k i|
        ≤ L) :
    ‖initializationPostFirstKickHighSmallActiveErrorField target
        (etaKick n r expansion) e high small‖ ≤
      ‖high + small‖ *
        (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))) := by
  apply norm_postKickHighSmallActiveError_le_of_hs
  exact postKickHighSmallFeatureMapHS_sub_candidate_le target hn expansion e high small
    D H E L hD hH hE hL hrow

/-- Hilbert--Schmidt control of the actual/high-plus-small map difference
controls the third adaptive field, where multiplication by the full source
norm is safe because the underlying null-sector map comparison is tiny. -/
theorem norm_postKickActualHighSmallError_le_of_hs
    (target : RealTrigPolynomial) {n r : ℕ} (eta rho : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high small : InitialAmplitudeEuclideanSpace n)
    (hhs : euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
        initializationPostFirstKickHighSmallFeatureMap target eta
          (nonAmplitudeEnvironmentTuple n r z) high small) ≤ rho) :
    ‖initializationPostFirstKickActualHighSmallErrorField target eta z high small‖ ≤
      ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ * rho := by
  unfold initializationPostFirstKickActualHighSmallErrorField
  calc
    ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
        initializationPostFirstKickHighSmallFeatureMap target eta
          (nonAmplitudeEnvironmentTuple n r z) high small)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
        ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ *
          euclideanBasisHilbertSchmidtNorm
            (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
              initializationPostFirstKickHighSmallFeatureMap target eta
                (nonAmplitudeEnvironmentTuple n r z) high small) :=
      norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm _ _
    _ ≤ ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ * rho :=
      mul_le_mul_of_nonneg_left hhs (norm_nonneg _)

/-- The arbitrary-split score comparison supplies the explicit third
adaptive field bound once the negligible source radius and full source norm
are available. -/
theorem norm_postKickActualHighSmallError_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high small negligible : InitialAmplitudeEuclideanSpace n)
    (hsplit : high + small + negligible =
      initializationStandardizedOutputAmplitudeEuclideanVector n r z)
    (D H E L : ℝ)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z) (high + small)‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z) negligible‖ ≤ E)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n, ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L) :
    ‖initializationPostFirstKickActualHighSmallErrorField target
        (etaKick n r expansion) z high small‖ ≤
      ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ *
        (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))) := by
  apply norm_postKickActualHighSmallError_le_of_hs
  exact postKickFeatureMapHS_sub_candidate_of_split_le
    target hn expansion z (high + small) negligible hsplit D H E L hD hH hE hL hrow

/-- The existing source spectral projectors give the high/small/null split
used by the adaptive feature comparison. -/
theorem initializationStandardizedOutputAmplitude_sourceThreshold_threeWay_split
    {n r : ℕ} (M : ℕ) (tau : ℝ) (z : InitializationCoordinate n r → ℝ)
    (htau : 0 < tau) :
    sourceHighSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) +
      sourceSmallSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) +
        sourceNullSingularProjection (nonAmplitudeEnvironmentTuple n r z) M
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      initializationStandardizedOutputAmplitudeEuclideanVector n r z := by
  have hsum := congrArg (fun T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      InitialAmplitudeEuclideanSpace n =>
      T (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    (sourceThresholdProjections_sum_eq_id
      (nonAmplitudeEnvironmentTuple n r z) M htau)
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply] using hsum

/-- Specializing the three-way feature identity to the source spectral
projectors gives precisely the `X_s-X_ref` and `X_actual-X_s` decomposition
from the manuscript.  Quantitative estimates for the three displayed terms
remain separate analytic obligations. -/
theorem initializationPostFirstKickOutputFeature_sub_sourceHigh_apply_sourceThreshold_split
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ) (M : ℕ)
    (tau : ℝ) (htau : 0 < tau) (z : InitializationCoordinate n r → ℝ) :
    (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
        (nonAmplitudeEnvironmentTuple n r z)
        (sourceHighSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      (initializationPostFirstKickHighSmallFeatureMap target eta
        (nonAmplitudeEnvironmentTuple n r z)
        (sourceHighSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceSmallSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
          (nonAmplitudeEnvironmentTuple n r z)
          (sourceHighSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        (sourceHighSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) +
          sourceSmallSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) +
        (initializationPostFirstKickHighSmallFeatureMap target eta
          (nonAmplitudeEnvironmentTuple n r z)
          (sourceHighSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
          (sourceSmallSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
            (nonAmplitudeEnvironmentTuple n r z)
            (sourceHighSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
          (sourceNullSingularProjection (nonAmplitudeEnvironmentTuple n r z) M
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) +
          (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
            initializationPostFirstKickHighSmallFeatureMap target eta
              (nonAmplitudeEnvironmentTuple n r z)
              (sourceHighSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
              (sourceSmallSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
  exact initializationPostFirstKickOutputFeature_sub_frozenHigh_apply_threeWay_split
    target hn eta z
    (sourceHighSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    (sourceSmallSingularProjection (nonAmplitudeEnvironmentTuple n r z) M tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    (sourceNullSingularProjection (nonAmplitudeEnvironmentTuple n r z) M
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    (initializationStandardizedOutputAmplitude_sourceThreshold_threeWay_split M tau z htau).symm

end

end MMNNTrain
