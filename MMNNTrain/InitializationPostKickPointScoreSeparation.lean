import MMNNTrain.InitializationFullEntryHiddenPointCrossSeparation
import MMNNTrain.InitializationPostKickShellScalarBounds

/-!
Point geometry of the literal first hidden kick.

This is the point analogue of the compactified-chord energy bridge.  It packages
the exact finite-dimensional point-score displacement, the full-entry initial
curve cap, and the old--new separation triangle inequality used in the shell
renewal argument.  No probabilistic or analytic assumption is introduced.
-/

namespace MMNNTrain

noncomputable section

/-- The hidden curve evaluated at one source point, as a Euclidean row vector. -/
noncomputable def hiddenCurvePointEuclideanVector {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (x : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦ hiddenCoordinate fixed trainable i x)

/-- The exact initialized point score, as a Euclidean row vector. -/
noncomputable def initialHiddenKickPointScoreEuclideanVector {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x : ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦ initialHiddenKickPointScore e target a fixed x i)

theorem norm_hiddenCurvePointEuclideanVector {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (x : ℝ) :
    ‖hiddenCurvePointEuclideanVector fixed trainable x‖ =
      Real.sqrt (∑ i, (hiddenCoordinate fixed trainable i x) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [hiddenCurvePointEuclideanVector, Real.norm_eq_abs, sq_abs]

theorem norm_initialHiddenKickPointScoreEuclideanVector {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x : ℝ) :
    ‖initialHiddenKickPointScoreEuclideanVector e target a fixed x‖ =
      Real.sqrt (∑ i, (initialHiddenKickPointScore e target a fixed x i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [initialHiddenKickPointScoreEuclideanVector, Real.norm_eq_abs, sq_abs]

/-- An upper exact point-score energy bound.  This is merely a transparent
finite-sum predicate, dual to `initialHiddenKickPointScoreEnergyAtLeast`. -/
def initialHiddenKickPointScoreEnergyAtMost {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x q : ℝ) : Prop :=
  ∑ i, (initialHiddenKickPointScore e target a fixed x i) ^ 2 ≤ q

/-- The first-kick point vector is exactly its initialized value plus the
scaled exact score vector. -/
theorem initializationPostFirstKickHiddenCurvePointEuclideanVector_eq
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x : ℝ) :
    hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x =
      hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 x +
        (-Real.sqrt (r : ℝ) * expansion) •
          initialHiddenKickPointScoreEuclideanVector
            (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x := by
  ext i
  change hiddenCoordinate (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
        (etaKick n r expansion)) i x =
    hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x +
      (-Real.sqrt (r : ℝ) * expansion) *
        initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i
  have h := initialHiddenCoordinate_populationGradientStep_etaKick_sub_eq_score
    z htarget hn expansion x i
  rw [initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple] at h
  linarith

/-- The full-entry cap for an initialized point, in Euclidean norm form. -/
theorem fullEntryEvent_norm_hiddenCurvePointEuclideanVector_le
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (x : ℝ) :
    ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
      (decodeInitialization z).2 x‖ ≤
      Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) := by
  rw [norm_hiddenCurvePointEuclideanVector]
  exact Real.sqrt_le_sqrt
    (fullEntryEvent_sum_sq_decoded_hiddenCoordinate_le B A W H z hz x)

/-- A lower exact point-score energy bound gives the post-kick point norm,
after paying the initialized full-entry point cap. -/
theorem fullEntryEvent_pointScoreEnergy_lower_postKickPointNorm
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x q : ℝ)
    (hq : 0 ≤ q)
    (hscore : initialHiddenKickPointScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q) :
    Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
        Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) ≤
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
          (etaKick n r expansion)) x‖ := by
  rw [norm_hiddenCurvePointEuclideanVector]
  exact initialHiddenKickPointScoreEnergyAtLeast_firstKick_hiddenPointEnergy_sqrt_lower
    z htarget hn expansion x q ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) hq
    (fullEntryEvent_sum_sq_decoded_hiddenCoordinate_le B A W H z hz x) hscore

/-- An upper exact point-score energy bound gives the matching post-kick point
norm upper bound on the full-entry event. -/
theorem fullEntryEvent_pointScoreEnergy_upper_postKickPointNorm
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x q : ℝ)
    (hscore : initialHiddenKickPointScoreEnergyAtMost
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q) :
    ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
        (etaKick n r expansion)) x‖ ≤
      Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) +
        Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q := by
  let initial := hiddenCurvePointEuclideanVector (decodeInitialization z).1
    (decodeInitialization z).2 x
  let score := initialHiddenKickPointScoreEuclideanVector
    (nonAmplitudeEnvironmentTuple n r z) target
    (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x
  have hinitial : ‖initial‖ ≤
      Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) := by
    simpa only [initial] using
      fullEntryEvent_norm_hiddenCurvePointEuclideanVector_le B A W H z hz x
  have hscoreRoot : ‖score‖ ≤ Real.sqrt q := by
    rw [norm_initialHiddenKickPointScoreEuclideanVector]
    exact Real.sqrt_le_sqrt hscore
  rw [initializationPostFirstKickHiddenCurvePointEuclideanVector_eq
    z htarget hn expansion x]
  calc
    ‖initial + (-Real.sqrt (r : ℝ) * expansion) • score‖ ≤
        ‖initial‖ + ‖(-Real.sqrt (r : ℝ) * expansion) • score‖ := norm_add_le _ _
    _ = ‖initial‖ + Real.sqrt (r : ℝ) * |expansion| * ‖score‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) +
        Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q := by
      gcongr

/-- Full entry plus a point-score lower bound separates every new point at
`x` from every initialized point at `y`.  This is the norm-level manuscript
old--new separation inequality. -/
theorem fullEntryEvent_pointScoreEnergy_lower_oldNewSeparation
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (expansion x y q : ℝ)
    (hq : 0 ≤ q)
    (hscore : initialHiddenKickPointScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q) :
    Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
        2 * Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) ≤
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
            (etaKick n r expansion)) x -
        hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 y‖ := by
  let post := hiddenCurvePointEuclideanVector (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
      (etaKick n r expansion)) x
  let old := hiddenCurvePointEuclideanVector (decodeInitialization z).1
    (decodeInitialization z).2 y
  have hmargin :
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
          2 * Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) ≤
        Real.sqrt (∑ i, (post i - old i) ^ 2) := by
    by_cases hm : 0 ≤ Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
        2 * Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2)
    · have hpostEnergy :=
        fullEntryEvent_initialHiddenKickPointScoreEnergyAtLeast_firstKick_crossPointEnergy_lower
          B A W H z hz htarget hn expansion x y q hq hscore hm
      have hsqrt := Real.sqrt_le_sqrt hpostEnergy
      rw [Real.sqrt_sq hm] at hsqrt
      simpa only [post, old, hiddenCurvePointEuclideanVector] using hsqrt
    · exact le_trans (le_of_not_ge hm) (Real.sqrt_nonneg _)
  have hnorm : ‖post - old‖ = Real.sqrt (∑ i, (post i - old i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [post, old, hiddenCurvePointEuclideanVector, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact hmargin

/-- The manuscript shell dominance turns the preceding cross-point estimate
into the normalized old--new separation scale.  The hypotheses `hkick` and
`hold` are exactly the normalized point-score lower bound and full-entry curve
cap supplied by the surrounding good event. -/
theorem fullEntryEvent_pointScoreEnergy_lower_oldNewSeparation_shellScale
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion x y q Lambda s : ℝ) (hq : 0 ≤ q)
    (hscore : initialHiddenKickPointScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s) :
    Lambda / (2 * s ^ 2) ≤
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
            (etaKick n r expansion)) x -
        hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) := by
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hsqrtpos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrpos
  have hraw := fullEntryEvent_pointScoreEnergy_lower_oldNewSeparation
    B A W H z hz htarget hn expansion x y q hq hscore
  have hdiv := div_le_div_of_nonneg_right hraw (le_of_lt hsqrtpos)
  have hscalar := shellScale_half_div_sq_le_kick_sub_two_old
    hs hLambda hkick hold hold
  have hrearrange :
      (Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
          2 * Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2)) /
          Real.sqrt (r : ℝ) =
        Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ) -
          Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
            Real.sqrt (r : ℝ) -
          Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
            Real.sqrt (r : ℝ) := by
    field_simp [ne_of_gt hsqrtpos]
    ring
  rw [hrearrange] at hdiv
  exact hscalar.trans hdiv

/-- Uniform shell-event packaging: one uniform point-score certificate and
the full-entry cap separate the entire new curve from the entire old curve. -/
theorem fullEntryEvent_uniformPointScoreEnergy_lower_oldNewSeparation_shellScale
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion q Lambda s : ℝ) (hq : 0 ≤ q)
    (hscore : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Lambda / (2 * s ^ 2) ≤
        ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
              (etaKick n r expansion)) x -
          hiddenCurvePointEuclideanVector (decodeInitialization z).1
            (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) := by
  intro x hx y _hy
  exact fullEntryEvent_pointScoreEnergy_lower_oldNewSeparation_shellScale
    B A W H z hz htarget hn hr expansion x y q Lambda s hq (hscore x hx)
      hs hLambda hkick hold

end

end MMNNTrain
