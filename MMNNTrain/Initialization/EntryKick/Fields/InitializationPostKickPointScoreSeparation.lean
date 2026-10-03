import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryHiddenPointCrossSeparation
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickShellScalarBounds
import MMNNTrain.Initialization.Fields.Score.InitializationInitialCurveEnvelopeTailBridge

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

/-- The order-zero part of the initialized physical-curve envelope controls
the actual old point vector.  Unlike the full-entry estimate above, this
bound is independent of the ambient dimension factor `(n+1)`. -/
theorem initializationInitialCurveEnvelopeGoodEvent_norm_hiddenCurvePointEuclideanVector_le
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N) (hr : r ≠ 0) (hτ : 0 ≤ energyBound)
    (hanchor : 0 ≤ anchorBound) (hnode : 0 ≤ nodeBound)
    (hz : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
      (decodeInitialization z).2 x‖ ≤
      Real.sqrt (r : ℝ) * (anchorBound + nodeBound +
        (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N)) := by
  let E := anchorBound + nodeBound +
    (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hcoordinate (i : Fin r) :
      |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x| ≤ E := by
    have hi := initializationInitialCurveEnvelopeGoodEvent_physicalOrderZero_abs_le
      hN hτ hz hanchor hnode i hx
    simpa only [iteratedDerivWithin_zero] using hi
  rw [norm_hiddenCurvePointEuclideanVector]
  have henergy :
      ∑ i, (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i x) ^ 2 ≤ (r : ℝ) * E ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin r, E ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hsquare := (sq_le_sq₀ (abs_nonneg _) hE).2 (hcoordinate i)
        simpa only [sq_abs] using hsquare
      _ = (r : ℝ) * E ^ 2 := by simp
  calc
    _ ≤ Real.sqrt ((r : ℝ) * E ^ 2) := Real.sqrt_le_sqrt henergy
    _ = Real.sqrt (r : ℝ) * E := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hE]
    _ = _ := by rfl

/-- Point-score displacement plus the order-zero envelope gives normalized
old/new separation.  The old curve cap is derived from the envelope event;
the caller supplies only the scheduled scalar comparison `E ≤ s`. -/
theorem initializationInitialCurveEnvelopeGoodEvent_pointScoreEnergy_lower_oldNewSeparation_shellScale
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N) (hr : r ≠ 0) (hτ : 0 ≤ energyBound)
    (hanchor : 0 ≤ anchorBound) (hnode : 0 ≤ nodeBound)
    (hz : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    {target : ℝ → ℝ} (htarget : Continuous target) (hn : n ≠ 0)
    (expansion x y q Lambda s : ℝ) (hq : 0 ≤ q)
    (hscore : initialHiddenKickPointScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hEnvelopeScale : anchorBound + nodeBound +
      (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) ≤ s)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    Lambda / (2 * s ^ 2) ≤
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
            (etaKick n r expansion)) x -
        hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) := by
  let E := anchorBound + nodeBound +
    (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N)
  let post := hiddenCurvePointEuclideanVector (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
      (etaKick n r expansion)) x
  let oldY := hiddenCurvePointEuclideanVector (decodeInitialization z).1
    (decodeInitialization z).2 y
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hrootpos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrpos
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have holdY : ‖oldY‖ ≤ Real.sqrt (r : ℝ) * E := by
    simpa [oldY, E] using
      initializationInitialCurveEnvelopeGoodEvent_norm_hiddenCurvePointEuclideanVector_le
        hN hr hτ hanchor hnode hz hy
  have hcoordinate (i : Fin r) :
      |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x| ≤ E := by
    have hi := initializationInitialCurveEnvelopeGoodEvent_physicalOrderZero_abs_le
      hN hτ hz hanchor hnode i hx
    simpa only [iteratedDerivWithin_zero] using hi
  have hinitial :
      ∑ i, (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i x) ^ 2 ≤ (r : ℝ) * E ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin r, E ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hsquare := (sq_le_sq₀ (abs_nonneg _) hE).2 (hcoordinate i)
        simpa only [sq_abs] using hsquare
      _ = (r : ℝ) * E ^ 2 := by simp
  have hpostLower :=
    initialHiddenKickPointScoreEnergyAtLeast_firstKick_hiddenPointEnergy_sqrt_lower
      z htarget hn expansion x q ((r : ℝ) * E ^ 2) hq hinitial hscore
  have hpostNorm :
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) - Real.sqrt ((r : ℝ) * E ^ 2) ≤
        ‖post‖ := by
    simpa only [post, norm_hiddenCurvePointEuclideanVector] using hpostLower
  have htriangle : ‖post‖ ≤ ‖post - oldY‖ + ‖oldY‖ := by
    simpa using norm_add_le (post - oldY) oldY
  have hseparation :
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
        Real.sqrt ((r : ℝ) * E ^ 2) - Real.sqrt (r : ℝ) * E ≤
        ‖post - oldY‖ := by
    have hrootE : Real.sqrt ((r : ℝ) * E ^ 2) = Real.sqrt (r : ℝ) * E := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hE]
    rw [hrootE] at hpostNorm
    linarith
  have hdiv := div_le_div_of_nonneg_right hseparation (le_of_lt hrootpos)
  have hkickNorm : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ) := hkick
  have hscalar := shellScale_half_div_sq_le_kick_sub_two_old
    hs hLambda hkickNorm hEnvelopeScale hEnvelopeScale
  have hrootE : Real.sqrt ((r : ℝ) * E ^ 2) = Real.sqrt (r : ℝ) * E := by
    rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
      abs_of_nonneg hE]
  have hrearrange :
      (Real.sqrt ((r : ℝ) * expansion ^ 2 * q) -
        Real.sqrt ((r : ℝ) * E ^ 2) - Real.sqrt (r : ℝ) * E) /
          Real.sqrt (r : ℝ) =
        Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ) - E - E := by
    rw [hrootE]
    field_simp [ne_of_gt hrootpos]
  rw [hrearrange] at hdiv
  exact hscalar.trans hdiv

/-- Uniform point-score and order-zero envelope events separate the whole
post-kick curve from the old curve at manuscript shell scale. -/
theorem initializationInitialCurveEnvelopeGoodEvent_uniformPointScoreEnergy_lower_oldNewSeparation_shellScale
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hN : 0 < N) (hr : r ≠ 0) (hτ : 0 ≤ energyBound)
    (hanchor : 0 ≤ anchorBound) (hnode : 0 ≤ nodeBound)
    (hz : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    {target : ℝ → ℝ} (htarget : Continuous target) (hn : n ≠ 0)
    (expansion q Lambda s : ℝ) (hq : 0 ≤ q)
    (hscore : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hEnvelopeScale : anchorBound + nodeBound +
      (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) ≤ s) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Lambda / (2 * s ^ 2) ≤
        ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target)
              (etaKick n r expansion)) x -
          hiddenCurvePointEuclideanVector (decodeInitialization z).1
            (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) := by
  intro x hx y hy
  exact initializationInitialCurveEnvelopeGoodEvent_pointScoreEnergy_lower_oldNewSeparation_shellScale
    hN hr hτ hanchor hnode hz htarget hn expansion x y q Lambda s hq (hscore x hx)
      hs hLambda hkick hEnvelopeScale hx hy

/-- Uniform initial-curve control converts a literal point-score lower bound
into the manuscript's cross-point old--new separation scale. -/
theorem initializationPostKickPointScore_oldNewSeparation_shellScale_of_initialBound
    (target : RealTrigPolynomial) {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion q Lambda s : ℝ) (hq : 0 ≤ q)
    (hpointScore : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hinitial : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 x‖ / Real.sqrt (r : ℝ) ≤ s) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Lambda / (2 * s ^ 2) ≤
        ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
                target.eval) (etaKick n r expansion)) x -
          hiddenCurvePointEuclideanVector (decodeInitialization z).1
            (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) := by
  let fixed := (decodeInitialization z).1
  let initial := (decodeInitialization z).2
  let post := simultaneousStep initial (populationGradient fixed initial target.eval)
    (etaKick n r expansion)
  let initialPoint := fun x ↦ hiddenCurvePointEuclideanVector fixed initial x
  let postPoint := fun x ↦ hiddenCurvePointEuclideanVector fixed post x
  let scorePoint := fun x ↦ initialHiddenKickPointScoreEuclideanVector
    (nonAmplitudeEnvironmentTuple n r z) target.eval
    (initializationOutputAmplitudeVector n r z) fixed x
  let kickPoint := fun x ↦ (-Real.sqrt (r : ℝ) * expansion) • scorePoint x
  have hrroot : 0 < Real.sqrt (r : ℝ) := by
    exact Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))
  have hrootFormula :
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ) =
        |expansion| * Real.sqrt q := by
    have hrad : Real.sqrt ((r : ℝ) * expansion ^ 2 * q) =
        Real.sqrt (r : ℝ) * (|expansion| * Real.sqrt q) := by
      rw [show (r : ℝ) * expansion ^ 2 * q =
        (r : ℝ) * (expansion ^ 2 * q) by ring,
        Real.sqrt_mul (Nat.cast_nonneg r),
        Real.sqrt_mul (sq_nonneg expansion), Real.sqrt_sq_eq_abs]
    rw [hrad]
    field_simp [ne_of_gt hrroot]
  have hscoreNorm (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      Real.sqrt q ≤ ‖scorePoint x‖ := by
    rw [norm_initialHiddenKickPointScoreEuclideanVector]
    exact Real.sqrt_le_sqrt (hpointScore x hx)
  have hkickNorm (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      Lambda / s ≤ ‖kickPoint x‖ / Real.sqrt (r : ℝ) := by
    have hnorm : ‖kickPoint x‖ / Real.sqrt (r : ℝ) =
        |expansion| * ‖scorePoint x‖ := by
      dsimp only [kickPoint]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      field_simp [ne_of_gt hrroot]
    calc
      Lambda / s ≤ Real.sqrt ((r : ℝ) * expansion ^ 2 * q) /
          Real.sqrt (r : ℝ) := hkick
      _ = |expansion| * Real.sqrt q := hrootFormula
      _ ≤ |expansion| * ‖scorePoint x‖ :=
        mul_le_mul_of_nonneg_left (hscoreNorm x hx) (abs_nonneg _)
      _ = ‖kickPoint x‖ / Real.sqrt (r : ℝ) := hnorm.symm
  intro x hx y hy
  have hupdate : postPoint x = initialPoint x + kickPoint x := by
    simpa only [postPoint, initialPoint, kickPoint, fixed, initial, post,
      scorePoint, hiddenCurvePointEuclideanVector,
      initialHiddenKickPointScoreEuclideanVector] using
      initializationPostFirstKickHiddenCurvePointEuclideanVector_eq
        z target.continuous_eval hn expansion x
  have hdecomp : kickPoint x =
      (postPoint x - initialPoint y) + (initialPoint y - initialPoint x) := by
    rw [hupdate]
    simp only [initialPoint, postPoint]
    abel
  have htriangle : ‖kickPoint x‖ ≤
      ‖postPoint x - initialPoint y‖ +
        (‖initialPoint y‖ + ‖initialPoint x‖) := by
    calc
      ‖kickPoint x‖ =
          ‖(postPoint x - initialPoint y) + (initialPoint y - initialPoint x)‖ :=
        congrArg norm hdecomp
      _ ≤ ‖postPoint x - initialPoint y‖ +
          ‖initialPoint y - initialPoint x‖ := norm_add_le _ _
      _ ≤ ‖postPoint x - initialPoint y‖ +
          (‖initialPoint y‖ + ‖initialPoint x‖) := by
        gcongr
        exact norm_sub_le _ _
  have hnormalizedTriangle := div_le_div_of_nonneg_right htriangle hrroot.le
  simp only [add_div] at hnormalizedTriangle
  have hshell := shellScale_half_div_sq_le_kick_sub_two_old
    hs hLambda (hkickNorm x hx) (hinitial x hx) (hinitial y hy)
  change Lambda / (2 * s ^ 2) ≤ ‖postPoint x - initialPoint y‖ / Real.sqrt (r : ℝ)
  change Lambda / (2 * s ^ 2) ≤
    ‖kickPoint x‖ / Real.sqrt (r : ℝ) -
      ‖initialPoint x‖ / Real.sqrt (r : ℝ) -
      ‖initialPoint y‖ / Real.sqrt (r : ℝ) at hshell
  linarith

#print axioms initializationPostKickPointScore_oldNewSeparation_shellScale_of_initialBound

/-- Uniform initial-point and exact-score envelopes bound every actual old/new
distance. No entrywise hidden-coordinate cap is needed. -/
theorem initializationPostKickPointScore_oldNewDistance_upper_of_initialBound
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (expansion s scoreUpper : ℝ)
    (hinitial : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) ≤ s)
    (hscore : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖initialHiddenKickPointScoreEuclideanVector (nonAmplitudeEnvironmentTuple n r z)
        target.eval (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x‖ ≤ scoreUpper) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2
              target.eval) (etaKick n r expansion)) x -
        hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) ≤
        2 * s + |expansion| * scoreUpper := by
  intro x hx y hy
  rw [initializationPostFirstKickHiddenCurvePointEuclideanVector_eq
    z target.continuous_eval hn expansion x]
  let old := hiddenCurvePointEuclideanVector (decodeInitialization z).1
    (decodeInitialization z).2
  let score := initialHiddenKickPointScoreEuclideanVector
    (nonAmplitudeEnvironmentTuple n r z) target.eval
    (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x
  have hrroot : 0 < Real.sqrt (r : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))
  have hnorm : ‖old x + (-Real.sqrt (r : ℝ) * expansion) • score - old y‖ ≤
      ‖old x‖ + Real.sqrt (r : ℝ) * |expansion| * ‖score‖ + ‖old y‖ := by
    calc
      _ ≤ ‖old x + (-Real.sqrt (r : ℝ) * expansion) • score‖ + ‖old y‖ :=
        norm_sub_le _ _
      _ ≤ (‖old x‖ + ‖(-Real.sqrt (r : ℝ) * expansion) • score‖) + ‖old y‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (Real.sqrt_nonneg _)]
  change ‖old x + (-Real.sqrt (r : ℝ) * expansion) • score - old y‖ /
    Real.sqrt (r : ℝ) ≤ _
  calc
    _ ≤ (‖old x‖ + Real.sqrt (r : ℝ) * |expansion| * ‖score‖ + ‖old y‖) /
        Real.sqrt (r : ℝ) := div_le_div_of_nonneg_right hnorm hrroot.le
    _ = ‖old x‖ / Real.sqrt (r : ℝ) + |expansion| * ‖score‖ +
        ‖old y‖ / Real.sqrt (r : ℝ) := by field_simp [ne_of_gt hrroot]
    _ ≤ s + |expansion| * scoreUpper + s := by
      exact add_le_add
        (add_le_add (hinitial x hx)
          (mul_le_mul_of_nonneg_left (hscore x hx) (abs_nonneg _))) (hinitial y hy)
    _ = _ := by ring

#print axioms initializationPostKickPointScore_oldNewDistance_upper_of_initialBound

end

end MMNNTrain
