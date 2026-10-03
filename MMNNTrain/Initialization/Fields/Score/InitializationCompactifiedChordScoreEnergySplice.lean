import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedChordRemainder

/-!
The deterministic score-energy splice for the compactified first-kick chord.

It packages the exact vector score, its source-linear Euclidean response, and
its quadratic amplitude remainder.  On the finite full-entry event the
remainder is controlled coordinatewise; consequently the natural Euclidean
error is `sqrt r` times the one-coordinate envelope.  The lower bounds below
therefore use a per-row (root-mean-square) source margin `L`.

No assertion here makes the complete score Gaussian: only the named
source-linear vector is a Gaussian postcomposition in the separate source
amplitude results.
-/

namespace MMNNTrain

noncomputable section

/-- The exact compactified first-kick score, assembled in its Euclidean row target. -/
noncomputable def initialHiddenKickCompactifiedChordScoreEuclideanVector {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦ initialHiddenKickCompactifiedChordScore e target a fixed x y i)

/-- The source-linear component of the compactified score in the same Euclidean row target. -/
noncomputable def initialHiddenKickCompactifiedChordSourceLinearEuclideanVector {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (htarget : Continuous target) :
    EuclideanSpace ℝ (Fin r) :=
  sourceAmplitudeHiddenResponseSectionEuclideanPostcompose
    (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
    (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a)))

/-- The degree-two amplitude remainder of the compactified score in the Euclidean row target. -/
noncomputable def initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x y : ℝ)
    (a : Fin n → ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦
    initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a)

/-- Coordinate form of the exact compactified score vector. -/
theorem initialHiddenKickCompactifiedChordScoreEuclideanVector_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r) :
    initialHiddenKickCompactifiedChordScoreEuclideanVector e target a fixed x y i =
      initialHiddenKickCompactifiedChordScore e target a fixed x y i := by
  rfl

/-- Coordinate form of the compactified quadratic-remainder vector. -/
theorem initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x y : ℝ)
    (a : Fin n → ℝ) (i : Fin r) :
    initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector e fixed x y a i =
      initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a := by
  rfl

/-- Coordinate form of the source-linear compactified score vector. -/
theorem initialHiddenKickCompactifiedChordSourceLinearEuclideanVector_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (htarget : Continuous target) (i : Fin r) :
    initialHiddenKickCompactifiedChordSourceLinearEuclideanVector e target a fixed x y htarget i =
      sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) := by
  exact sourceAmplitudeHiddenResponseSectionEuclideanPostcompose_apply _ _ _

/-- The exact compactified score vector is exactly its source-linear Euclidean response plus
the displayed quadratic amplitude remainder. -/
theorem initialHiddenKickCompactifiedChordScoreEuclideanVector_eq_sourceLinear_add_remainder
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (htarget : Continuous target) :
    initialHiddenKickCompactifiedChordScoreEuclideanVector e target a fixed x y =
      initialHiddenKickCompactifiedChordSourceLinearEuclideanVector e target a fixed x y htarget +
        initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector e fixed x y a := by
  ext i
  change initialHiddenKickCompactifiedChordScore e target a fixed x y i =
    sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) +
      initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a
  exact initialHiddenKickCompactifiedChordScore_eq_sourceLinear_add_remainder
    hn e target a fixed x y i htarget

/-- The Euclidean norm of the exact compactified score is its literal finite-row root energy. -/
theorem norm_initialHiddenKickCompactifiedChordScoreEuclideanVector {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) :
    ‖initialHiddenKickCompactifiedChordScoreEuclideanVector e target a fixed x y‖ =
      Real.sqrt (∑ i, (initialHiddenKickCompactifiedChordScore e target a fixed x y i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [initialHiddenKickCompactifiedChordScoreEuclideanVector, Real.norm_eq_abs, sq_abs]

/-- The Euclidean norm of the source-linear vector is its literal finite-row root energy. -/
theorem norm_initialHiddenKickCompactifiedChordSourceLinearEuclideanVector {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (htarget : Continuous target) :
    ‖initialHiddenKickCompactifiedChordSourceLinearEuclideanVector e target a fixed x y htarget‖ =
      Real.sqrt (∑ i, (sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a)))) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  apply congr_arg Real.sqrt
  apply Finset.sum_congr rfl
  intro i _
  rw [initialHiddenKickCompactifiedChordSourceLinearEuclideanVector_apply]

/-- The Euclidean norm of the quadratic-remainder vector is its literal finite-row root energy. -/
theorem norm_initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r) (x y : ℝ)
    (a : Fin n → ℝ) :
    ‖initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector e fixed x y a‖ =
      Real.sqrt (∑ i, (initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [initialHiddenKickCompactifiedChordQuadraticRemainderEuclideanVector,
    Real.norm_eq_abs, sq_abs]

private theorem sqrt_sum_sq_sub_le_sqrt_sum_sq_compactified {r : ℕ} (v w : Fin r → ℝ) :
    Real.sqrt (∑ i, (v i - w i) ^ 2) - Real.sqrt (∑ i, w i ^ 2) ≤
      Real.sqrt (∑ i, v i ^ 2) := by
  let V : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
  let W : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 w
  have hV : ‖V‖ = Real.sqrt (∑ i, v i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [V, Real.norm_eq_abs, sq_abs]
  have hW : ‖W‖ = Real.sqrt (∑ i, w i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [W, Real.norm_eq_abs, sq_abs]
  have hVW : ‖V - W‖ = Real.sqrt (∑ i, (v i - w i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [V, W, Real.norm_eq_abs, sq_abs]
  rw [← hV, ← hW, ← hVW]
  linarith [norm_sub_le V W]

/-- On the full finite entry event, the exact compactified score has root energy at least the
source root energy minus the Euclidean quadratic-remainder envelope. -/
theorem fullEntryEvent_sqrt_sum_sq_initialHiddenKickCompactifiedChordScore_ge_source_sub
    {n r : ℕ} (hn : 0 < n) (B A W H : ℝ) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ) :
    Real.sqrt (∑ i, (sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2
          (nonAmplitudeEnvironmentTuple n r z) target (decodeInitialization z).1 x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (Real.sqrt (n : ℝ) • initializationOutputAmplitudeVector n r z)))) ^ 2) -
      Real.sqrt ((r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2) ≤
      Real.sqrt (∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x y i) ^ 2) := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let fixed : FixedParameters n r := (decodeInitialization z).1
  let a : Fin n → ℝ := initializationOutputAmplitudeVector n r z
  let source : Fin r → ℝ := fun i ↦ sourceAmplitudeHiddenResponseSectionPostcompose i
    (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
    (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a)))
  let remainder : Fin r → ℝ := fun i ↦
    initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a
  let score : Fin r → ℝ := fun i ↦
    initialHiddenKickCompactifiedChordScore e target a fixed x y i
  let E : ℝ := (n : ℝ) ^ 2 * A ^ 2 * W
  have hdecomposition (i : Fin r) : score i = source i + remainder i := by
    exact initialHiddenKickCompactifiedChordScore_eq_sourceLinear_add_remainder
      (Nat.ne_of_gt hn) e target a fixed x y i htarget
  have hsource : (∑ i, (score i - remainder i) ^ 2) = ∑ i, (source i ^ 2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hdecomposition]
    ring
  have hremainder : (∑ i, remainder i ^ 2) ≤ (r : ℝ) * E ^ 2 := by
    simpa only [e, fixed, a, remainder, E] using
      fullEntryEvent_sum_sq_initialHiddenKickCompactifiedChordQuadraticRemainder_le
        hn B A W H hA z hz x y
  have htriangle := sqrt_sum_sq_sub_le_sqrt_sum_sq_compactified score remainder
  rw [hsource] at htriangle
  calc
    Real.sqrt (∑ i, (source i) ^ 2) - Real.sqrt ((r : ℝ) * E ^ 2) ≤
        Real.sqrt (∑ i, (source i) ^ 2) - Real.sqrt (∑ i, remainder i ^ 2) :=
      sub_le_sub_left (Real.sqrt_le_sqrt hremainder) _
    _ ≤ Real.sqrt (∑ i, score i ^ 2) := htriangle

/-- If the source-linear compactified response has per-row root-mean-square margin `L`, then
the exact compactified score has per-row root energy at least `L - n² A² W` on full entry. -/
theorem fullEntryEvent_sqrt_sum_sq_initialHiddenKickCompactifiedChordScore_ge_rms_margin
    {n r : ℕ} (hn : 0 < n) (B A W H L : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ)
    (hsource : Real.sqrt (r : ℝ) * L ≤
      Real.sqrt (∑ i, (sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2
          (nonAmplitudeEnvironmentTuple n r z) target (decodeInitialization z).1 x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (Real.sqrt (n : ℝ) • initializationOutputAmplitudeVector n r z)))) ^ 2)) :
    Real.sqrt (r : ℝ) * (L - (n : ℝ) ^ 2 * A ^ 2 * W) ≤
      Real.sqrt (∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x y i) ^ 2) := by
  let E : ℝ := (n : ℝ) ^ 2 * A ^ 2 * W
  have hE : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hW
  have hsqrt : Real.sqrt ((r : ℝ) * E ^ 2) = Real.sqrt (r : ℝ) * E := by
    rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs, abs_of_nonneg hE]
  have hroot := fullEntryEvent_sqrt_sum_sq_initialHiddenKickCompactifiedChordScore_ge_source_sub
    hn B A W H hA z hz target htarget x y
  change Real.sqrt (r : ℝ) * (L - E) ≤
    Real.sqrt (∑ i, (initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
      (decodeInitialization z).1 x y i) ^ 2)
  rw [hsqrt] at hroot
  linarith

/-- Under a nonnegative per-row score margin, the preceding root bound gives the literal
finite-row sum-of-squares lower bound for the exact compactified score. -/
theorem fullEntryEvent_sum_sq_initialHiddenKickCompactifiedChordScore_ge_rms_margin_sq
    {n r : ℕ} (hn : 0 < n) (B A W H L : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ)
    (hsource : Real.sqrt (r : ℝ) * L ≤
      Real.sqrt (∑ i, (sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2
          (nonAmplitudeEnvironmentTuple n r z) target (decodeInitialization z).1 x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (Real.sqrt (n : ℝ) • initializationOutputAmplitudeVector n r z)))) ^ 2))
    (hmargin : 0 ≤ L - (n : ℝ) ^ 2 * A ^ 2 * W) :
    (r : ℝ) * (L - (n : ℝ) ^ 2 * A ^ 2 * W) ^ 2 ≤
      ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x y i) ^ 2 := by
  have hroot := fullEntryEvent_sqrt_sum_sq_initialHiddenKickCompactifiedChordScore_ge_rms_margin
    hn B A W H L hA hW z hz target htarget x y hsource
  have hleft_nonneg : 0 ≤ Real.sqrt (r : ℝ) * (L - (n : ℝ) ^ 2 * A ^ 2 * W) :=
    mul_nonneg (Real.sqrt_nonneg _) hmargin
  have hsum_nonneg : 0 ≤ ∑ i, (initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
      (decodeInitialization z).1 x y i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq := (sq_le_sq₀ hleft_nonneg (Real.sqrt_nonneg _)).mpr hroot
  calc
    (r : ℝ) * (L - (n : ℝ) ^ 2 * A ^ 2 * W) ^ 2 =
        (Real.sqrt (r : ℝ) * (L - (n : ℝ) ^ 2 * A ^ 2 * W)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    _ ≤ (Real.sqrt (∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x y i) ^ 2)) ^ 2 := hsq
    _ = _ := Real.sq_sqrt hsum_nonneg

/-- Vector-norm form of the full-entry score splice.  The root-energy error is exactly the
Euclidean lift of the coordinate envelope. -/
theorem fullEntryEvent_norm_initialHiddenKickCompactifiedChordScoreEuclideanVector_ge_source_sub
    {n r : ℕ} (hn : 0 < n) (B A W H : ℝ) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ) :
    ‖initialHiddenKickCompactifiedChordSourceLinearEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x y htarget‖ -
      Real.sqrt ((r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2) ≤
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x y‖ := by
  rw [norm_initialHiddenKickCompactifiedChordSourceLinearEuclideanVector,
    norm_initialHiddenKickCompactifiedChordScoreEuclideanVector]
  exact fullEntryEvent_sqrt_sum_sq_initialHiddenKickCompactifiedChordScore_ge_source_sub
    hn B A W H hA z hz target htarget x y

/-- A source-linear Euclidean norm lower bound of `sqrt r * L` yields the exact score's
per-row root-mean-square margin `L - n² A² W` on the full entry event. -/
theorem fullEntryEvent_norm_initialHiddenKickCompactifiedChordScoreEuclideanVector_ge_rms_margin
    {n r : ℕ} (hn : 0 < n) (B A W H L : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ)
    (hsource : Real.sqrt (r : ℝ) * L ≤
      ‖initialHiddenKickCompactifiedChordSourceLinearEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x y htarget‖) :
    Real.sqrt (r : ℝ) * (L - (n : ℝ) ^ 2 * A ^ 2 * W) ≤
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x y‖ := by
  rw [norm_initialHiddenKickCompactifiedChordSourceLinearEuclideanVector] at hsource
  rw [norm_initialHiddenKickCompactifiedChordScoreEuclideanVector]
  exact fullEntryEvent_sqrt_sum_sq_initialHiddenKickCompactifiedChordScore_ge_rms_margin
    hn B A W H L hA hW z hz target htarget x y hsource

/-- The literal finite-row sum-of-squares form of the Euclidean source-margin splice. -/
theorem fullEntryEvent_sum_sq_initialHiddenKickCompactifiedChordScore_ge_rms_margin_sq_of_norm
    {n r : ℕ} (hn : 0 < n) (B A W H L : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : ℝ → ℝ) (htarget : Continuous target) (x y : ℝ)
    (hsource : Real.sqrt (r : ℝ) * L ≤
      ‖initialHiddenKickCompactifiedChordSourceLinearEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x y htarget‖)
    (hmargin : 0 ≤ L - (n : ℝ) ^ 2 * A ^ 2 * W) :
    (r : ℝ) * (L - (n : ℝ) ^ 2 * A ^ 2 * W) ^ 2 ≤
      ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target (initializationOutputAmplitudeVector n r z)
        (decodeInitialization z).1 x y i) ^ 2 := by
  rw [norm_initialHiddenKickCompactifiedChordSourceLinearEuclideanVector] at hsource
  exact fullEntryEvent_sum_sq_initialHiddenKickCompactifiedChordScore_ge_rms_margin_sq
    hn B A W H L hA hW z hz target htarget x y hsource hmargin

end

end MMNNTrain
