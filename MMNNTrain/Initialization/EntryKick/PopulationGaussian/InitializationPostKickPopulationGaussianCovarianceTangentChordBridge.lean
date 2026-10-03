import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceTangentComparison

/-!
# Literal post-kick chord Taylor bridge

This file aggregates the coordinate Taylor remainder into the literal
Euclidean hidden chord.  It supplies the vector estimate required by the
nonlinear-versus-tangent Gaussian comparison, including the endpoint-swapped
form needed when the two source points are unordered.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The oriented literal Euclidean chord of the post-first-kick hidden curve. -/
noncomputable def initializationPostFirstKickHiddenChordVector
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (x y : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i ↦
    hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) i y -
      hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) i x

/-- The literal vector Taylor remainder based at the first endpoint. -/
noncomputable def initializationPostFirstKickHiddenChordTangentRemainder
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (x y : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i ↦
    hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) i y -
      (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i x +
        (y - x) * initializationPostFirstKickTangentVector
          target expansion z x i)

/-- The literal chord is its tangent chord plus the aggregated Taylor remainder. -/
theorem initializationPostFirstKickHiddenChordVector_eq_tangent_add_remainder
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (x y : ℝ) :
    initializationPostFirstKickHiddenChordVector target expansion z x y =
      (y - x) • initializationPostFirstKickTangentVector target expansion z x +
        initializationPostFirstKickHiddenChordTangentRemainder
          target expansion z x y := by
  ext i
  simp only [initializationPostFirstKickHiddenChordVector,
    initializationPostFirstKickHiddenChordTangentRemainder, PiLp.toLp_apply,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
  ring

/-- On an ordered source pair, the coordinate Taylor estimates aggregate with
the sharp finite-dimensional factor `sqrt r`. -/
theorem norm_initializationPostFirstKickHiddenChordTangentRemainder_le_of_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hxy : x ≤ y) :
    ‖initializationPostFirstKickHiddenChordTangentRemainder
        target expansion z x y‖ ≤
      (Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
          (y - x) ^ 2 := by
  let C := (n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (Nat.cast_nonneg n)
      (postFirstKickHiddenWeightCoordinateUpper_nonneg
        n r B A W H target expansion hB hA hW hH)
  have hcoordinate (i : Fin r) :
      |initializationPostFirstKickHiddenChordTangentRemainder
        target expansion z x y i| ≤ C * (y - x) ^ 2 := by
    simpa only [initializationPostFirstKickHiddenChordTangentRemainder, C] using
      abs_postFirstKick_hiddenCoordinate_sub_tangent_le_of_le
        B A W H hB hA hW hH z hz target expansion i hx hy hxy
  have henergy :
      (∑ i, |initializationPostFirstKickHiddenChordTangentRemainder
        target expansion z x y i| ^ 2) ≤
        (r : ℝ) * (C * (y - x) ^ 2) ^ 2 := by
    calc
      (∑ i, |initializationPostFirstKickHiddenChordTangentRemainder
          target expansion z x y i| ^ 2) ≤
          ∑ _i : Fin r, (C * (y - x) ^ 2) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate i) 2
      _ = (r : ℝ) * (C * (y - x) ^ 2) ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs]
  calc
    Real.sqrt (∑ i, |initializationPostFirstKickHiddenChordTangentRemainder
        target expansion z x y i| ^ 2) ≤
        Real.sqrt ((r : ℝ) * (C * (y - x) ^ 2) ^ 2) :=
      Real.sqrt_le_sqrt henergy
    _ = Real.sqrt (r : ℝ) * (C * (y - x) ^ 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (mul_nonneg hC (sq_nonneg _))]
    _ = (Real.sqrt (r : ℝ) * ((n : ℝ) *
          postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
        (y - x) ^ 2 := by
      dsimp only [C]
      ring

/-- For an unordered pair, orient the chord from the smaller endpoint to the
larger one; the corresponding vector decomposition and remainder bound then
hold at one of the two literal endpoint orderings. -/
theorem initializationPostFirstKickHiddenChordVector_unordered_taylor
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    (‖initializationPostFirstKickHiddenChordTangentRemainder
        target expansion z x y‖ ≤
      (Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
          (y - x) ^ 2) ∨
    (‖initializationPostFirstKickHiddenChordTangentRemainder
        target expansion z y x‖ ≤
      (Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
          (x - y) ^ 2) := by
  rcases le_total x y with hxy | hyx
  · exact Or.inl
      (norm_initializationPostFirstKickHiddenChordTangentRemainder_le_of_le
        B A W H hB hA hW hH z hz target expansion hx hy hxy)
  · exact Or.inr
      (norm_initializationPostFirstKickHiddenChordTangentRemainder_le_of_le
        B A W H hB hA hW hH z hz target expansion hy hx hyx)

/-- The literal post-kick chord square has the concrete second-order tangent
error obtained from the aggregated coordinate Taylor remainder. -/
theorem abs_postFirstKickHiddenCurveChordSq_sub_tangent_sq_le_of_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hxy : x ≤ y) :
    |postKickHiddenCurveChordSq r
        (hiddenCurve (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion))) x y -
      (y - x) ^ 2 *
        ‖initializationPostFirstKickTangentVector target expansion z x‖ ^ 2| ≤
      ((Real.sqrt (r : ℝ) * ((n : ℝ) *
          postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
        (y - x) ^ 2) *
      (2 * |y - x| *
          ‖initializationPostFirstKickTangentVector target expansion z x‖ +
        (Real.sqrt (r : ℝ) * ((n : ℝ) *
          postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
            (y - x) ^ 2) := by
  let chord := initializationPostFirstKickHiddenChordVector target expansion z x y
  let tangent := initializationPostFirstKickTangentVector target expansion z x
  let remainder := initializationPostFirstKickHiddenChordTangentRemainder
    target expansion z x y
  let M := Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  have hdecomp : chord = (y - x) • tangent + remainder := by
    simpa only [chord, tangent, remainder] using
      initializationPostFirstKickHiddenChordVector_eq_tangent_add_remainder
        target expansion z x y
  have hrem : ‖remainder‖ ≤ M * (y - x) ^ 2 := by
    simpa only [remainder, M] using
      norm_initializationPostFirstKickHiddenChordTangentRemainder_le_of_le
        B A W H hB hA hW hH z hz target expansion hx hy hxy
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Nat.cast_nonneg n)
        (postFirstKickHiddenWeightCoordinateUpper_nonneg
          n r B A W H target expansion hB hA hW hH))
  have hsquare := abs_norm_sq_sub_scaled_tangent_sq_le
    chord tangent remainder (y - x) M hdecomp hrem hM
  have hchord : ‖chord‖ ^ 2 = postKickHiddenCurveChordSq r
      (hiddenCurve (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion))) x y := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold postKickHiddenCurveChordSq
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [chord, initializationPostFirstKickHiddenChordVector, hiddenCurve]
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [hchord] at hsquare
  simpa only [chord, tangent, remainder, M] using hsquare

end

end MMNNTrain
