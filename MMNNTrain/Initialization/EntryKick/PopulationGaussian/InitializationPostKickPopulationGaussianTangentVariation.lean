import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceTwoSidedTangentChord

/-!
# Variation of the literal post-kick tangent

The physical second-derivative envelope gives a coordinatewise Lipschitz
bound for the tangent of the post-first-kick hidden curve.  Summing the
coordinate squares yields the sharp finite-dimensional factor `sqrt r`.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Each coordinate of the post-first-kick tangent is Lipschitz on the source
interval with the physical second-derivative envelope. -/
theorem abs_initializationPostFirstKickTangentVector_apply_sub_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ) (i : Fin r)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |initializationPostFirstKickTangentVector target expansion z y i -
        initializationPostFirstKickTangentVector target expansion z x i| ≤
      ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion) *
          |y - x| := by
  let fixed := (decodeInitialization z).1
  let post := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)
  let f : ℝ → ℝ := hiddenCoordinate fixed post i
  let C := (n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  have hf : ContDiff ℝ 2 f := by
    dsimp only [f, fixed, post]
    unfold hiddenCoordinate innerFeature
    fun_prop
  have hsecond (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      ‖deriv (deriv f) t‖ ≤ C := by
    rw [show deriv (deriv f) = iteratedDeriv 2 f by
      rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
        iteratedDeriv_one]]
    rw [← iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) hf.contDiffAt ht,
      Real.norm_eq_abs]
    simpa only [f, fixed, post, C] using
      fullEntryEvent_abs_postFirstKick_physicalHiddenSecondDerivative_le
        B A W H hB hA hW hH z hz target expansion ht i
  have hderiv : |deriv f y - deriv f x| ≤ C * |y - x| := by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (y - x)]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (s := Icc (-1 : ℝ) 1)
      (fun _ _ ↦ hf.differentiable_deriv_two _) hsecond
      (convex_Icc (-1 : ℝ) 1) hx hy
  simp only [initializationPostFirstKickTangentVector,
    hiddenCurveCompactifiedDividedDifferenceEuclideanVector_apply,
    hiddenCurveCompactifiedDividedDifference,
    hiddenCoordinateCompactifiedDividedDifference, ite_eq_left]
  simpa only [f, fixed, post, C] using hderiv

/-- Full entry makes the literal post-first-kick tangent vector Lipschitz,
with the Euclidean aggregation factor `sqrt r`. -/
theorem norm_initializationPostFirstKickTangentVector_sub_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖initializationPostFirstKickTangentVector target expansion z y -
        initializationPostFirstKickTangentVector target expansion z x‖ ≤
      (Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
          |y - x| := by
  let C := (n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (Nat.cast_nonneg n)
      (postFirstKickHiddenWeightCoordinateUpper_nonneg
        n r B A W H target expansion hB hA hW hH)
  have hcoordinate (i : Fin r) :
      |(initializationPostFirstKickTangentVector target expansion z y -
        initializationPostFirstKickTangentVector target expansion z x) i| ≤
          C * |y - x| := by
    simpa only [PiLp.sub_apply, C] using
      abs_initializationPostFirstKickTangentVector_apply_sub_le
        B A W H hB hA hW hH z hz target expansion i hx hy
  have henergy :
      (∑ i, |(initializationPostFirstKickTangentVector target expansion z y -
        initializationPostFirstKickTangentVector target expansion z x) i| ^ 2) ≤
        (r : ℝ) * (C * |y - x|) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin r, (C * |y - x|) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate i) 2
      _ = (r : ℝ) * (C * |y - x|) ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ Real.sqrt ((r : ℝ) * (C * |y - x|) ^ 2) :=
      Real.sqrt_le_sqrt henergy
    _ = Real.sqrt (r : ℝ) * (C * |y - x|) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (mul_nonneg hC (abs_nonneg _))]
    _ = (Real.sqrt (r : ℝ) * ((n : ℝ) *
          postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
            |y - x| := by
      dsimp only [C]
      ring

/-- Tangent variation after the local parametrix substitution
`y = x + u / scale`. -/
theorem norm_initializationPostFirstKickTangentVector_add_div_sub_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion scale u : ℝ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : x + u / scale ∈ Icc (-1 : ℝ) 1) :
    ‖initializationPostFirstKickTangentVector target expansion z (x + u / scale) -
        initializationPostFirstKickTangentVector target expansion z x‖ ≤
      (Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
          |u / scale| := by
  simpa only [add_sub_cancel_left] using
    norm_initializationPostFirstKickTangentVector_sub_le
      B A W H hB hA hW hH z hz target expansion hx hy

end

end MMNNTrain
