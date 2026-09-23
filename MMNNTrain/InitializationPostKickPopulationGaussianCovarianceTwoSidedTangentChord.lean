import MMNNTrain.InitializationPostKickPopulationGaussianCovarianceTangentChordBridge
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two-sided post-kick tangent-chord comparison

The local parametrix is based at a fixed source point `x`, so reversing the
endpoints may not replace its tangent by the tangent at `y`.  This module uses
the physical second-derivative envelope twice: once for the ordered Taylor
remainder and once for the variation of the first derivative.  The resulting
factor two gives a base-at-`x` estimate for either endpoint ordering.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The scalar Taylor remainder is quadratic on both sides of its fixed base
point.  The factor two pays for transporting the tangent back from the other
endpoint in the reverse ordering. -/
theorem abs_postFirstKick_hiddenCoordinate_sub_tangent_le_twoSided
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ) (i : Fin r)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |hiddenCoordinate (decodeInitialization z).1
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
            target expansion z x i)| ≤
      2 * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion) *
          (y - x) ^ 2 := by
  let fixed := (decodeInitialization z).1
  let post := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)
  let f : ℝ → ℝ := hiddenCoordinate fixed post i
  let C := (n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (Nat.cast_nonneg n)
      (postFirstKickHiddenWeightCoordinateUpper_nonneg
        n r B A W H target expansion hB hA hW hH)
  rcases le_total x y with hxy | hyx
  · have hforward := abs_postFirstKick_hiddenCoordinate_sub_tangent_le_of_le
      B A W H hB hA hW hH z hz target expansion i hx hy hxy
    have hdouble : C * (y - x) ^ 2 ≤ 2 * C * (y - x) ^ 2 := by
      nlinarith [hC, sq_nonneg (y - x)]
    simpa only [C, f, fixed, post] using hforward.trans hdouble
  · have hreverse := abs_postFirstKick_hiddenCoordinate_sub_tangent_le_of_le
      B A W H hB hA hW hH z hz target expansion i hy hx hyx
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
      hiddenCoordinateCompactifiedDividedDifference, ite_eq_left] at hreverse ⊢
    have hid :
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
              (y - x) * deriv
                (hiddenCoordinate (decodeInitialization z).1
                  (simultaneousStep (decodeInitialization z).2
                    (populationGradient (decodeInitialization z).1
                      (decodeInitialization z).2 target.eval)
                    (etaKick n r expansion)) i) x) =
          -(hiddenCoordinate (decodeInitialization z).1
                (simultaneousStep (decodeInitialization z).2
                  (populationGradient (decodeInitialization z).1
                    (decodeInitialization z).2 target.eval)
                  (etaKick n r expansion)) i x -
              (hiddenCoordinate (decodeInitialization z).1
                  (simultaneousStep (decodeInitialization z).2
                    (populationGradient (decodeInitialization z).1
                      (decodeInitialization z).2 target.eval)
                    (etaKick n r expansion)) i y +
                (x - y) * deriv
                  (hiddenCoordinate (decodeInitialization z).1
                    (simultaneousStep (decodeInitialization z).2
                      (populationGradient (decodeInitialization z).1
                        (decodeInitialization z).2 target.eval)
                      (etaKick n r expansion)) i) y)) +
            (y - x) * (deriv f y - deriv f x) := by
      dsimp only [f, fixed, post]
      ring
    rw [hid]
    calc
      |-(hiddenCoordinate (decodeInitialization z).1 post i x -
            (hiddenCoordinate (decodeInitialization z).1 post i y +
              (x - y) * deriv f y)) +
          (y - x) * (deriv f y - deriv f x)| ≤
          |hiddenCoordinate (decodeInitialization z).1 post i x -
            (hiddenCoordinate (decodeInitialization z).1 post i y +
              (x - y) * deriv f y)| +
            |y - x| * |deriv f y - deriv f x| := by
        simpa only [abs_neg, abs_mul] using abs_add_le
          (-(hiddenCoordinate (decodeInitialization z).1 post i x -
            (hiddenCoordinate (decodeInitialization z).1 post i y +
              (x - y) * deriv f y)))
          ((y - x) * (deriv f y - deriv f x))
      _ ≤ C * (x - y) ^ 2 + |y - x| * (C * |y - x|) := by
        exact add_le_add hreverse (mul_le_mul_of_nonneg_left hderiv (abs_nonneg _))
      _ = 2 * C * (y - x) ^ 2 := by
        nlinarith [sq_abs (y - x)]

/-- The fixed-base vector remainder obeys the two-sided quadratic estimate. -/
theorem norm_initializationPostFirstKickHiddenChordTangentRemainder_le_twoSided
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖initializationPostFirstKickHiddenChordTangentRemainder
        target expansion z x y‖ ≤
      (2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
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
        target expansion z x y i| ≤ 2 * C * (y - x) ^ 2 := by
    simpa only [initializationPostFirstKickHiddenChordTangentRemainder, C] using
      abs_postFirstKick_hiddenCoordinate_sub_tangent_le_twoSided
        B A W H hB hA hW hH z hz target expansion i hx hy
  have henergy :
      (∑ i, |initializationPostFirstKickHiddenChordTangentRemainder
        target expansion z x y i| ^ 2) ≤
        (r : ℝ) * (2 * C * (y - x) ^ 2) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin r, (2 * C * (y - x) ^ 2) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate i) 2
      _ = (r : ℝ) * (2 * C * (y - x) ^ 2) ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ Real.sqrt ((r : ℝ) * (2 * C * (y - x) ^ 2) ^ 2) :=
      Real.sqrt_le_sqrt henergy
    _ = Real.sqrt (r : ℝ) * (2 * C * (y - x) ^ 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _))]
    _ = (2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
          postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
        (y - x) ^ 2 := by
      dsimp only [C]
      ring

/-- Concrete fixed-base chord-square Taylor comparison for arbitrary endpoint
ordering on the physical source interval. -/
theorem abs_postFirstKickHiddenCurveChordSq_sub_tangent_sq_le_twoSided
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |postKickHiddenCurveChordSq r
        (hiddenCurve (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion))) x y -
      (y - x) ^ 2 *
        ‖initializationPostFirstKickTangentVector target expansion z x‖ ^ 2| ≤
      ((2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
          postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
        (y - x) ^ 2) *
      (2 * |y - x| *
          ‖initializationPostFirstKickTangentVector target expansion z x‖ +
        (2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
          postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
            (y - x) ^ 2) := by
  let chord := initializationPostFirstKickHiddenChordVector target expansion z x y
  let tangent := initializationPostFirstKickTangentVector target expansion z x
  let remainder := initializationPostFirstKickHiddenChordTangentRemainder
    target expansion z x y
  let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  have hdecomp : chord = (y - x) • tangent + remainder := by
    simpa only [chord, tangent, remainder] using
      initializationPostFirstKickHiddenChordVector_eq_tangent_add_remainder
        target expansion z x y
  have hrem : ‖remainder‖ ≤ M * (y - x) ^ 2 := by
    simpa only [remainder, M] using
      norm_initializationPostFirstKickHiddenChordTangentRemainder_le_twoSided
        B A W H hB hA hW hH z hz target expansion hx hy
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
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

/-- The two-sided chord-square estimate after the local substitution
`y = x + u / scale`. -/
theorem abs_postFirstKickHiddenCurveChordSq_sub_scaled_tangent_sq_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion scale u : ℝ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : x + u / scale ∈ Icc (-1 : ℝ) 1) :
    |postKickHiddenCurveChordSq r
        (hiddenCurve (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion))) x (x + u / scale) -
      (u / scale) ^ 2 *
        ‖initializationPostFirstKickTangentVector target expansion z x‖ ^ 2| ≤
      ((2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
          postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
        (u / scale) ^ 2) *
      (2 * |u / scale| *
          ‖initializationPostFirstKickTangentVector target expansion z x‖ +
        (2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
          postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)) *
            (u / scale) ^ 2) := by
  simpa only [add_sub_cancel_left] using
    abs_postFirstKickHiddenCurveChordSq_sub_tangent_sq_le_twoSided
      B A W H hB hA hW hH z hz target expansion hx hy

end

end MMNNTrain
