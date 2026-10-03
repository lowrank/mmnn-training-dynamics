import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceLocalMass
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickFiniteDerivativeShellPhysical
import Mathlib.Analysis.Calculus.Taylor

/-!
# Nonlinear versus tangent post-kick Gaussian kernels

This file starts the local error estimate in the population parametrix.  Full entry
controls the literal physical second derivative of every post-kick hidden coordinate.
Taylor's theorem then compares a short hidden-curve chord with its tangent chord.
The remaining statements turn such a vector remainder into explicit chord-square and
Gaussian-kernel errors; no covariance-defect estimate is assumed.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Full entry controls each physical second derivative by the row envelope, without
the auxiliary source-rescaling factor. -/
theorem fullEntryEvent_abs_postFirstKick_physicalHiddenSecondDerivative_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (i : Fin r) :
    |iteratedDerivWithin 2
        (hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i)
        (Icc (-1 : ℝ) 1) x| ≤
      (n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion := by
  have ht : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have hrescaled := fullEntryEvent_abs_postFirstKick_sourceRescaledHiddenDerivative_le
    B A W H hB hA hW hH z hz target expansion 2 (by norm_num)
      ((x + 1) / 2) ht i
  have hchain :=
    iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_pow_mul_physical
      (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval)
        (etaKick n r expansion)) i 2 hx
  rw [hchain, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 2)] at hrescaled
  norm_num at hrescaled ⊢
  linarith

/-- Oriented scalar Taylor remainder for one literal post-kick hidden coordinate.
The interval orientation is the one used by `taylor_mean_remainder_bound`; the opposite
orientation is obtained by swapping the endpoints. -/
theorem abs_postFirstKick_hiddenCoordinate_sub_tangent_le_of_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ) (i : Fin r)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hxy : x ≤ y) :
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
      ((n : ℝ) *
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
  by_cases heq : x = y
  · subst y
    simp
  · have hxy' : x < y := lt_of_le_of_ne hxy heq
    have hf : ContDiff ℝ 2 f := by
      dsimp only [f, fixed, post]
      unfold hiddenCoordinate innerFeature
      fun_prop
    have hsecond : ∀ t ∈ Icc x y,
        ‖iteratedDerivWithin 2 f (Icc x y) t‖ ≤ C := by
      intro t ht
      have htSource : t ∈ Icc (-1 : ℝ) 1 :=
        ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hxy')
          hf.contDiffAt ht,
        ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
          hf.contDiffAt htSource,
        Real.norm_eq_abs]
      simpa only [f, fixed, post, C] using
        fullEntryEvent_abs_postFirstKick_physicalHiddenSecondDerivative_le
          B A W H hB hA hW hH z hz target expansion htSource i
    have htaylor := taylor_mean_remainder_bound
      (f := f) (a := x) (b := y) (C := C) (x := y) (n := 1)
        hxy hf.contDiffOn ⟨hxy, le_rfl⟩ hsecond
    have hfirst : iteratedDerivWithin 1 f (Icc x y) x =
        initializationPostFirstKickTangentVector target expansion z x i := by
      rw [iteratedDerivWithin_one]
      change derivWithin (hiddenCoordinate fixed post i) (Icc x y) x =
        hiddenCoordinateCompactifiedDividedDifference fixed post i x x
      rw [(hasDerivAt_hiddenCoordinate fixed post i x).hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Icc hxy').uniqueDiffWithinAt (left_mem_Icc.mpr hxy)),
        hiddenCoordinateCompactifiedDividedDifference, if_pos rfl,
        (hasDerivAt_hiddenCoordinate fixed post i x).deriv]
    have hpoly : taylorWithinEval f 1 (Icc x y) x y =
        f x + (y - x) * initializationPostFirstKickTangentVector
          target expansion z x i := by
      rw [show (1 : ℕ) = 0 + 1 by norm_num, taylorWithinEval_succ,
        taylor_within_zero_eval, hfirst]
      norm_num
    rw [hpoly, Real.norm_eq_abs] at htaylor
    norm_num [Nat.factorial_one] at htaylor
    simpa only [f, C] using htaylor

/-- Difference of squared chord lengths from a vector Taylor remainder. -/
theorem abs_norm_sq_sub_scaled_tangent_sq_le
    {r : ℕ} (chord tangent remainder : EuclideanSpace ℝ (Fin r))
    (delta M : ℝ) (hdecomp : chord = delta • tangent + remainder)
    (hrem : ‖remainder‖ ≤ M * delta ^ 2) (hM : 0 ≤ M) :
    |‖chord‖ ^ 2 - delta ^ 2 * ‖tangent‖ ^ 2| ≤
      (M * delta ^ 2) * (2 * |delta| * ‖tangent‖ + M * delta ^ 2) := by
  have hscaled : ‖delta • tangent‖ = |delta| * ‖tangent‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hchord : ‖chord‖ ≤ |delta| * ‖tangent‖ + M * delta ^ 2 := by
    calc
      ‖chord‖ = ‖delta • tangent + remainder‖ := by rw [hdecomp]
      _ ≤ ‖delta • tangent‖ + ‖remainder‖ := norm_add_le _ _
      _ = |delta| * ‖tangent‖ + ‖remainder‖ := by rw [hscaled]
      _ ≤ |delta| * ‖tangent‖ + M * delta ^ 2 :=
        add_le_add (le_refl _) hrem
  have hfactor :
      |‖chord‖ ^ 2 - ‖delta • tangent‖ ^ 2| ≤
        ‖remainder‖ * (‖chord‖ + ‖delta • tangent‖) := by
    calc
      |‖chord‖ ^ 2 - ‖delta • tangent‖ ^ 2| =
          |‖chord‖ - ‖delta • tangent‖| *
            (‖chord‖ + ‖delta • tangent‖) := by
        rw [show ‖chord‖ ^ 2 - ‖delta • tangent‖ ^ 2 =
          (‖chord‖ - ‖delta • tangent‖) *
            (‖chord‖ + ‖delta • tangent‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      _ ≤ ‖chord - delta • tangent‖ *
          (‖chord‖ + ‖delta • tangent‖) := by
        gcongr
        exact abs_norm_sub_norm_le chord (delta • tangent)
      _ = ‖remainder‖ * (‖chord‖ + ‖delta • tangent‖) := by
        rw [hdecomp]
        simp
  rw [hscaled, mul_pow, sq_abs] at hfactor
  calc
    |‖chord‖ ^ 2 - delta ^ 2 * ‖tangent‖ ^ 2| ≤
        ‖remainder‖ * (‖chord‖ + |delta| * ‖tangent‖) := hfactor
    _ ≤ (M * delta ^ 2) *
        ((|delta| * ‖tangent‖ + M * delta ^ 2) + |delta| * ‖tangent‖) := by
      gcongr
    _ = (M * delta ^ 2) * (2 * |delta| * ‖tangent‖ + M * delta ^ 2) := by ring

/-- On the nonnegative half-line, `a ↦ exp (-a)` is one-Lipschitz. -/
theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have hexp : Real.exp (-a) ≤ 1 := (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  have hone : 1 - Real.exp (-(b - a)) ≤ b - a := by
    linarith [Real.one_sub_le_exp_neg (b - a)]
  have hleft : |Real.exp (-a) - Real.exp (-b)| =
      Real.exp (-a) - Real.exp (-b) :=
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab)))
  have hright : |a - b| = b - a := by
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  rw [hleft, hright]
  calc
    Real.exp (-a) - Real.exp (-b) =
        Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [show -b = -a + -(b - a) by ring, Real.exp_add]
      ring
    _ ≤ Real.exp (-a) * (b - a) := by gcongr
    _ ≤ 1 * (b - a) := by gcongr
    _ = b - a := one_mul _

/-- Chord-square comparison immediately yields the pointwise nonlinear-versus-tangent
Gaussian estimate needed before local integration. -/
theorem abs_postKickGaussianKernel_sub_tangentKernel_le_of_chordSq
    {r : ℕ} (hr : r ≠ 0) (scale : ℝ) (hscale : scale ≠ 0)
    (Theta : ℝ → Fin r → ℝ) (tangent : EuclideanSpace ℝ (Fin r))
    (x u error : ℝ)
    (herror : |postKickHiddenCurveChordSq r Theta x (x + u / scale) -
      (u / scale) ^ 2 * ‖tangent‖ ^ 2| ≤ error) :
    |2 * postKickPopulationGaussianCovarianceKernel r Theta x (x + u / scale) -
        postKickPopulationTangentGaussianKernel scale tangent u| ≤
      error / (6 * (r : ℝ)) := by
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hrReal : (r : ℝ) ≠ 0 := ne_of_gt hrPos
  unfold postKickPopulationGaussianCovarianceKernel
    postKickPopulationTangentGaussianKernel
  have htwo (t : ℝ) : 2 * (t / 2) = t := by ring
  rw [htwo]
  have hnonlinear := postKickHiddenCurveChordSq_nonneg r Theta x (x + u / scale)
  let a := postKickHiddenCurveChordSq r Theta x (x + u / scale) / (6 * (r : ℝ))
  let b := ((u / scale) ^ 2 * ‖tangent‖ ^ 2) / (6 * (r : ℝ))
  have ha : 0 ≤ a := div_nonneg hnonlinear (by positivity)
  have hb : 0 ≤ b := by
    dsimp only [b]
    positivity
  have hlip := abs_exp_neg_sub_exp_neg_le (a := a) (b := b) ha hb
  calc
    |Real.exp (-(postKickHiddenCurveChordSq r Theta x (x + u / scale) /
          (6 * (r : ℝ)))) -
        Real.exp (-(‖tangent‖ ^ 2 / (6 * (r : ℝ) * scale ^ 2)) * u ^ 2)| ≤
        |a - b| := by
      convert hlip using 1 <;> dsimp only [a, b] <;>
        field_simp [hscale, hrReal] <;> ring
    _ = |postKickHiddenCurveChordSq r Theta x (x + u / scale) -
          (u / scale) ^ 2 * ‖tangent‖ ^ 2| / (6 * (r : ℝ)) := by
      dsimp only [a, b]
      rw [show postKickHiddenCurveChordSq r Theta x (x + u / scale) / (6 * (r : ℝ)) -
          (u / scale) ^ 2 * ‖tangent‖ ^ 2 / (6 * (r : ℝ)) =
          (postKickHiddenCurveChordSq r Theta x (x + u / scale) -
            (u / scale) ^ 2 * ‖tangent‖ ^ 2) / (6 * (r : ℝ)) by ring,
        abs_div, abs_of_pos (mul_pos (by norm_num) hrPos)]
    _ ≤ error / (6 * (r : ℝ)) := by gcongr

end

end MMNNTrain
