import MMNNTrain.Initialization.EntryKick.Output.InitializationActualPostKickStrictSplitBridge
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputContraction
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
The universal finite-source ridge effective-dimension bound.

For every finite source map, the ridge effective dimension is at most the
source width.  This is only finite-dimensional resolvent algebra; it does not
provide the sharper manuscript-scale bound required by the strict reference.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A positive finite-source Gram ridge has nonnegative inverse quadratic
form. -/
theorem finiteRankGramResolvent_quadratic_nonneg
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) (x : E) :
    0 ≤ inner ℝ (finiteRankGramResolvent T mu hmu x) x := by
  let A := finiteRankGramShift T mu
  let R := finiteRankGramResolvent T mu hmu
  have hresolve : A (R x) = x := by
    simpa only [A, R] using finiteRankGramResolvent_apply T hmu x
  have hshift_nonneg : 0 ≤ inner ℝ (A (R x)) (R x) := by
    change 0 ≤ inner ℝ
      ((ContinuousLinearMap.adjoint T) (T (R x)) + mu • R x) (R x)
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hmu.le (sq_nonneg _))
  calc
    0 ≤ inner ℝ (A (R x)) (R x) := hshift_nonneg
    _ = inner ℝ x (R x) := by rw [hresolve]
    _ = inner ℝ (R x) x := real_inner_comm _ _

/-- The finite-source ridge effective dimension never exceeds its source
width.  Thus every strict-reference feature map has the automatic coarse
bound `n`; only a sharper scale-sensitive estimate remains analytic. -/
theorem finiteSourceRidgeEffectiveDimension_le_width
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {mu : ℝ} (hmu : 0 < mu) :
    finiteSourceRidgeEffectiveDimension T mu hmu ≤ n := by
  unfold finiteSourceRidgeEffectiveDimension
  calc
    (∑ k : Fin n, inner ℝ
        (T (finiteRankGramResolvent T mu hmu (EuclideanSpace.basisFun (Fin n) ℝ k)))
        (T (EuclideanSpace.basisFun (Fin n) ℝ k))) ≤ ∑ _k : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      let v : InitialAmplitudeEuclideanSpace n := EuclideanSpace.basisFun (Fin n) ℝ k
      let u : InitialAmplitudeEuclideanSpace n := finiteRankGramResolvent T mu hmu v
      have hresolve : finiteRankGramShift T mu u = v := by
        simpa only [u] using finiteRankGramResolvent_apply T hmu v
      have hpositive : 0 ≤ inner ℝ u v := by
        simpa only [u] using finiteRankGramResolvent_quadratic_nonneg T hmu v
      have hdecompose : ContinuousLinearMap.adjoint T (T u) = v - mu • u := by
        apply eq_sub_iff_add_eq.mpr
        simpa only [finiteRankGramShift, ContinuousLinearMap.comp_apply, add_apply,
          smul_apply, ContinuousLinearMap.id_apply] using hresolve
      have hv : inner ℝ v v = 1 := by simp [v]
      change inner ℝ (T u) (T v) ≤ 1
      calc
        inner ℝ (T u) (T v) = inner ℝ (ContinuousLinearMap.adjoint T (T u)) v :=
          (ContinuousLinearMap.adjoint_inner_left T v (T u)).symm
        _ = inner ℝ (v - mu • u) v := by rw [hdecompose]
        _ = 1 - mu * inner ℝ u v := by
          rw [inner_sub_left, real_inner_smul_left, hv]
        _ ≤ 1 := sub_le_self _ (mul_nonneg hmu.le hpositive)
    _ = n := by simp

end

end MMNNTrain
