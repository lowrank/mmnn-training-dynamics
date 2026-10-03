import MMNNTrain.Model.Calculus.LineNetworkRegularity
import Mathlib.Analysis.Calculus.MeanValue

/-!
Exact residual caps on a negative affine-parameter segment.

The result deliberately separates the analytic first-variation cap from the
algebraic residual transfer.  It does not assert a nonlinear parameter-to-output
Lipschitz estimate; the supplied first-variation cap is integrated with the
standard convex mean-value inequality.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Changing trainable parameters changes a residual by exactly the corresponding
network-output difference. -/
theorem residual_parameterPerturb_sub_residual_eq_network_sub_network {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (target : ℝ → ℝ) (t x : ℝ) :
    residual fixed (parameterPerturb parameters direction t) target x -
        residual fixed parameters target x =
      network fixed (parameterPerturb parameters direction t) x -
        network fixed parameters x := by
  simp only [residual]
  ring

/-- A pointwise network-change cap transfers a base residual cap to an affine
parameter perturbation, with the two errors added exactly. -/
theorem abs_residual_parameterPerturb_le_of_abs_residual_le_and_abs_network_sub_le
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (target : ℝ → ℝ) (t residualCap networkChangeCap : ℝ)
    (hbase : ∀ x, |residual fixed parameters target x| ≤ residualCap)
    (hchange : ∀ x,
      |network fixed (parameterPerturb parameters direction t) x - network fixed parameters x| ≤
        networkChangeCap) (x : ℝ) :
    |residual fixed (parameterPerturb parameters direction t) target x| ≤
      residualCap + networkChangeCap := by
  calc
    |residual fixed (parameterPerturb parameters direction t) target x| =
        |residual fixed parameters target x +
          (residual fixed (parameterPerturb parameters direction t) target x -
            residual fixed parameters target x)| := by
          congr 1
          ring
    _ ≤ |residual fixed parameters target x| +
        |residual fixed (parameterPerturb parameters direction t) target x -
          residual fixed parameters target x| := abs_add_le _ _
    _ = |residual fixed parameters target x| +
        |network fixed (parameterPerturb parameters direction t) x - network fixed parameters x| :=
      by rw [residual_parameterPerturb_sub_residual_eq_network_sub_network]
    _ ≤ residualCap + networkChangeCap := add_le_add (hbase x) (hchange x)

/-- A uniform pointwise cap on the actual output first variation controls the
network displacement over the negative segment `[-eta, 0]`. -/
theorem abs_network_parameterPerturb_sub_network_le_of_abs_networkFirstVariationAlong_le
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (eta firstVariationCap : ℝ) (heta : 0 ≤ eta)
    (hvariation : ∀ u ∈ Icc (-eta) 0, ∀ x,
      |networkFirstVariationAlong fixed parameters direction u x| ≤ firstVariationCap) :
    ∀ t ∈ Icc (-eta) 0, ∀ x,
      |network fixed (parameterPerturb parameters direction t) x - network fixed parameters x| ≤
        eta * firstVariationCap := by
  intro t ht x
  have hzero : (0 : ℝ) ∈ Icc (-eta) 0 := by
    constructor <;> linarith
  have hmean := (convex_Icc (-eta) 0).norm_image_sub_le_of_norm_deriv_le
    (f := fun u : ℝ => network fixed (parameterPerturb parameters direction u) x)
    (fun u _ ↦
      (hasDerivAt_network_parameterPerturb_along fixed parameters direction u x).differentiableAt)
    (fun u hu ↦ by
      rw [(hasDerivAt_network_parameterPerturb_along fixed parameters direction u x).deriv]
      simpa only [Real.norm_eq_abs] using hvariation u hu x) hzero ht
  have htime : ‖t - 0‖ ≤ eta := by
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.1]
  have hcap : 0 ≤ firstVariationCap := (abs_nonneg _).trans (hvariation t ht x)
  calc
    |network fixed (parameterPerturb parameters direction t) x - network fixed parameters x| =
        ‖network fixed (parameterPerturb parameters direction t) x - network fixed parameters x‖ :=
      by rw [Real.norm_eq_abs]
    _ = ‖network fixed (parameterPerturb parameters direction t) x -
        network fixed (parameterPerturb parameters direction 0) x‖ := by
      rw [parameterPerturb_zero]
    _ ≤ firstVariationCap * ‖t - 0‖ := hmean
    _ ≤ firstVariationCap * eta := mul_le_mul_of_nonneg_left htime hcap
    _ = eta * firstVariationCap := mul_comm _ _

/-- A base residual cap and a time-uniform first-variation cap give a literal
residual cap everywhere on the actual negative gradient-descent segment. -/
theorem abs_residual_parameterPerturb_le_of_abs_residual_le_and_abs_networkFirstVariationAlong_le
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (target : ℝ → ℝ) (eta residualCap firstVariationCap : ℝ) (heta : 0 ≤ eta)
    (hbase : ∀ x, |residual fixed parameters target x| ≤ residualCap)
    (hvariation : ∀ u ∈ Icc (-eta) 0, ∀ x,
      |networkFirstVariationAlong fixed parameters direction u x| ≤ firstVariationCap) :
    ∀ t ∈ Icc (-eta) 0, ∀ x,
      |residual fixed (parameterPerturb parameters direction t) target x| ≤
        residualCap + eta * firstVariationCap := by
  intro t ht x
  apply abs_residual_parameterPerturb_le_of_abs_residual_le_and_abs_network_sub_le
    fixed parameters direction target t residualCap (eta * firstVariationCap) hbase
  intro y
  exact abs_network_parameterPerturb_sub_network_le_of_abs_networkFirstVariationAlong_le
    fixed parameters direction eta firstVariationCap heta hvariation t ht y

end

end MMNNTrain
