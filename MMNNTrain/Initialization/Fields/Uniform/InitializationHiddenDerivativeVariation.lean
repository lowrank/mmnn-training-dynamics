import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenCoordinateTaylor
import Mathlib.Analysis.Calculus.MeanValue

/-!
Deterministic variation control for source-rescaled hidden-coordinate
derivatives on the source interval. This is the local analytic ingredient for
a later finite-net argument, without any probabilistic or outer-layer step.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On the source interval, the variation of the `m`th source-rescaled hidden
derivative is controlled by the existing `(m + 1)`st derivative envelope. -/
theorem norm_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_sub_le
    {n r : ℕ} (m : ℕ) (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) y -
      iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) x‖ ≤
      (∑ j, |trainable.hiddenWeight i j| *
        |2 * fixed.innerFrequency j| ^ (m + 1)) * |y - x| := by
  let f := sourceTaylorRescaled (hiddenCoordinate fixed trainable i)
  have hf : ContDiff ℝ (m + 1) f := by
    exact contDiff_sourceTaylorRescaled_hiddenCoordinate (m + 1) fixed trainable i
  have hfm : ContDiff ℝ m f := by
    exact contDiff_sourceTaylorRescaled_hiddenCoordinate m fixed trainable i
  have hdiff : Differentiable ℝ (iteratedDeriv m f) :=
    hf.differentiable_iteratedDeriv' m
  have hbound : ∀ z ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv (m + 1) f z‖ ≤
        ∑ j, |trainable.hiddenWeight i j| * |2 * fixed.innerFrequency j| ^ (m + 1) := by
    intro z hz
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      hf.contDiffAt hz]
    exact norm_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le
      (m + 1) (Nat.succ_pos m) fixed trainable i z hz
  have hvariation := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := iteratedDeriv m f) (s := Icc (0 : ℝ) 1)
    (fun z _ => hdiff z)
    (fun z hz => by
      rw [← iteratedDeriv_succ]
      exact hbound z hz)
    (convex_Icc _ _) hx hy
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      hfm.contDiffAt hx,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      hfm.contDiffAt hy]
  simpa only [Real.norm_eq_abs] using hvariation

/-- A finite mesh of pointwise derivative bounds and the adjacent-order
envelope control the same source-rescaled hidden derivative everywhere on the
source interval. The mesh covering property is an explicit hypothesis. -/
theorem abs_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le_of_finite_mesh
    {n r : ℕ} (m : ℕ) (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r)
    (mesh : Finset ℝ) {M δ : ℝ}
    (hmesh : ∀ x ∈ Icc (0 : ℝ) 1, ∃ q ∈ mesh,
      q ∈ Icc (0 : ℝ) 1 ∧ |x - q| ≤ δ)
    (hpoint : ∀ q ∈ mesh,
      |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) q| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) x| ≤
      M + (∑ j, |trainable.hiddenWeight i j| *
        |2 * fixed.innerFrequency j| ^ (m + 1)) * δ := by
  obtain ⟨q, hqmesh, hq, hdist⟩ := hmesh x hx
  have hvariation := norm_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_sub_le
    m fixed trainable i hq hx
  have henvelopeNonneg : 0 ≤ ∑ j, |trainable.hiddenWeight i j| *
      |2 * fixed.innerFrequency j| ^ (m + 1) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)
  calc
    |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) x| =
        |iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) q +
          (iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) x -
            iteratedDerivWithin m
              (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) q)| := by
          congr 1
          ring
    _ ≤ |iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) q| +
        |iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) x -
          iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) q| :=
      abs_add_le _ _
    _ ≤ M + (∑ j, |trainable.hiddenWeight i j| *
          |2 * fixed.innerFrequency j| ^ (m + 1)) * |x - q| := by
      rw [← Real.norm_eq_abs]
      exact add_le_add (hpoint q hqmesh) hvariation
    _ ≤ M + (∑ j, |trainable.hiddenWeight i j| *
          |2 * fixed.innerFrequency j| ^ (m + 1)) * δ := by
      gcongr

end

end MMNNTrain
