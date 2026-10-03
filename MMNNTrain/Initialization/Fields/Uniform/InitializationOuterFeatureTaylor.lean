import MMNNTrain.Initialization.Fields.Uniform.InitializationOuterPhaseTaylor
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
The direct Taylor envelope for the actual outer sine feature.  Mathlib's
Faà di Bruno theorem supplies the finite ordered-partition formula, avoiding
a bespoke expansion of nested-sine derivatives.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ContDiff

noncomputable section

/-- The ordered-partition derivative envelope for a rescaled outer feature. -/
def outerFeatureDerivativeEnvelope {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (m : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition m, ∏ j,
    outerPhaseDerivativeEnvelope fixed trainable k (c.partSize j)

/-- The outer-feature derivative envelope is nonnegative. -/
theorem outerFeatureDerivativeEnvelope_nonneg {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (k : Fin n) (m : ℕ) :
    0 ≤ outerFeatureDerivativeEnvelope fixed trainable k m := by
  unfold outerFeatureDerivativeEnvelope
  exact Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun j _ =>
    outerPhaseDerivativeEnvelope_nonneg fixed trainable k (c.partSize j)

/-- Source rescaling commutes with the final outer-sine composition. -/
theorem sourceTaylorRescaled_outerFeature {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (k : Fin n) :
    sourceTaylorRescaled (outerFeature fixed trainable k) =
      Real.sin ∘ sourceTaylorRescaled (outerPhase fixed trainable k) := by
  rfl

/-- The rescaled outer feature is smooth at every finite order. -/
theorem contDiff_sourceTaylorRescaled_outerFeature {n r : ℕ}
    (m : ℕ) (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (k : Fin n) :
    ContDiff ℝ m (sourceTaylorRescaled (outerFeature fixed trainable k)) := by
  rw [sourceTaylorRescaled_outerFeature]
  exact Real.contDiff_sin.comp
    (contDiff_sourceTaylorRescaled_outerPhase m fixed trainable k)

/-- Faà di Bruno and the outer-phase envelope control every rescaled outer
feature derivative by an explicit finite ordered-partition sum. -/
theorem norm_iteratedDerivWithin_sourceTaylorRescaled_outerFeature_le {n r : ℕ}
    (m : ℕ) (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDerivWithin m (sourceTaylorRescaled (outerFeature fixed trainable k))
        (Icc 0 1) y‖ ≤ outerFeatureDerivativeEnvelope fixed trainable k m := by
  rw [sourceTaylorRescaled_outerFeature]
  rw [iteratedDerivWithin_comp_eq_sum_orderedFinpartition
    Real.contDiff_sin.contDiffAt
    (contDiff_sourceTaylorRescaled_outerPhase m fixed trainable k).contDiffWithinAt
    uniqueDiffOn_univ (uniqueDiffOn_Icc (by norm_num)) hy (mapsTo_univ _ _)
    (show (m : ℕ∞ω) ≤ (m : ℕ∞ω) from le_rfl)]
  calc
    ‖∑ c : OrderedFinpartition m,
        iteratedDerivWithin c.length Real.sin univ
          (sourceTaylorRescaled (outerPhase fixed trainable k) y) *
          ∏ j, iteratedDerivWithin (c.partSize j)
            (sourceTaylorRescaled (outerPhase fixed trainable k)) (Icc 0 1) y‖ ≤
        ∑ c : OrderedFinpartition m,
          ‖iteratedDerivWithin c.length Real.sin univ
            (sourceTaylorRescaled (outerPhase fixed trainable k) y) *
            ∏ j, iteratedDerivWithin (c.partSize j)
              (sourceTaylorRescaled (outerPhase fixed trainable k)) (Icc 0 1) y‖ :=
      norm_sum_le _ _
    _ ≤ outerFeatureDerivativeEnvelope fixed trainable k m := by
      unfold outerFeatureDerivativeEnvelope
      apply Finset.sum_le_sum
      intro c _
      rw [norm_mul, norm_prod]
      calc
        ‖iteratedDerivWithin c.length Real.sin univ
            (sourceTaylorRescaled (outerPhase fixed trainable k) y)‖ *
            ∏ j, ‖iteratedDerivWithin (c.partSize j)
              (sourceTaylorRescaled (outerPhase fixed trainable k)) (Icc 0 1) y‖ ≤
            1 * ∏ j, ‖iteratedDerivWithin (c.partSize j)
              (sourceTaylorRescaled (outerPhase fixed trainable k)) (Icc 0 1) y‖ :=
          mul_le_mul_of_nonneg_right (by
            rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_univ
              Real.contDiff_sin.contDiffAt (mem_univ _), Real.norm_eq_abs]
            exact Real.abs_iteratedDeriv_sin_le_one c.length _)
            (Finset.prod_nonneg fun j _ => norm_nonneg _)
        _ = ∏ j, ‖iteratedDerivWithin (c.partSize j)
              (sourceTaylorRescaled (outerPhase fixed trainable k)) (Icc 0 1) y‖ := by simp
        _ ≤ ∏ j, outerPhaseDerivativeEnvelope fixed trainable k (c.partSize j) := by
          refine Finset.prod_le_prod (fun j _ => norm_nonneg _) ?_
          intro j _
          exact norm_iteratedDerivWithin_sourceTaylorRescaled_outerPhase_le_envelope
            (c.partSize j) (c.partSize_pos j) fixed trainable k y hy

/-- The direct source Taylor candidate for an actual outer feature has a
factorial normalized-`L²` remainder bound. -/
theorem norm_sub_outerFeature_sourceTaylorPolynomialTestL2_le {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (M : ℕ) :
    ‖(outerFeature_memLpTwo fixed trainable k).toLp (outerFeature fixed trainable k) -
        sourcePolynomialTestL2 (sourceTaylorPolynomial (outerFeature fixed trainable k) M)‖ ≤
      outerFeatureDerivativeEnvelope fixed trainable k (M + 1) / M.factorial := by
  apply norm_sub_sourceTaylorPolynomialTestL2_le
    (outerFeature_memLpTwo fixed trainable k)
    (outerFeatureDerivativeEnvelope_nonneg fixed trainable k (M + 1))
    (contDiff_sourceTaylorRescaled_outerFeature (M + 1) fixed trainable k).contDiffOn
  intro y hy
  exact norm_iteratedDerivWithin_sourceTaylorRescaled_outerFeature_le
    (M + 1) fixed trainable k y hy

end

end MMNNTrain
