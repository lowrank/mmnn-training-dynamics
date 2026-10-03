import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenCoordinateTaylor

/-!
Taylor envelopes for the actual MMNN outer affine phase.  This completes the
linear layers of the nested-sine source-column calculation; only the final
outer sine composition remains.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The explicit positive-order derivative envelope for one rescaled outer
affine phase. -/
def outerPhaseDerivativeEnvelope {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (m : ℕ) : ℝ :=
  ∑ i, |fixed.outerWeight k i| *
    ∑ j, |trainable.hiddenWeight i j| * |2 * fixed.innerFrequency j| ^ m

/-- Rescaling commutes with the fixed outer affine map applied to the hidden
coordinates. -/
theorem sourceTaylorRescaled_outerPhase {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (k : Fin n) :
    sourceTaylorRescaled (outerPhase fixed trainable k) =
      fun t => fixed.outerBias k + ∑ i, fixed.outerWeight k i *
        sourceTaylorRescaled (hiddenCoordinate fixed trainable i) t := by
  rfl

/-- The rescaled outer phase is smooth at every finite order. -/
theorem contDiff_sourceTaylorRescaled_outerPhase {n r : ℕ}
    (m : ℕ) (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (k : Fin n) :
    ContDiff ℝ m (sourceTaylorRescaled (outerPhase fixed trainable k)) := by
  rw [sourceTaylorRescaled_outerPhase]
  apply contDiff_const.add
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul
    (contDiff_sourceTaylorRescaled_hiddenCoordinate m fixed trainable i)

/-- Every positive-order rescaled derivative of an outer phase is controlled
by the fixed outer row times the hidden-coordinate envelopes. -/
theorem norm_iteratedDerivWithin_sourceTaylorRescaled_outerPhase_le {n r : ℕ}
    (m : ℕ) (hm : 0 < m) (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (y : ℝ)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDerivWithin m (sourceTaylorRescaled (outerPhase fixed trainable k))
        (Icc 0 1) y‖ ≤
      ∑ i, |fixed.outerWeight k i| *
        ∑ j, |trainable.hiddenWeight i j| * |2 * fixed.innerFrequency j| ^ m := by
  have hcont : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      ContDiffWithinAt ℝ m (fun z => fixed.outerWeight k i *
        sourceTaylorRescaled (hiddenCoordinate fixed trainable i) z) (Icc 0 1) y := by
    intro i _
    have hhidden : ContDiffWithinAt ℝ m
        (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) y := by
      exact (contDiff_sourceTaylorRescaled_hiddenCoordinate m fixed trainable i).contDiffWithinAt
    simpa using (contDiffWithinAt_const (c := fixed.outerWeight k i)).mul hhidden
  rw [sourceTaylorRescaled_outerPhase]
  rw [iteratedDerivWithin_const_add hm]
  rw [iteratedDerivWithin_fun_sum hy (uniqueDiffOn_Icc (by norm_num)) hcont]
  calc
    ‖∑ i, iteratedDerivWithin m (fun z => fixed.outerWeight k i *
        sourceTaylorRescaled (hiddenCoordinate fixed trainable i) z) (Icc 0 1) y‖ ≤
        ∑ i, ‖iteratedDerivWithin m (fun z => fixed.outerWeight k i *
          sourceTaylorRescaled (hiddenCoordinate fixed trainable i) z) (Icc 0 1) y‖ :=
      norm_sum_le _ _
    _ = ∑ i, |fixed.outerWeight k i| *
        ‖iteratedDerivWithin m (sourceTaylorRescaled (hiddenCoordinate fixed trainable i))
          (Icc 0 1) y‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [iteratedDerivWithin_const_mul_field]
      simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ ∑ i, |fixed.outerWeight k i| *
        ∑ j, |trainable.hiddenWeight i j| * |2 * fixed.innerFrequency j| ^ m := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (norm_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le m hm
          fixed trainable i y hy)
        (abs_nonneg _)

/-- The outer-phase derivative envelope is nonnegative. -/
theorem outerPhaseDerivativeEnvelope_nonneg {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (k : Fin n) (m : ℕ) :
    0 ≤ outerPhaseDerivativeEnvelope fixed trainable k m := by
  unfold outerPhaseDerivativeEnvelope
  exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))

/-- The named outer-phase envelope controls every positive-order rescaled
derivative. -/
theorem norm_iteratedDerivWithin_sourceTaylorRescaled_outerPhase_le_envelope {n r : ℕ}
    (m : ℕ) (hm : 0 < m) (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (k : Fin n) (y : ℝ)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDerivWithin m (sourceTaylorRescaled (outerPhase fixed trainable k))
        (Icc 0 1) y‖ ≤ outerPhaseDerivativeEnvelope fixed trainable k m := by
  simpa only [outerPhaseDerivativeEnvelope] using
    norm_iteratedDerivWithin_sourceTaylorRescaled_outerPhase_le m hm fixed trainable k y hy

/-- An actual outer phase belongs to normalized source `L²`. -/
theorem outerPhase_memLpTwo {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (k : Fin n) :
    MemLp (outerPhase fixed trainable k) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq (continuous_outerPhase fixed trainable k).aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact ((continuous_outerPhase fixed trainable k).pow 2).integrableOn_Icc
    |>.smul_measure (by norm_num)

/-- The direct source Taylor candidate for an actual outer phase has a
factorial normalized-`L²` remainder bound. -/
theorem norm_sub_outerPhase_sourceTaylorPolynomialTestL2_le {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (M : ℕ) :
    ‖(outerPhase_memLpTwo fixed trainable k).toLp (outerPhase fixed trainable k) -
        sourcePolynomialTestL2 (sourceTaylorPolynomial (outerPhase fixed trainable k) M)‖ ≤
      (∑ i, |fixed.outerWeight k i| *
        ∑ j, |trainable.hiddenWeight i j| *
          |2 * fixed.innerFrequency j| ^ (M + 1)) / M.factorial := by
  apply norm_sub_sourceTaylorPolynomialTestL2_le
    (outerPhase_memLpTwo fixed trainable k)
    (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun j _ =>
        mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)))
    (C := ∑ i, |fixed.outerWeight k i| *
      ∑ j, |trainable.hiddenWeight i j| *
        |2 * fixed.innerFrequency j| ^ (M + 1))
  · rw [sourceTaylorRescaled_outerPhase]
    apply (contDiff_const.add ?_).contDiffOn
    apply ContDiff.sum
    intro i _
    exact contDiff_const.mul
      (contDiff_sourceTaylorRescaled_hiddenCoordinate (M + 1) fixed trainable i)
  · intro y hy
    exact norm_iteratedDerivWithin_sourceTaylorRescaled_outerPhase_le (M + 1)
      (Nat.succ_pos M) fixed trainable k y hy

end

end MMNNTrain
