import MMNNTrain.Initialization.Fields.Uniform.InitializationAffineSineSumTaylor
import MMNNTrain.Model.Calculus.ResidualRegularity

/-!
The direct Taylor envelope for the nonconstant part of an actual MMNN hidden
coordinate.  The next analytic layer is the outer sine composed with this
coordinate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Rescaling a hidden coordinate leaves its bias fixed and doubles the
frequencies of its finite inner-feature sum. -/
theorem sourceTaylorRescaled_hiddenCoordinate {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (i : Fin r) :
    sourceTaylorRescaled (hiddenCoordinate fixed trainable i) =
      fun t => trainable.hiddenBias i +
        affineSineSum (trainable.hiddenWeight i)
          (fun j => 2 * fixed.innerFrequency j)
          (fun j => fixed.innerPhase j - fixed.innerFrequency j) t := by
  funext t
  unfold sourceTaylorRescaled hiddenCoordinate innerFeature affineSineSum affineSine
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring_nf

/-- The rescaled hidden coordinate is smooth at every finite order. -/
theorem contDiff_sourceTaylorRescaled_hiddenCoordinate {n r : ℕ}
    (m : ℕ) (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (i : Fin r) :
    ContDiff ℝ m (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) := by
  rw [sourceTaylorRescaled_hiddenCoordinate]
  apply contDiff_const.add
  unfold affineSineSum
  apply ContDiff.sum
  intro j _
  apply contDiff_const.mul
  unfold affineSine
  fun_prop

/-- Every positive-order rescaled derivative of a hidden coordinate is
controlled by the weighted inner-frequency envelope. -/
theorem norm_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le {n r : ℕ}
    (m : ℕ) (hm : 0 < m) (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) (y : ℝ)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖iteratedDerivWithin m (sourceTaylorRescaled (hiddenCoordinate fixed trainable i))
        (Icc 0 1) y‖ ≤
      ∑ j, |trainable.hiddenWeight i j| * |2 * fixed.innerFrequency j| ^ m := by
  rw [sourceTaylorRescaled_hiddenCoordinate]
  rw [iteratedDerivWithin_const_add hm]
  exact norm_iteratedDerivWithin_affineSineSum_le m (trainable.hiddenWeight i)
    (fun j => 2 * fixed.innerFrequency j)
    (fun j => fixed.innerPhase j - fixed.innerFrequency j) y hy

/-- An actual hidden coordinate belongs to normalized source `L²`. -/
theorem hiddenCoordinate_memLpTwo {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r) (i : Fin r) :
    MemLp (hiddenCoordinate fixed trainable i) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq
    (continuous_hiddenCoordinate fixed trainable i).aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact ((continuous_hiddenCoordinate fixed trainable i).pow 2).integrableOn_Icc
    |>.smul_measure (by norm_num)

/-- The direct source Taylor candidate for an actual hidden coordinate has a
factorial normalized-`L²` remainder bound. -/
theorem norm_sub_hiddenCoordinate_sourceTaylorPolynomialTestL2_le {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (M : ℕ) :
    ‖(hiddenCoordinate_memLpTwo fixed trainable i).toLp (hiddenCoordinate fixed trainable i) -
        sourcePolynomialTestL2 (sourceTaylorPolynomial (hiddenCoordinate fixed trainable i) M)‖ ≤
      (∑ j, |trainable.hiddenWeight i j| *
        |2 * fixed.innerFrequency j| ^ (M + 1)) / M.factorial := by
  apply norm_sub_sourceTaylorPolynomialTestL2_le
    (hiddenCoordinate_memLpTwo fixed trainable i)
    (Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
    (C := ∑ j, |trainable.hiddenWeight i j| *
      |2 * fixed.innerFrequency j| ^ (M + 1))
  · rw [sourceTaylorRescaled_hiddenCoordinate]
    unfold affineSineSum affineSine
    fun_prop
  · intro y hy
    exact norm_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le (M + 1)
      (Nat.succ_pos M) fixed trainable i y hy

end

end MMNNTrain
