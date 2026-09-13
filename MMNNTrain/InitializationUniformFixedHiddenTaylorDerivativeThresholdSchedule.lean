import MMNNTrain.InitializationUniformFixedHiddenTaylorDerivativeAllOrderTail

/-!
An explicit summable threshold schedule for the all-positive-order hidden
Taylor Gaussian union bound.  This is only a numerical tail-series lemma: it
does not supply a complex-circle estimate or an outer-layer conclusion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The square-root-order schedule matched to the variance proxy `4^m / 3`.
At positive order it turns the Gaussian exponent exactly into `-m`. -/
def uniformFixedBlockHiddenTaylorSummableThreshold (m : ℕ) : ℝ :=
  √(2 * ((4 : ℝ) ^ m / 3) * m)

theorem uniformFixedBlockHiddenTaylorSummableThreshold_pos {m : ℕ} (hm : 0 < m) :
    0 < uniformFixedBlockHiddenTaylorSummableThreshold m := by
  apply Real.sqrt_pos.2
  positivity

theorem uniformFixedBlockHiddenTaylorSummableThreshold_gaussian_exponent (m : ℕ) :
    -uniformFixedBlockHiddenTaylorSummableThreshold m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3)) = -(m : ℝ) := by
  rw [uniformFixedBlockHiddenTaylorSummableThreshold, Real.sq_sqrt]
  · field_simp
  · positivity

/-- The numerical Gaussian-tail summand associated to the summable schedule. -/
def uniformFixedBlockHiddenTaylorSummableThresholdTail (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (2 * Real.exp
      (-uniformFixedBlockHiddenTaylorSummableThreshold m ^ 2 /
        (2 * ((4 : ℝ) ^ m / 3))))

theorem uniformFixedBlockHiddenTaylorSummableThreshold_tail_eq (m : ℕ) :
    uniformFixedBlockHiddenTaylorSummableThresholdTail m =
      ENNReal.ofReal (2 * Real.exp (-(m : ℝ))) := by
  unfold uniformFixedBlockHiddenTaylorSummableThresholdTail
  rw [uniformFixedBlockHiddenTaylorSummableThreshold_gaussian_exponent]

theorem summable_positiveOrder_exp_neg_gaussian_tails :
    Summable (fun m : {m : ℕ // 0 < m} =>
      Real.toNNReal (2 * Real.exp (-(m : ℝ)))) := by
  apply NNReal.summable_coe.mp
  refine ((Real.summable_exp_neg_nat.mul_left 2).subtype fun m : ℕ => 0 < m).congr ?_
  intro m
  simp only [Function.comp_apply]
  rw [Real.coe_toNNReal]
  positivity

theorem summable_uniformFixedBlockHiddenTaylorSummableThreshold_tails :
    Summable (fun m : {m : ℕ // 0 < m} =>
      (uniformFixedBlockHiddenTaylorSummableThresholdTail m).toNNReal) := by
  have htail : (fun m : {m : ℕ // 0 < m} =>
      (uniformFixedBlockHiddenTaylorSummableThresholdTail m).toNNReal) =
      fun m : {m : ℕ // 0 < m} => Real.toNNReal (2 * Real.exp (-(m : ℝ))) := by
    funext m
    rw [uniformFixedBlockHiddenTaylorSummableThreshold_tail_eq]
    change (Real.toNNReal (2 * Real.exp (-(m : ℝ)) : ℝ) : ℝ≥0∞).toNNReal = _
    rfl
  rw [htail]
  exact summable_positiveOrder_exp_neg_gaussian_tails

theorem tsum_uniformFixedBlockHiddenTaylorSummableThreshold_tails_ne_top :
    (∑' m : {m : ℕ // 0 < m},
      uniformFixedBlockHiddenTaylorSummableThresholdTail m) ≠ ∞ := by
  rw [show (fun m : {m : ℕ // 0 < m} =>
      uniformFixedBlockHiddenTaylorSummableThresholdTail m) =
      fun m : {m : ℕ // 0 < m} => (ENNReal.ofReal (2 * Real.exp (-(m : ℝ)))) from by
        funext m
        exact uniformFixedBlockHiddenTaylorSummableThreshold_tail_eq m]
  simp only [ENNReal.ofReal]
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.2
    (NNReal.summable_coe.mpr summable_positiveOrder_exp_neg_gaussian_tails)

theorem tsum_uniformFixedBlockHiddenTaylorSummableThreshold_tails_lt_top :
    (∑' m : {m : ℕ // 0 < m},
      uniformFixedBlockHiddenTaylorSummableThresholdTail m) < ∞ :=
  lt_top_iff_ne_top.2 tsum_uniformFixedBlockHiddenTaylorSummableThreshold_tails_ne_top

/-- The all-positive-order tail theorem specialized to the explicit summable
schedule.  The remaining finite-row factor is deliberately left to the caller. -/
theorem initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrder_summableThreshold_absTail_measure_le
    (n r : ℕ) (hn : n ≠ 0) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationUniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamilyAbsTailEvent
        n r uniformFixedBlockHiddenTaylorSummableThreshold) ≤
      ∑' p : Fin r × {m : ℕ // 0 < m},
        uniformFixedBlockHiddenTaylorSummableThresholdTail p.2 := by
  exact
    initialization_uniformFixedBlockHiddenTaylorDerivativeAllPositiveOrderThresholdFamily_absTail_measure_le_four_pow_div_three
      n r uniformFixedBlockHiddenTaylorSummableThreshold hn
      (fun m hm => uniformFixedBlockHiddenTaylorSummableThreshold_pos hm)

end

end MMNNTrain
