import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorFixedOrderTail

/-!
The degenerate branch of the fixed-order hidden Taylor tail: when its exact
Gaussian variance proxy vanishes at nonzero input width, every deterministic
linear coefficient, and hence the derivative itself, vanishes identically.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- A zero exact variance proxy at nonzero input width forces each coefficient
of the fixed source-rescaled hidden Taylor functional to vanish. -/
theorem sourceRescaledInnerTaylorLinearCoefficient_eq_zero_of_varianceProxy_eq_zero
    {n r : ℕ} (fixed : FixedParameters n r) (m : ℕ) (hn : n ≠ 0)
    (hvariance : sourceRescaledHiddenTaylorVarianceProxy fixed m = 0)
    (j : Fin n) : sourceRescaledInnerTaylorLinearCoefficient fixed m j = 0 := by
  have hvarianceReal : (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ) = 0 := by
    exact_mod_cast hvariance
  rw [coe_sourceRescaledHiddenTaylorVarianceProxy, trainableVariance_coe] at hvarianceReal
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : ∑ j, sourceRescaledInnerTaylorLinearCoefficient fixed m j ^ 2 = 0 := by
    apply (mul_eq_zero.mp hvarianceReal).resolve_left
    positivity
  have hsq : sourceRescaledInnerTaylorLinearCoefficient fixed m j ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg
      (sourceRescaledInnerTaylorLinearCoefficient fixed m k))).mp hsum j (Finset.mem_univ _)
  exact (sq_eq_zero_iff).mp hsq

/-- In the zero-variance branch, the initialized fixed-order source-rescaled
hidden Taylor derivative is pointwise zero. -/
theorem initialization_sourceRescaledHiddenTaylorDerivative_eq_zero_of_varianceProxy_eq_zero
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (m : ℕ) (hm : 0 < m)
    (hn : n ≠ 0) (hvariance : sourceRescaledHiddenTaylorVarianceProxy fixed m = 0)
    (z : InitializationCoordinate n r → ℝ) :
    iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
      (Icc 0 1) 0 = 0 := by
  rw [iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_linearPart
    fixed (decodeInitialization z).2 i m hm]
  unfold sourceRescaledHiddenTaylorLinearPart
  apply Finset.sum_eq_zero
  intro j _
  rw [sourceRescaledInnerTaylorLinearCoefficient_eq_zero_of_varianceProxy_eq_zero
    fixed m hn hvariance j, mul_zero]

/-- A strictly positive fixed-order tail event is null in the zero-variance
branch, without taking any union over orders or rows. -/
theorem initialization_sourceRescaledHiddenTaylorDerivative_absTail_measure_eq_zero_of_varianceProxy_eq_zero
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (m : ℕ) (hm : 0 < m)
    (hn : n ≠ 0) (hvariance : sourceRescaledHiddenTaylorVarianceProxy fixed m = 0)
    {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0|} = 0 := by
  have hset : {z : InitializationCoordinate n r → ℝ | ε ≤ |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
      (Icc 0 1) 0|} = ∅ := by
    ext z
    change ε ≤ |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
      (Icc 0 1) 0| ↔ False
    rw [initialization_sourceRescaledHiddenTaylorDerivative_eq_zero_of_varianceProxy_eq_zero
      fixed i m hm hn hvariance z]
    simp [not_le_of_gt hε]
  rw [hset]
  exact measureReal_empty

end

end MMNNTrain
