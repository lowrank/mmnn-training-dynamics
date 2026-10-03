import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorUniformVarianceTail

/-!
One fixed-source-point positive-order Gaussian tail for an initialized hidden
coordinate.  The source point is deterministic and lies in the rescaled source
interval.  This does not take a continuum supremum, form a net, or propagate
the estimate through the outer layer.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- The deterministic multiplier of a hidden weight in a positive-order
source-rescaled derivative evaluated at a fixed source point. -/
def sourceRescaledInnerTaylorLinearCoefficientAt {n r : ℕ}
    (fixed : FixedParameters n r) (m : ℕ) (t : ℝ) (j : Fin n) : ℝ :=
  (2 * fixed.innerFrequency j) ^ m *
    iteratedDeriv m Real.sin
      ((2 * fixed.innerFrequency j) * t +
        (fixed.innerPhase j - fixed.innerFrequency j))

/-- At a fixed point of the source interval, every positive-order derivative
of a source-rescaled hidden coordinate is a literal hidden-weight-row linear
functional. -/
theorem iteratedDerivWithin_sourceRescaled_hiddenCoordinate_eq_linearPartAt
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed trainable i)) (Icc 0 1) t =
      ∑ j, trainable.hiddenWeight i j *
        sourceRescaledInnerTaylorLinearCoefficientAt fixed m t j := by
  rw [sourceTaylorRescaled_hiddenCoordinate]
  rw [iteratedDerivWithin_const_add hm]
  unfold affineSineSum
  have hcont : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ContDiffWithinAt ℝ m
        (fun x => trainable.hiddenWeight i j *
          affineSine (2 * fixed.innerFrequency j)
            (fixed.innerPhase j - fixed.innerFrequency j) x)
        (Icc 0 1) t := by
    intro j _
    have hglobal : ContDiff ℝ m
        (affineSine (2 * fixed.innerFrequency j)
          (fixed.innerPhase j - fixed.innerFrequency j)) := by
      unfold affineSine
      exact Real.contDiff_sin.comp (by fun_prop)
    exact contDiffWithinAt_const.mul hglobal.contDiffWithinAt
  rw [iteratedDerivWithin_fun_sum (by simpa only [mem_Icc] using ht)
    (uniqueDiffOn_Icc (by norm_num)) hcont]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDerivWithin_const_mul_field]
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    (by
      unfold affineSine
      fun_prop : ContDiff ℝ m
        (affineSine (2 * fixed.innerFrequency j)
          (fixed.innerPhase j - fixed.innerFrequency j))).contDiffAt
      (by simpa only [mem_Icc] using ht)]
  rw [iteratedDeriv_affineSine]
  unfold sourceRescaledInnerTaylorLinearCoefficientAt
  rfl

/-- Each fixed-point coefficient obeys the same elementary frequency
envelope as its Taylor coefficient at the origin. -/
theorem abs_sourceRescaledInnerTaylorLinearCoefficientAt_le
    {n r : ℕ} (fixed : FixedParameters n r) (m : ℕ) (t : ℝ) (j : Fin n) :
    |sourceRescaledInnerTaylorLinearCoefficientAt fixed m t j| ≤
      |2 * fixed.innerFrequency j| ^ m := by
  unfold sourceRescaledInnerTaylorLinearCoefficientAt
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _)
    (Real.abs_iteratedDeriv_sin_le_one m _)

/-- The exact sub-Gaussian variance proxy for the positive-order derivative
at a deterministic source point. -/
def sourceRescaledHiddenTaylorAtVarianceProxy {n r : ℕ}
    (fixed : FixedParameters n r) (m : ℕ) (t : ℝ) : ℝ≥0 :=
  hiddenWeightRowLinearVarianceProxy n
    (sourceRescaledInnerTaylorLinearCoefficientAt fixed m t)

/-- Real-coordinate form of the fixed-point derivative's variance proxy. -/
theorem coe_sourceRescaledHiddenTaylorAtVarianceProxy {n r : ℕ}
    (fixed : FixedParameters n r) (m : ℕ) (t : ℝ) :
    (sourceRescaledHiddenTaylorAtVarianceProxy fixed m t : ℝ) =
      (trainableVariance n : ℝ) * ∑ j,
        sourceRescaledInnerTaylorLinearCoefficientAt fixed m t j ^ 2 := by
  unfold sourceRescaledHiddenTaylorAtVarianceProxy hiddenWeightRowLinearVarianceProxy
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Unit-frequency support bounds the fixed-point derivative's exact proxy
by the same `4^m / 3` envelope. -/
theorem sourceRescaledHiddenTaylorAtVarianceProxy_le_four_pow_div_three
    {n r : ℕ} (fixed : FixedParameters n r) (m : ℕ) (t : ℝ) (hn : n ≠ 0)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    (sourceRescaledHiddenTaylorAtVarianceProxy fixed m t : ℝ) ≤
      (4 : ℝ) ^ m / 3 := by
  rw [coe_sourceRescaledHiddenTaylorAtVarianceProxy, trainableVariance_coe]
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : ∑ j, sourceRescaledInnerTaylorLinearCoefficientAt fixed m t j ^ 2 ≤
      (n : ℝ) * (4 : ℝ) ^ m := by
    calc
      ∑ j, sourceRescaledInnerTaylorLinearCoefficientAt fixed m t j ^ 2 ≤
          ∑ _j : Fin n, (4 : ℝ) ^ m := by
        apply Finset.sum_le_sum
        intro j _
        have htwo : |2 * fixed.innerFrequency j| ≤ (2 : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith [hfrequency j, abs_nonneg (fixed.innerFrequency j)]
        have hcoefficient : |sourceRescaledInnerTaylorLinearCoefficientAt fixed m t j| ≤
            (2 : ℝ) ^ m :=
          (abs_sourceRescaledInnerTaylorLinearCoefficientAt_le fixed m t j).trans
            (pow_le_pow_left₀ (by positivity) htwo m)
        rw [← sq_abs]
        calc
          |sourceRescaledInnerTaylorLinearCoefficientAt fixed m t j| ^ 2 ≤
              ((2 : ℝ) ^ m) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcoefficient 2
          _ = (4 : ℝ) ^ m := by
            rw [← pow_mul]
            rw [Nat.mul_comm, pow_mul]
            norm_num
      _ = (n : ℝ) * (4 : ℝ) ^ m := by simp
  calc
    1 / (3 * (n : ℝ)) * ∑ j,
        sourceRescaledInnerTaylorLinearCoefficientAt fixed m t j ^ 2 ≤
        1 / (3 * (n : ℝ)) * ((n : ℝ) * (4 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (4 : ℝ) ^ m / 3 := by field_simp

/-- A real-valued uniform proxy used to state the fixed-point tail without a
zero-proxy case split. -/
def sourceRescaledHiddenTaylorUniformVarianceEnvelope (m : ℕ) : ℝ≥0 :=
  NNReal.mk ((4 : ℝ) ^ m / 3) (by positivity)

@[simp]
theorem coe_sourceRescaledHiddenTaylorUniformVarianceEnvelope (m : ℕ) :
    (sourceRescaledHiddenTaylorUniformVarianceEnvelope m : ℝ) = (4 : ℝ) ^ m / 3 :=
  rfl

/-- Enlarging a nonnegative sub-Gaussian variance proxy preserves its MGF
bound. -/
private theorem hasSubgaussianMGF_of_coe_variance_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {v w : ℝ≥0} (h : HasSubgaussianMGF X v μ) (hvw : (v : ℝ) ≤ w) :
    HasSubgaussianMGF X w μ := by
  refine ⟨h.integrable_exp_mul, ?_⟩
  intro u
  calc
    mgf X μ u ≤ Real.exp ((v : ℝ) * u ^ 2 / 2) := h.mgf_le u
    _ ≤ Real.exp ((w : ℝ) * u ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      gcongr

/-- At one deterministic source point, a positive-order initialized hidden
derivative is sub-Gaussian with the uniform `4^m / 3` proxy. -/
theorem initialization_sourceRescaledHiddenTaylorDerivativeAt_hasSubgaussianMGF_four_pow_div_three
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (m : ℕ) (hm : 0 < m)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hn : n ≠ 0)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
      iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) t)
      (sourceRescaledHiddenTaylorUniformVarianceEnvelope m)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  apply hasSubgaussianMGF_of_coe_variance_le
    (v := sourceRescaledHiddenTaylorAtVarianceProxy fixed m t)
  · rw [show (fun z : InitializationCoordinate n r → ℝ =>
      iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) t) =
      (fun z => ∑ j, sourceRescaledInnerTaylorLinearCoefficientAt fixed m t j *
        z (.hiddenWeight i j)) by
      funext z
      rw [iteratedDerivWithin_sourceRescaled_hiddenCoordinate_eq_linearPartAt
        fixed (decodeInitialization z).2 i m hm t ht]
      apply Finset.sum_congr rfl
      intro j _
      rw [decodeInitialization_hiddenWeight]
      ring]
    exact initialization_hiddenWeight_row_weighted_hasSubgaussianMGF n r i
      (sourceRescaledInnerTaylorLinearCoefficientAt fixed m t)
  · simpa only [coe_sourceRescaledHiddenTaylorUniformVarianceEnvelope] using
      sourceRescaledHiddenTaylorAtVarianceProxy_le_four_pow_div_three
        fixed m t hn hfrequency

/-- The actual one-row, one-positive-order Gaussian tail at a fixed source
point.  It uses no continuum supremum or outer-layer argument. -/
theorem initialization_sourceRescaledHiddenTaylorDerivativeAt_absTail_measure_le_four_pow_div_three
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (m : ℕ) (hm : 0 < m)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hn : n ≠ 0)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) t|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3))) := by
  have hmgf :=
    initialization_sourceRescaledHiddenTaylorDerivativeAt_hasSubgaussianMGF_four_pow_div_three
      fixed i m hm t ht hn hfrequency
  have hpos :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) t} ≤
        Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3))) := by
    simpa only [coe_sourceRescaledHiddenTaylorUniformVarianceEnvelope] using
      hmgf.measure_ge_le hε
  have hneg :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ -iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) t} ≤
        Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3))) := by
    simpa only [Pi.neg_apply, coe_sourceRescaledHiddenTaylorUniformVarianceEnvelope] using
      hmgf.neg.measure_ge_le hε
  have hset :
      {z : InitializationCoordinate n r → ℝ | ε ≤ |iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) t|} =
        {z | ε ≤ iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) t} ∪
          {z | ε ≤ -iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) t} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        ({z | ε ≤ iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) t} ∪
          {z | ε ≤ -iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) t}) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε ≤ iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
            (Icc 0 1) t} +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε ≤ -iteratedDerivWithin m
            (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
            (Icc 0 1) t} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3))) +
        Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3))) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ m / 3))) := by ring

end

end MMNNTrain
