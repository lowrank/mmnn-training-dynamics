import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorFixedOrderTail

/-!
The exact one-row Gaussian tail at zeroth source-rescaled Taylor order.

Unlike positive Taylor orders, this coefficient includes the initialized hidden
bias.  Keeping the fixed block deterministic, it is nevertheless a finite
linear functional of the independent bias and hidden-weight coordinates of one
row.  This file deliberately proves only that one-row statement: it makes no
all-row union, outer-composition, or unconditional fixed-block claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- The row coordinate used by the zeroth source-rescaled hidden Taylor
functional.  `none` names the hidden bias; `some j` names the `j`th hidden
weight. -/
def sourceRescaledHiddenZeroTaylorInitializationCoordinate {n r : ℕ} (i : Fin r) :
    Option (Fin n) → InitializationCoordinate n r
  | none => .hiddenBias i
  | some j => .hiddenWeight i j

/-- The deterministic coefficient of one initialized row coordinate in the
zeroth source-rescaled hidden Taylor functional. -/
def sourceRescaledHiddenZeroTaylorLinearCoefficient {n r : ℕ}
    (fixed : FixedParameters n r) : Option (Fin n) → ℝ
  | none => 1
  | some j => Real.sin
      (fixed.innerFrequency j * (2 * (0 : ℝ) - 1) + fixed.innerPhase j)

/-- The exact finite linear functional equal to one source-rescaled hidden
Taylor derivative at order zero. -/
def sourceRescaledHiddenZeroTaylorLinearFunctional {n r : ℕ}
    (fixed : FixedParameters n r) (i : Fin r)
    (z : InitializationCoordinate n r → ℝ) : ℝ :=
  ∑ q : Option (Fin n), sourceRescaledHiddenZeroTaylorLinearCoefficient fixed q *
    z (sourceRescaledHiddenZeroTaylorInitializationCoordinate i q)

/-- The exact sub-Gaussian variance proxy of the zeroth source-rescaled
hidden Taylor derivative. -/
def sourceRescaledHiddenZeroTaylorVarianceProxy {n r : ℕ}
    (fixed : FixedParameters n r) : ℝ≥0 :=
  ∑ q : Option (Fin n),
    NNReal.mk (sourceRescaledHiddenZeroTaylorLinearCoefficient fixed q ^ 2)
      (sq_nonneg _) * trainableVariance n

/-- A hidden-bias coordinate is sub-Gaussian with the initialized trainable
variance. -/
theorem initialization_hiddenBias_hasSubgaussianMGF (n r : ℕ) (i : Fin r) :
    HasSubgaussianMGF (Function.eval (.hiddenBias i : InitializationCoordinate n r))
      (trainableVariance n)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  apply (HasSubgaussianMGF.id_map_iff
    (initialization_hiddenBias_hasLaw n r i).aemeasurable).mp
  rw [(initialization_hiddenBias_hasLaw n r i).map_eq]
  exact hasSubgaussianMGF_id_centeredGaussian (trainableVariance n)

/-- The actual initialized zeroth derivative has the preceding linear
functional form. -/
theorem iteratedDerivWithin_zero_sourceTaylorRescaled_hiddenCoordinate_eq_initializationLinearFunctional
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r)
    (z : InitializationCoordinate n r → ℝ) :
    iteratedDerivWithin 0
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0 =
      sourceRescaledHiddenZeroTaylorLinearFunctional fixed i z := by
  rw [iteratedDerivWithin_zero, sourceTaylorRescaled_hiddenCoordinate]
  unfold sourceRescaledHiddenZeroTaylorLinearFunctional
    sourceRescaledHiddenZeroTaylorLinearCoefficient
    sourceRescaledHiddenZeroTaylorInitializationCoordinate
  rw [Fintype.sum_option]
  simp only [one_mul]
  rw [decodeInitialization_hiddenBias]
  unfold affineSineSum affineSine
  have hsum :
      (∑ j, (decodeInitialization z).2.hiddenWeight i j *
        Real.sin ((2 * fixed.innerFrequency j) * 0 +
          (fixed.innerPhase j - fixed.innerFrequency j))) =
      ∑ j, Real.sin
        (fixed.innerFrequency j * (2 * (0 : ℝ) - 1) + fixed.innerPhase j) *
          z (.hiddenWeight i j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [decodeInitialization_hiddenWeight]
    ring_nf
  rw [hsum]

/-- At zeroth order, one initialized hidden coordinate is sub-Gaussian with
the exact finite bias-plus-row variance proxy, while the fixed block is held
deterministic. -/
theorem initialization_sourceRescaledHiddenZeroTaylorDerivative_hasSubgaussianMGF
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) :
    HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
      iteratedDerivWithin 0
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0)
      (sourceRescaledHiddenZeroTaylorVarianceProxy fixed)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  rw [show (fun z : InitializationCoordinate n r → ℝ =>
      iteratedDerivWithin 0
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0) =
      fun z => sourceRescaledHiddenZeroTaylorLinearFunctional fixed i z by
        funext z
        exact iteratedDerivWithin_zero_sourceTaylorRescaled_hiddenCoordinate_eq_initializationLinearFunctional
          fixed i z]
  have hRaw : iIndepFun (fun q (z : InitializationCoordinate n r → ℝ) =>
      z (sourceRescaledHiddenZeroTaylorInitializationCoordinate i q))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    apply (initialization_iIndepFun n r).precomp
    intro q q' hqq'
    cases q with
    | none =>
      cases q' with
      | none => rfl
      | some j => cases hqq'
    | some j =>
      cases q' with
      | none => cases hqq'
      | some j' =>
        injection hqq' with _ h
        exact congrArg some h
  have hScaled : iIndepFun (fun q (z : InitializationCoordinate n r → ℝ) =>
      sourceRescaledHiddenZeroTaylorLinearCoefficient fixed q *
        z (sourceRescaledHiddenZeroTaylorInitializationCoordinate i q))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    change iIndepFun (fun q =>
      (fun x => sourceRescaledHiddenZeroTaylorLinearCoefficient fixed q * x) ∘
        fun z : InitializationCoordinate n r → ℝ =>
          z (sourceRescaledHiddenZeroTaylorInitializationCoordinate i q))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
    exact hRaw.comp (fun q x => sourceRescaledHiddenZeroTaylorLinearCoefficient fixed q * x)
      (fun q => measurable_const_mul _)
  change HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
      ∑ q : Option (Fin n), sourceRescaledHiddenZeroTaylorLinearCoefficient fixed q *
        z (sourceRescaledHiddenZeroTaylorInitializationCoordinate i q))
      (∑ q : Option (Fin n),
        ⟨sourceRescaledHiddenZeroTaylorLinearCoefficient fixed q ^ 2, sq_nonneg _⟩ *
          trainableVariance n)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
  refine HasSubgaussianMGF.sum_of_iIndepFun hScaled (s := Finset.univ)
    (fun q _ => by
      cases q with
      | none =>
          simpa [sourceRescaledHiddenZeroTaylorLinearCoefficient,
            sourceRescaledHiddenZeroTaylorInitializationCoordinate] using
            (initialization_hiddenBias_hasSubgaussianMGF n r i).const_mul 1
      | some j =>
          simpa [sourceRescaledHiddenZeroTaylorInitializationCoordinate] using
            (initialization_hiddenWeight_hasSubgaussianMGF n r i j).const_mul
              (sourceRescaledHiddenZeroTaylorLinearCoefficient fixed (some j)))

/-- Real-coordinate expansion of the exact zeroth-order variance proxy. -/
theorem coe_sourceRescaledHiddenZeroTaylorVarianceProxy {n r : ℕ}
    (fixed : FixedParameters n r) :
    (sourceRescaledHiddenZeroTaylorVarianceProxy fixed : ℝ) =
      (trainableVariance n : ℝ) *
        (1 + ∑ j, Real.sin
          (fixed.innerFrequency j * (2 * (0 : ℝ) - 1) + fixed.innerPhase j) ^ 2) := by
  unfold sourceRescaledHiddenZeroTaylorVarianceProxy
  have coe_mk (x : ℝ) (hx : 0 ≤ x) : ((NNReal.mk x hx : ℝ≥0) : ℝ) = x := rfl
  simp only [NNReal.coe_sum, NNReal.coe_mul]
  simp_rw [coe_mk]
  unfold sourceRescaledHiddenZeroTaylorLinearCoefficient
  rw [Fintype.sum_option]
  simp only [one_pow]
  rw [← Finset.sum_mul]
  ring

/-- The zeroth-order variance proxy costs one bias variance plus at most one
variance for every inner feature, using only `|sin| ≤ 1`. -/
theorem sourceRescaledHiddenZeroTaylorVarianceProxy_le {n r : ℕ}
    (fixed : FixedParameters n r) :
    (sourceRescaledHiddenZeroTaylorVarianceProxy fixed : ℝ) ≤
      ((n : ℝ) + 1) * (trainableVariance n : ℝ) := by
  rw [coe_sourceRescaledHiddenZeroTaylorVarianceProxy]
  have hsum : (∑ j, Real.sin
      (fixed.innerFrequency j * (2 * (0 : ℝ) - 1) + fixed.innerPhase j) ^ 2) ≤ n := by
    calc
      (∑ j, Real.sin
          (fixed.innerFrequency j * (2 * (0 : ℝ) - 1) + fixed.innerPhase j) ^ 2) ≤
          ∑ _j : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro j _
        rw [sq_le_one_iff_abs_le_one]
        exact Real.abs_sin_le_one _
      _ = n := by simp
  calc
    (trainableVariance n : ℝ) * (1 + ∑ j, Real.sin
        (fixed.innerFrequency j * (2 * (0 : ℝ) - 1) + fixed.innerPhase j) ^ 2) ≤
        (trainableVariance n : ℝ) * (1 + n) := by
      gcongr
    _ = ((n : ℝ) + 1) * (trainableVariance n : ℝ) := by ring

/-- The two-sided Gaussian tail for one actual zeroth source-rescaled hidden
Taylor derivative with the fixed block held deterministic. -/
theorem initialization_sourceRescaledHiddenZeroTaylorDerivative_absTail_measure_le
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |iteratedDerivWithin 0
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (sourceRescaledHiddenZeroTaylorVarianceProxy fixed : ℝ))) := by
  have hPos :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ iteratedDerivWithin 0
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) 0} ≤
        Real.exp (-ε ^ 2 /
          (2 * (sourceRescaledHiddenZeroTaylorVarianceProxy fixed : ℝ))) :=
    (initialization_sourceRescaledHiddenZeroTaylorDerivative_hasSubgaussianMGF fixed i).measure_ge_le hε
  have hNeg :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ -iteratedDerivWithin 0
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) 0} ≤
        Real.exp (-ε ^ 2 /
          (2 * (sourceRescaledHiddenZeroTaylorVarianceProxy fixed : ℝ))) := by
    simpa only [Pi.neg_apply] using
      (initialization_sourceRescaledHiddenZeroTaylorDerivative_hasSubgaussianMGF fixed i).neg.measure_ge_le hε
  have hset :
      {z : InitializationCoordinate n r → ℝ | ε ≤ |iteratedDerivWithin 0
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0|} =
      {z | ε ≤ iteratedDerivWithin 0
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0} ∪
      {z | ε ≤ -iteratedDerivWithin 0
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        ({z | ε ≤ iteratedDerivWithin 0
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) 0} ∪
        {z | ε ≤ -iteratedDerivWithin 0
          (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
          (Icc 0 1) 0}) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε ≤ iteratedDerivWithin 0
            (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
            (Icc 0 1) 0} +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε ≤ -iteratedDerivWithin 0
            (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
            (Icc 0 1) 0} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 /
          (2 * (sourceRescaledHiddenZeroTaylorVarianceProxy fixed : ℝ))) +
        Real.exp (-ε ^ 2 /
          (2 * (sourceRescaledHiddenZeroTaylorVarianceProxy fixed : ℝ))) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 /
          (2 * (sourceRescaledHiddenZeroTaylorVarianceProxy fixed : ℝ))) := by ring

end

end MMNNTrain
