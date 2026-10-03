import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorCoefficientLaw
import MMNNTrain.Initialization.ProbabilityBounds.InitializationTails

/-!
One fixed positive-order Gaussian tail for the source-rescaled hidden Taylor
jet.  The coefficient vector is deterministic once the fixed block is held
fixed.  This is deliberately a single-order statement: it does not supply an
all-orders analytic event or an outer-composition estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- The exact sub-Gaussian variance proxy of a deterministic linear
functional of one initialized hidden-weight row. -/
def hiddenWeightRowLinearVarianceProxy (n : ℕ) (a : Fin n → ℝ) : ℝ≥0 :=
  ∑ j, NNReal.mk (a j ^ 2) (sq_nonneg (a j)) * trainableVariance n

/-- A hidden-weight coordinate is sub-Gaussian with the trainable source
variance. -/
theorem initialization_hiddenWeight_hasSubgaussianMGF (n r : ℕ)
    (i : Fin r) (j : Fin n) :
    HasSubgaussianMGF (Function.eval (.hiddenWeight i j : InitializationCoordinate n r))
      (trainableVariance n)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  apply (HasSubgaussianMGF.id_map_iff
    (initialization_hiddenWeight_hasLaw n r i j).aemeasurable).mp
  rw [(initialization_hiddenWeight_hasLaw n r i j).map_eq]
  exact hasSubgaussianMGF_id_centeredGaussian (trainableVariance n)

/-- A deterministic linear combination of the independent Gaussian entries
of one initialized hidden-weight row is sub-Gaussian with its exact summed
variance proxy. -/
theorem initialization_hiddenWeight_row_weighted_hasSubgaussianMGF
    (n r : ℕ) (i : Fin r) (a : Fin n → ℝ) :
    HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
      ∑ j, a j * z (.hiddenWeight i j))
      (hiddenWeightRowLinearVarianceProxy n a)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hRaw : iIndepFun (fun j (z : InitializationCoordinate n r → ℝ) =>
      z (.hiddenWeight i j))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    apply (initialization_iIndepFun n r).precomp
    intro j k hjk
    injection hjk
  have hScaled : iIndepFun (fun j (z : InitializationCoordinate n r → ℝ) =>
      a j * z (.hiddenWeight i j))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    change iIndepFun (fun j => (fun x => a j * x) ∘
      fun z : InitializationCoordinate n r → ℝ => z (.hiddenWeight i j))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
    exact hRaw.comp (fun j x => a j * x) (fun j => measurable_const_mul (a j))
  change HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
      ∑ j, a j * z (.hiddenWeight i j))
      (∑ j, ⟨a j ^ 2, sq_nonneg (a j)⟩ * trainableVariance n)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
  simpa using
    HasSubgaussianMGF.sum_of_iIndepFun hScaled (s := Finset.univ) (fun j _ =>
      (initialization_hiddenWeight_hasSubgaussianMGF n r i j).const_mul (a j))

/-- The two-sided finite Gaussian tail for a deterministic linear functional
of one initialized hidden-weight row. -/
theorem initialization_hiddenWeight_row_weighted_absTail_measure_le
    (n r : ℕ) (i : Fin r) (a : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |∑ j, a j * z (.hiddenWeight i j)|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (hiddenWeightRowLinearVarianceProxy n a : ℝ))) := by
  have hPos :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ ∑ j, a j * z (.hiddenWeight i j)} ≤
        Real.exp (-ε ^ 2 /
          (2 * (hiddenWeightRowLinearVarianceProxy n a : ℝ))) :=
    (initialization_hiddenWeight_row_weighted_hasSubgaussianMGF n r i a).measure_ge_le hε
  have hNeg :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ -(∑ j, a j * z (.hiddenWeight i j))} ≤
        Real.exp (-ε ^ 2 /
          (2 * (hiddenWeightRowLinearVarianceProxy n a : ℝ))) := by
    simpa only [Pi.neg_apply] using
      (initialization_hiddenWeight_row_weighted_hasSubgaussianMGF n r i a).neg.measure_ge_le hε
  have hset :
      {z : InitializationCoordinate n r → ℝ | ε ≤ |∑ j, a j * z (.hiddenWeight i j)|} =
        {z | ε ≤ ∑ j, a j * z (.hiddenWeight i j)} ∪
          {z | ε ≤ -(∑ j, a j * z (.hiddenWeight i j))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        ({z | ε ≤ ∑ j, a j * z (.hiddenWeight i j)} ∪
          {z | ε ≤ -(∑ j, a j * z (.hiddenWeight i j))}) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε ≤ ∑ j, a j * z (.hiddenWeight i j)} +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε ≤ -(∑ j, a j * z (.hiddenWeight i j))} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 /
          (2 * (hiddenWeightRowLinearVarianceProxy n a : ℝ))) +
        Real.exp (-ε ^ 2 /
          (2 * (hiddenWeightRowLinearVarianceProxy n a : ℝ))) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 /
          (2 * (hiddenWeightRowLinearVarianceProxy n a : ℝ))) := by ring

/-- The exact variance proxy for the `m`th positive-order source-rescaled
hidden Taylor derivative, with the fixed block held deterministic. -/
def sourceRescaledHiddenTaylorVarianceProxy {n r : ℕ}
    (fixed : FixedParameters n r) (m : ℕ) : ℝ≥0 :=
  hiddenWeightRowLinearVarianceProxy n
    (sourceRescaledInnerTaylorLinearCoefficient fixed m)

/-- Explicit real-coordinate form of the fixed-order derivative's variance
proxy. -/
theorem coe_sourceRescaledHiddenTaylorVarianceProxy {n r : ℕ}
    (fixed : FixedParameters n r) (m : ℕ) :
    (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ) =
      (trainableVariance n : ℝ) * ∑ j,
        sourceRescaledInnerTaylorLinearCoefficient fixed m j ^ 2 := by
  unfold sourceRescaledHiddenTaylorVarianceProxy hiddenWeightRowLinearVarianceProxy
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- At any fixed positive order, the random source-rescaled hidden Taylor
derivative is sub-Gaussian conditional on a deterministic fixed block. -/
theorem initialization_sourceRescaledHiddenTaylorDerivative_hasSubgaussianMGF
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (m : ℕ) (hm : 0 < m) :
    HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
      iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0)
      (sourceRescaledHiddenTaylorVarianceProxy fixed m)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  rw [show (fun z : InitializationCoordinate n r → ℝ =>
      iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0) =
      (fun z => ∑ j, sourceRescaledInnerTaylorLinearCoefficient fixed m j *
        z (.hiddenWeight i j)) by
      funext z
      rw [iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_linearPart
        fixed (decodeInitialization z).2 i m hm]
      unfold sourceRescaledHiddenTaylorLinearPart
      apply Finset.sum_congr rfl
      intro j _
      rw [decodeInitialization_hiddenWeight]
      ring]
  exact initialization_hiddenWeight_row_weighted_hasSubgaussianMGF n r i
    (sourceRescaledInnerTaylorLinearCoefficient fixed m)

/-- The actual two-sided finite-probability tail for one fixed positive-order
source-rescaled hidden Taylor derivative. -/
theorem initialization_sourceRescaledHiddenTaylorDerivative_absTail_measure_le
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (m : ℕ) (hm : 0 < m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) 0|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (sourceRescaledHiddenTaylorVarianceProxy fixed m : ℝ))) := by
  rw [show {z | ε ≤ |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
      (Icc 0 1) 0|} =
      {z | ε ≤ |∑ j, sourceRescaledInnerTaylorLinearCoefficient fixed m j *
        z (.hiddenWeight i j)|} by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_linearPart
        fixed (decodeInitialization z).2 i m hm]
      unfold sourceRescaledHiddenTaylorLinearPart
      have hsum :
          (∑ j, (decodeInitialization z).2.hiddenWeight i j *
            sourceRescaledInnerTaylorLinearCoefficient fixed m j) =
          ∑ j, sourceRescaledInnerTaylorLinearCoefficient fixed m j *
            z (.hiddenWeight i j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [decodeInitialization_hiddenWeight]
        ring
      rw [hsum]]
  exact initialization_hiddenWeight_row_weighted_absTail_measure_le n r i
    (sourceRescaledInnerTaylorLinearCoefficient fixed m) hε

end

end MMNNTrain
