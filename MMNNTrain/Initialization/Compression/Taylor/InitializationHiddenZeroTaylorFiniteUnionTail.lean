import MMNNTrain.Initialization.Fields.Uniform.InitializationUnconditionalHiddenZeroTaylorTail

/-!
The unconditional zeroth source-rescaled hidden Taylor tail is unioned over
the finitely many hidden rows.  This is only a finite initialization event;
it makes no positive-order, complex, or dynamics assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- The event that one hidden row has a large actual zeroth source-rescaled
Taylor derivative at the origin. -/
def initializationHiddenZeroTaylorAbsTailEvent (n r : ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ i : Fin r, {z | ε ≤ |iteratedDerivWithin 0
    (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
      (decodeInitialization z).2 i)) (Icc 0 1) 0|}

/-- A finite union bound over all actual zeroth source-rescaled hidden Taylor
derivatives, retaining the exact one-row unconditional tail on the right. -/
theorem initialization_hiddenZeroTaylorFiniteUnion_absTail_measure_le
    (n r : ℕ) (hn : n ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationHiddenZeroTaylorAbsTailEvent n r ε) ≤
      ∑ _i : Fin r,
        (2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (trainableVariance n : ℝ))) +
        2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * ((1 / 3 : ℝ≥0) : ℝ)))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationHiddenZeroTaylorAbsTailEvent n r ε) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ i : Fin r, {z | ε ≤ |iteratedDerivWithin 0
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) (Icc 0 1) 0|}) := rfl
    _ ≤ ∑ i : Fin r, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ |iteratedDerivWithin 0
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) (Icc 0 1) 0|} :=
      measureReal_iUnion_fintype_le (fun i : Fin r => {z | ε ≤ |iteratedDerivWithin 0
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) (Icc 0 1) 0|})
    _ ≤ ∑ _i : Fin r,
        (2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (trainableVariance n : ℝ))) +
        2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * ((1 / 3 : ℝ≥0) : ℝ)))) := by
      apply Finset.sum_le_sum
      intro i _
      exact initialization_zeroSourceRescaledHiddenTaylorDerivative_absTail_measure_le
        n r i hn hε

end

end MMNNTrain
