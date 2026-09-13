import MMNNTrain.InitializationComplexOuterWeightRowLinearTail

/-!
Finite simultaneous control of deterministic complex linear functionals of
initialized outer-weight rows.  The coefficient family is fixed in advance;
there is no adaptive coefficient, outer field, or network assertion here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The event that one output row has a large deterministic complex linear
functional of its initialized outer weights. -/
def initializationComplexOuterWeightRowFiniteUnionTailEvent
    (n r : ℕ) (a : Fin n → Fin r → ℂ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ k, {z | ε ≤ ‖complexOuterWeightRowLinearFunctional r (a k)
    (initializationOuterWeightRowVector n r k z)‖}

/-- Membership in the finite outer-row event has one explicit output-row
witness. -/
theorem mem_initializationComplexOuterWeightRowFiniteUnionTailEvent_iff
    (n r : ℕ) (a : Fin n → Fin r → ℂ) (ε : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ initializationComplexOuterWeightRowFiniteUnionTailEvent n r a ε ↔
      ∃ k : Fin n, ε ≤ ‖complexOuterWeightRowLinearFunctional r (a k)
        (initializationOuterWeightRowVector n r k z)‖ := by
  simp only [initializationComplexOuterWeightRowFiniteUnionTailEvent,
    Set.mem_iUnion, Set.mem_ofPred_eq]

/-- The finite complex outer-row union has the literal sum of the separate
real- and imaginary-proxy Gaussian tails for every output row. -/
theorem initialization_complexOuterWeightRowFiniteUnion_norm_tail_measureReal_le
    (n r : ℕ) (a : Fin n → Fin r → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationComplexOuterWeightRowFiniteUnionTailEvent n r a ε) ≤
      ∑ k : Fin n,
        (2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexOuterWeightRowRealVarianceProxy r (a k) : ℝ))) +
        2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexOuterWeightRowImagVarianceProxy r (a k) : ℝ)))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexOuterWeightRowFiniteUnionTailEvent n r a ε) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ k, {z | ε ≤ ‖complexOuterWeightRowLinearFunctional r (a k)
          (initializationOuterWeightRowVector n r k z)‖}) := rfl
    _ ≤ ∑ k, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ ‖complexOuterWeightRowLinearFunctional r (a k)
          (initializationOuterWeightRowVector n r k z)‖} :=
      measureReal_iUnion_fintype_le (fun k : Fin n =>
        {z | ε ≤ ‖complexOuterWeightRowLinearFunctional r (a k)
          (initializationOuterWeightRowVector n r k z)‖})
    _ ≤ ∑ k : Fin n,
        (2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexOuterWeightRowRealVarianceProxy r (a k) : ℝ))) +
        2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexOuterWeightRowImagVarianceProxy r (a k) : ℝ)))) := by
      apply Finset.sum_le_sum
      intro k _
      exact initialization_complexOuterWeightRowLinearFunctional_norm_tail_measure_le
        n r k (a k) hε

end

end MMNNTrain
