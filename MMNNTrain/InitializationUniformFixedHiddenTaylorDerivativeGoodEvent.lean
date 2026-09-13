import MMNNTrain.InitializationUniformFixedHiddenTaylorDerivativeFiniteUnionTail

/-!
The complement of the actual finite selected-order hidden-derivative tail
event is a simultaneous good event.  Its probability bound is obtained solely
by complementing the already proved finite union bound.

This is still finite in both rows and derivative orders.  In particular, it
does not control an order family, a complex circle, or the outer layer.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Every selected positive-order decoded hidden derivative lies strictly
below `ε`. -/
def initializationUniformFixedBlockHiddenTaylorDerivativeGoodEvent
    (n r : ℕ) (orders : Finset ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
    n r orders ε)ᶜ

/-- Membership in the finite simultaneous good event is exactly the strict
bound for each selected positive derivative and each hidden row. -/
theorem mem_initializationUniformFixedBlockHiddenTaylorDerivativeGoodEvent_iff
    (n r : ℕ) (orders : Finset ℕ) (ε : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ initializationUniformFixedBlockHiddenTaylorDerivativeGoodEvent
      n r orders ε ↔
      ∀ i : Fin r, ∀ m ∈ orders,
        |iteratedDerivWithin m
          (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i)) (Icc 0 1) 0| < ε := by
  simp only [initializationUniformFixedBlockHiddenTaylorDerivativeGoodEvent,
    initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent,
    mem_compl_iff, mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le]
  constructor
  · intro h i m hm
    exact h i ⟨m, hm⟩
  · intro h i m
    exact h i m m.2

/-- The actual finite selected-order hidden-derivative tail event is
measurable.  Positive orders let us transfer to the explicitly measurable
uniform-fixed-block row-linear event. -/
theorem measurableSet_initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
    (n r : ℕ) (orders : Finset ℕ) (ε : ℝ)
    (horders : ∀ m ∈ orders, 0 < m) :
    MeasurableSet
      (initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
        n r orders ε) := by
  rw [initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent_eq
    n r orders ε horders]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro m
  apply measurableSet_le measurable_const
  have hrow : Measurable (initializationHiddenWeightRowVector n r i) := by
    unfold initializationHiddenWeightRowVector
    exact measurable_pi_lambda _ fun j => measurable_pi_apply _
  exact continuous_abs.measurable.comp
    ((measurable_uniformFixedBlockHiddenTaylorLinearFunctional n r m).comp
      ((measurable_initializationUniformFixedBlock n r).prodMk hrow))

/-- The finite simultaneous hidden-derivative good event has probability at
least one minus the proved row/order Gaussian union bound. -/
theorem initialization_uniformFixedBlockHiddenTaylorDerivativeGoodEvent_measure_lower_bound
    (n r : ℕ) (orders : Finset ℕ) (hn : n ≠ 0)
    (horders : ∀ m ∈ orders, 0 < m) {ε : ℝ} (hε : 0 < ε) :
    1 -
      ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
        2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationUniformFixedBlockHiddenTaylorDerivativeGoodEvent
          n r orders ε) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  letI : IsProbabilityMeasure μ := hμprob
  have htail :=
    initialization_uniformFixedBlockHiddenTaylorDerivativeFiniteOrder_absTail_measure_le_four_pow_div_three
      n r orders hn horders hε
  have htailReal :
      μ.real
        (initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
          n r orders ε) ≤
        ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
          2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))) := by
    rw [Measure.real]
    have hleft : μ
        (initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
          n r orders ε) ≠ ∞ :=
      MeasureTheory.measure_ne_top _ _
    have hright :
        ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
          ENNReal.ofReal
            (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)))) ≠ ∞ := by
      apply ENNReal.sum_ne_top.mpr
      intro i _
      apply ENNReal.sum_ne_top.mpr
      intro m _
      exact ENNReal.ofReal_ne_top
    have hinner : ∀ i : Fin r,
        (∑ m : {m // m ∈ orders},
          ENNReal.ofReal
            (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))) ≠ ∞ := by
      intro i
      apply ENNReal.sum_ne_top.mpr
      intro m _
      exact ENNReal.ofReal_ne_top
    calc
      (μ (initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
        n r orders ε)).toReal ≤
          (∑ _ : Fin r, ∑ m : {m // m ∈ orders},
            ENNReal.ofReal
              (2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))))).toReal :=
        (ENNReal.toReal_le_toReal hleft hright).2 htail
      _ = ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
          2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3))) := by
        rw [ENNReal.toReal_sum (fun i _ => hinner i)]
        apply Finset.sum_congr rfl
        intro i _
        rw [ENNReal.toReal_sum (fun m _ => ENNReal.ofReal_ne_top)]
        apply Finset.sum_congr rfl
        intro m _
        rw [ENNReal.toReal_ofReal]
        positivity
  have hcomplement :
      μ.real
        (initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
          n r orders ε) +
      μ.real
        (initializationUniformFixedBlockHiddenTaylorDerivativeGoodEvent
          n r orders ε) = 1 := by
    simpa only [μ, initializationUniformFixedBlockHiddenTaylorDerivativeGoodEvent] using
      probReal_add_probReal_compl
        (measurableSet_initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
          n r orders ε horders)
  change 1 - _ ≤ μ.real
    (initializationUniformFixedBlockHiddenTaylorDerivativeGoodEvent n r orders ε)
  calc
    1 - ∑ _ : Fin r, ∑ m : {m // m ∈ orders},
        2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (m : ℕ) / 3)) ) ≤
        1 - μ.real
          (initializationUniformFixedBlockHiddenTaylorDerivativeFiniteOrderAbsTailEvent
            n r orders ε) := by
      exact sub_le_sub_left htailReal 1
    _ = μ.real
        (initializationUniformFixedBlockHiddenTaylorDerivativeGoodEvent
          n r orders ε) := by
      linarith

end

end MMNNTrain
