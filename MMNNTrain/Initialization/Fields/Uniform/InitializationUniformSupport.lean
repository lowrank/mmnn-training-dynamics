import MMNNTrain.Model.Initialization.InitializationMarginals

/-!
Almost-sure interval support of the compactly distributed initialization
coordinates.  The facts are transferred from the actual product-coordinate
laws and their restricted-Lebesgue definitions.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- An inner phase coordinate has the same continuous uniform law on
`[-1,1]` as an inner frequency coordinate. -/
theorem initialization_innerPhase_map_eq (n r : ℕ) (j : Fin n) :
    Measure.map (Function.eval (.innerPhase j : InitializationCoordinate n r))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      normalizedIntervalMeasure := by
  change Measure.map (Function.eval (.innerPhase j : InitializationCoordinate n r))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (unitIntervalUniform : Measure ℝ)
  exact initializationCoordinate_map_eq n r (.innerPhase j)

/-- The inner phase coordinate law in `HasLaw` form. -/
theorem initialization_innerPhase_hasLaw (n r : ℕ) (j : Fin n) :
    HasLaw (Function.eval (.innerPhase j : InitializationCoordinate n r))
      normalizedIntervalMeasure
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  refine ⟨(measurable_pi_apply _).aemeasurable,
    initialization_innerPhase_map_eq n r j⟩

/-- A continuous-uniform draw on `[-1,1]` lies in that closed interval almost
everywhere. -/
private theorem ae_mem_unitInterval_normalizedIntervalMeasure :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
    (1 / 2 : ENNReal)

/-- A continuous-uniform draw on the full period lies in `[-π,π]` almost
everywhere. -/
private theorem ae_mem_fullPeriod_fullPeriodUniformMeasure :
    ∀ᵐ φ ∂fullPeriodUniformMeasure,
      φ ∈ Set.Icc (-Real.pi) Real.pi := by
  rw [fullPeriodUniformMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
    (ENNReal.ofReal (2 * Real.pi))⁻¹

/-- Every sampled inner-frequency coordinate lies in the source interval
almost surely under the actual initialization product law. -/
theorem ae_mem_unitInterval_initialization_innerFrequency (n r : ℕ) (j : Fin n) :
    ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      z (.innerFrequency j) ∈ Set.Icc (-1 : ℝ) 1 := by
  exact (initialization_innerFrequency_hasLaw n r j).ae_iff
    (measurableSet_setOfPred.mp measurableSet_Icc) |>.mpr
    ae_mem_unitInterval_normalizedIntervalMeasure

/-- Every sampled inner-phase coordinate lies in the source interval almost
surely under the actual initialization product law. -/
theorem ae_mem_unitInterval_initialization_innerPhase (n r : ℕ) (j : Fin n) :
    ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      z (.innerPhase j) ∈ Set.Icc (-1 : ℝ) 1 := by
  exact (initialization_innerPhase_hasLaw n r j).ae_iff
    (measurableSet_setOfPred.mp measurableSet_Icc) |>.mpr
    ae_mem_unitInterval_normalizedIntervalMeasure

/-- Every sampled outer-bias coordinate lies in its exact full phase period
almost surely under the actual initialization product law. -/
theorem ae_mem_fullPeriod_initialization_outerBias (n r : ℕ) (k : Fin n) :
    ∀ᵐ z ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)),
      z (.outerBias k) ∈ Set.Icc (-Real.pi) Real.pi := by
  exact (initialization_outerBias_hasLaw n r k).ae_iff
    (measurableSet_setOfPred.mp measurableSet_Icc) |>.mpr
    ae_mem_fullPeriod_fullPeriodUniformMeasure

end

end MMNNTrain
