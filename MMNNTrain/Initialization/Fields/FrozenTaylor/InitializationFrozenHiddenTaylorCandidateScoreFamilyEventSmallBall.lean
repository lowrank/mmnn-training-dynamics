import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyFactorCertificate
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricScoreFamilySmallBall

/-!
Five-score small-ball integration for the frozen candidate on a selected
environment event.  The complement of that event remains an explicit charge.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The exposed environment used by the conditional frozen-candidate score law. -/
def initializationFrozenHiddenTaylorCandidateScoreFamilyConditioningEnvironment (n r M : ℕ) :
    (InitializationCoordinate n r → ℝ) →
      OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := fun z ↦
  (outerWeightMatrixEnvironmentTuple n r z,
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst)

/-- Frozen covariance-factor data valid on a measurable environment event give a five-score
candidate small-ball estimate after charging the complement of that event. -/
theorem initializationFrozenHiddenTaylorCandidateScoreFamily_finFive_abs_le_of_explicit_factors_on
    (n r M : ℕ) {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hE : MeasurableSet E) {s t : ℝ} (hs : 0 < s)
    (hfactor : HasFrozenCandidateFiveFactorCertificateOn n r M target v u s E) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v u z i| ≤ t} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationFrozenHiddenTaylorCandidateScoreFamilyConditioningEnvironment n r M)
        Eᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z ↦
    (outerWeightMatrixEnvironmentTuple n r z,
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional n r M z).fst)
  let Y := initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v u
  let κ :=
    ((((initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricNormalFamily
          n r M 5 htarget hv u)).snd) ⊗ₖ
      Kernel.deterministic
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily n r M 5 target v u)
        (measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorParametricScoreFamily
          n r M 5 htarget hv u)).snd
  let B : Set (Fin 5 → ℝ) := {x | ∀ i, |x i| ≤ t}
  let c : ℝ≥0∞ := (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal (2 * t)) ^ 5
  let _ : IsMarkovKernel
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M) :=
    initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel_isMarkovKernel
      n r M
  let _ : IsMarkovKernel κ := by
    dsimp [κ]
    infer_instance
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [Y, X, κ, μ] using
      (initializationFrozenHiddenTaylorCandidateScoreFamily_hasCondDistrib n r M 5 htarget hv u)
  have hbox : MeasurableSet B := by
    rw [show B = ⋂ i, {x : Fin 5 → ℝ | |x i| ≤ t} by
      ext x
      simp only [B, mem_iInter, Set.mem_ofPred_eq]]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  have hkernel : ∀ e ∈ E, κ e B ≤ c := by
    intro e he
    simpa only [κ, B, c] using
      (initializationFrozenHiddenTaylorParametricScoreFamily_finFive_abs_le_of_explicit_factors
        n r M htarget hv u e hs (hfactor e he).1 (hfactor e he).2)
  have hmeasure :=
    HasCondDistrib.measure_preimage_le_measure_map_compl_add_of_forall_on hcond hE hbox hkernel
  change μ (Y ⁻¹' B) ≤ μ.map X Eᶜ + c
  exact hmeasure

end

end MMNNTrain
