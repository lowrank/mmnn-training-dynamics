import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegration
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorParametricScoreFamilySmallBall

/-!
Integration of the fiberwise five-coordinate small-ball estimate for the full
frozen hidden-Taylor candidate. The covariance-factor hypotheses remain
uniform inputs; this file does not construct a fifth-minor certificate or
compare the frozen candidate with the exact nonlinear score.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- Uniform frozen covariance-factor certificates give the corresponding
unconditional five-coordinate small-ball bound for the literal initialized
frozen candidate family. -/
theorem initializationFrozenHiddenTaylorCandidateScoreFamily_finFive_abs_le_of_explicit_factors
    (n r M : ℕ) {target : ℝ → ℝ} {v : Fin 5 → ℝ → ℝ}
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (u : Fin 5 → Fin r → ℝ) {s t : ℝ} (hs : 0 < s)
    (hoffDiagonal : ∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
      ∀ i j : Fin 5, i ≠ j →
        (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
          target (v i) k *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
            target (v j) k) = 0 ∨
        inner ℝ
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i)))
          (outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u j))) = 0)
    (hdiagonal : ∀ ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ),
      ∀ i : Fin 5,
        s ^ 2 ≤ (outerWeightVariance r : ℝ) *
          (∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ep.1 ep.2
            target (v i) k ^ 2) *
          ‖outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
            ((EuclideanSpace.equiv (Fin r) ℝ).symm (u i))‖ ^ 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∀ i, |initializationFrozenHiddenTaylorCandidateScoreFamily n r M 5 target v u z i| ≤ t} ≤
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
  let _ : IsProbabilityMeasure (μ.map X) :=
    Measure.isProbabilityMeasure_map hcond.aemeasurable_fst
  have hbox : MeasurableSet B := by
    rw [show B = ⋂ i, {x : Fin 5 → ℝ | |x i| ≤ t} by
      ext x
      simp only [B, mem_iInter, Set.mem_ofPred_eq]]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  have hkernel : ∀ e, κ e B ≤ c := by
    intro e
    simpa only [κ, B, c] using
      (initializationFrozenHiddenTaylorParametricScoreFamily_finFive_abs_le_of_explicit_factors
        n r M htarget hv u e hs (hoffDiagonal e) (hdiagonal e))
  have hintegrated := HasCondDistrib.measure_inter_preimage_le_mul_of_forall
    hcond (A := Set.univ) (B := B) MeasurableSet.univ hbox hkernel
  have hmeasure : μ {z | ∀ i, |Y z i| ≤ t} ≤ c := by
    calc
      μ {z | ∀ i, |Y z i| ≤ t} = μ {z | X z ∈ (Set.univ : Set _) ∧ Y z ∈ B} := by
        congr with z
        simp only [B, Set.mem_ofPred_eq, mem_univ, true_and]
      _ ≤ c * μ.map X Set.univ := hintegrated
      _ ≤ c * 1 := by
        gcongr
        exact prob_le_one
      _ = c := by simp
  simpa only [μ, Y, c] using hmeasure

end

end MMNNTrain
