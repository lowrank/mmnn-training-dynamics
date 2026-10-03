import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPointKernelRowFactorization

/-!
Conditional transport for the complete-row point-kernel hidden-score Gram.

The factorization module identifies its exact product-row conditional law.
This file only transports a supplied fiberwise probability estimate through
that law.  In particular, it supplies no population determinant margin,
concentration estimate, or hidden-score lower-tail claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A conditional bound for an environment-dependent measurable event transports after charging
the complement of the environment event.  Unlike the fixed-event helper, the target event may
depend on the conditioning value. -/
theorem HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    {κ : Kernel 𝓧 𝓨} [IsMarkovKernel κ] (h : HasCondDistrib Y X κ P)
    {E : Set 𝓧} {S : Set (𝓧 × 𝓨)} (hE : MeasurableSet E) (hS : MeasurableSet S)
    {c : ℝ≥0∞} (hκ : ∀ x ∈ E, κ x {y | (x, y) ∈ S} ≤ c) :
    P ((fun ω ↦ (X ω, Y ω)) ⁻¹' S) ≤ P.map X Eᶜ + c := by
  convert HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
      h hE hS (Filter.Eventually.of_forall fun x hx ↦ hκ x hx) using 1 <;> rfl

/-- The literal initialized event that its point-kernel hidden-score row Gram belongs to a fixed
set of `5 × 5` matrices. -/
def initializationHiddenKickPointScoreLiteralRowGramEvent
    (n r : ℕ) (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (B : Set (Matrix (Fin 5) (Fin 5) ℝ)) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
    (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z) ∈ B}

/-- A supplied fiberwise probability estimate for any measurable event of the point-kernel row
Gram transports to initialization, including events whose definition depends on the exposed
common environment. -/
theorem measure_initializationHiddenKickPointScoreLiteralRowGram_pairEvent_le_of_fiber_on
    (n r : ℕ) (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (htarget : Measurable target)
    (E : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)) (hE : MeasurableSet E)
    (S : Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × Matrix (Fin 5) (Fin 5) ℝ))
    (hS : MeasurableSet S) {c : ℝ≥0∞}
    (hfiber : ∀ e ∈ E,
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows) {G | (e, G) ∈ S} ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (outerFeatureMatrixEnvironmentTuple n r z,
        sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
          (fun j ↦ innerKernel fixed (x j)) a
            (nonAmplitudeEnvironmentTuple n r z)) ∈ S} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r) Eᶜ + c := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := outerFeatureMatrixEnvironmentTuple n r
  let Y := fun z : InitializationCoordinate n r → ℝ ↦
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
      (fun j ↦ innerKernel fixed (x j)) a (nonAmplitudeEnvironmentTuple n r z)
  let κ := initializationOuterFeatureMatrixFiberInitialHiddenKickPointScoreRowGramConditionalKernel
    n r target fixed x a
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    let _ : ∀ k : Fin n, IsProbabilityMeasure
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
      Measure.isProbabilityMeasure_map
        ((measurable_pi_apply _).prodMk
          (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let _ : IsMarkovKernel κ := by
    dsimp only [κ,
      initializationOuterFeatureMatrixFiberInitialHiddenKickPointScoreRowGramConditionalKernel]
    exact Kernel.IsMarkovKernel.map _
      (measurable_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGramUncurry
        target fixed x a htarget)
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [μ, X, Y, κ] using
      initialization_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_hasCondDistrib
        n r target fixed x a htarget
  have hkernel : ∀ e ∈ E, κ e {G | (e, G) ∈ S} ≤ c := by
    intro e he
    change initializationOuterFeatureMatrixFiberInitialHiddenKickPointScoreRowGramConditionalKernel
      n r target fixed x a e {G | (e, G) ∈ S} ≤ c
    rw [initializationOuterFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
      n r target fixed x a htarget e]
    exact hfiber e he
  convert HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on
      hcond hE hS hkernel using 1 <;> rfl

/-- The fixed-event specialization of the pair-event transport.  It is useful for a determinant
threshold or entrywise neighborhood of a deterministic reference matrix. -/
theorem measure_initializationHiddenKickPointScoreLiteralRowGramEvent_le_of_fiber_on
    (n r : ℕ) (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (htarget : Measurable target)
    (E : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)) (hE : MeasurableSet E)
    (B : Set (Matrix (Fin 5) (Fin 5) ℝ)) (hB : MeasurableSet B) {c : ℝ≥0∞}
    (hfiber : ∀ e ∈ E,
      (outerFeatureMatrixFiberRowMeasure n r).map
        (fun rows ↦ outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
          e target fixed x a rows) B ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationHiddenKickPointScoreLiteralRowGramEvent n r target fixed x a B) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r) Eᶜ + c := by
  simpa only [initializationHiddenKickPointScoreLiteralRowGramEvent, Set.mem_prod,
    Set.mem_univ, true_and] using
    measure_initializationHiddenKickPointScoreLiteralRowGram_pairEvent_le_of_fiber_on
      n r target fixed x a htarget E hE (Set.univ ×ˢ B)
      (MeasurableSet.univ.prod hB) (fun e he ↦ by simpa using hfiber e he)

end

end MMNNTrain
