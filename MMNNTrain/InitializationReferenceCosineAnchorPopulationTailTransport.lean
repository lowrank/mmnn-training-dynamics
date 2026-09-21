import MMNNTrain.InitializationAnchorConditionalKernelTailTransport
import MMNNTrain.InitializationReferenceCosineAnchorPopulationMeasurability
import MMNNTrain.InitializationReferenceCosineAnchorPopulationTail

/-! Transport of the anchored conditional determinant tail to initialization. -/
namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

/-- The product-fibre determinant tail transports through the exact conditional
law after charging the complement of any measurable population-margin event. -/
theorem
    measure_initialization_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_det_lt_le
    {n r M : ℕ} (hn : n ≠ 0) (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S) {epsilon d : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (E : Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ))))
    (hE : MeasurableSet E) (rho :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ)) →
        Matrix (Fin 5) (Fin 5) ℝ)
    (hsupport : ∀ p ∈ E, p.1 ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (hbudget : ∀ p ∈ E, ∀ i j, epsilon < rho p i j)
    (hstable : ∀ p ∈ E, ∀ B : Matrix (Fin 5) (Fin 5) ℝ,
      finiteFiveMatrixEntrywiseClose
        (frozenHiddenTaylorConditionalReferenceCosineAnchorPopulationMatrix
          (M := M) p.1 S p.2 x y s) B (rho p) → d ≤ B.det) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) (outerFeatureMatrixEnvironmentTuple n r z) S
        (initializationOuterFeatureAnchorRows n r S z)
        (initializationOuterFeatureRemainderRows n r S z) x y s).det < d} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦ (outerFeatureMatrixEnvironmentTuple n r z,
          initializationOuterFeatureAnchorRows n r S z)) Eᶜ +
        ENNReal.ofReal (50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : (Finset.univ \ S : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-((n : ℝ)⁻¹) ^ 2) (((n : ℝ)⁻¹) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := fun z : InitializationCoordinate n r → ℝ ↦
    (outerFeatureMatrixEnvironmentTuple n r z, initializationOuterFeatureAnchorRows n r S z)
  let Y := initializationOuterFeatureRemainderRows n r S
  let κ := initializationOuterFeatureRemainderGivenAnchorEnvironmentKernel n r S
  let q := 50 * Real.exp (-epsilon ^ 2 /
    (2 * ∑ _k : (Finset.univ \ S : Finset (Fin n)),
      boundedIntervalSubgaussianVariance (-((n : ℝ)⁻¹) ^ 2) (((n : ℝ)⁻¹) ^ 2)))
  let T := frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGramDetBadEvent
    (n := n) (r := r) (M := M) S x y d s
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (fun z ↦ (initializationOuterFeatureAnchorRows n r S z,
          initializationOuterFeatureRemainderRows n r S z))) :=
    Measure.isProbabilityMeasure_map
      ((measurable_initializationOuterFeatureAnchorRows n r S).prodMk
        (measurable_initializationOuterFeatureRemainderRows n r S)).aemeasurable
  let _ : IsMarkovKernel (initializationOuterFeatureAnchorRemainderConditionalKernel n r S) := by
    unfold initializationOuterFeatureAnchorRemainderConditionalKernel
    infer_instance
  let _ : IsMarkovKernel κ := by
    dsimp only [κ, initializationOuterFeatureRemainderGivenAnchorEnvironmentKernel]
    infer_instance
  let _ : ∀ k : (Finset.univ \ S : Finset (Fin n)), IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure
      (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S) := by
    unfold frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure
    infer_instance
  have hcond : HasCondDistrib Y X κ μ := by
    simpa only [μ, X, Y, κ] using
      initialization_outerFeatureRemainderRows_hasCondDistrib_anchorEnvironment n r S
  have hkernel : ∀ p ∈ E, κ p {remainder | (p, remainder) ∈ T} ≤ ENNReal.ofReal q := by
    intro p hp
    rw [initializationOuterFeatureRemainderGivenAnchorEnvironmentKernel_apply]
    change (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderMeasure n r S)
      {remainder | (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram
        (M := M) p.1 S p.2 remainder x y s).det < d} ≤ ENNReal.ofReal q
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_det_lt_le
        hn p.1 (hsupport p hp) S p.2 x y s hanchor hepsilon (rho p)
        (hbudget p hp) (hstable p hp))
  change μ ((fun z ↦ (X z, Y z)) ⁻¹' T) ≤ μ.map X Eᶜ + ENNReal.ofReal q
  exact HasCondDistrib.measure_pair_preimage_le_measure_map_compl_add_of_forall_on_anchor
    hcond hE
    (measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGramDetBadEvent
      (M := M) S x y d s) hkernel

end

end MMNNTrain
