import MMNNTrain.FiniteIndependentPairEventAmplification
import MMNNTrain.InitializationOuterFeatureAnchorBlockFamilyIndependence
import MMNNTrain.InitializationReferenceCosineAnchorTwoBlockAdaptiveTail

/-!
Finite disjoint-anchor amplification for the literal adaptive reference-cosine
minor event.

Every block may use a different selected five-row witness.  If all of their
environment-dependent margin failures have conditional charge at most `q` on
one common environment event, failure of the adaptive minor event forces all
block failures and consequently costs `q ^ m`.

The theorem is deliberately conditional on the one-block charges.  It is the
exact finite-family endpoint for the remaining analytic determinant-tail
argument, not a claim that those charges are width-uniform or small.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A finite pairwise-disjoint family of literal anchor-margin events gives an
adaptive five-row-minor determinant tail with the exact product amplification.
The selected rows, determinant floors, and failure charges may vary from
block to block, while the common environment event is charged only once. -/
theorem measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_anchorBlockFamily
    {n r M m : ℕ} (hn : n ≠ 0) (blocks : Fin m → Finset (Fin n))
    (hdisjoint : ∀ ⦃i j : Fin m⦄, i ≠ j → Disjoint (blocks i) (blocks j))
    (x y : ℝ) (s : ∀ i : Fin m, Fin 5 → Fin n)
    (hs : ∀ i, Function.Injective (s i))
    (hanchor : ∀ i j, s i j ∈ blocks i)
    {a : Fin m → ℝ} {d : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hfloor : ∀ i, d ≤ (a i / (5 * ((blocks i).card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5)
    {A : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)} (hA : MeasurableSet A)
    {q : Fin m → ℝ≥0∞}
    (hsmall : ∀ i, ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A → initializationOuterFeatureMatrixConditionalKernel n r e
        ((fun rows ↦
          initializationOuterFeatureAnchorBlockFamilyProjection (r := r) blocks rows i) ⁻¹'
          (Prod.mk e ⁻¹'
            (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) (blocks i) x y (a i) (s i))ᶜ)) ≤ q i) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)
      (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y d)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Aᶜ + ∏ i, q i := by
  let C : ∀ i : Fin m,
      Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (blocks i → ℝ × (Fin r → ℝ))) := fun i ↦
    (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
      (n := n) (r := r) (M := M) (blocks i) x y (a i) (s i))ᶜ
  have hC : ∀ i, MeasurableSet (C i) := by
    intro i
    exact (measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
      (blocks i) x y (a i) (s i)).compl
  have hF : ∀ i, Measurable (fun rows ↦
      initializationOuterFeatureAnchorBlockFamilyProjection (r := r) blocks rows i) := by
    intro i
    unfold initializationOuterFeatureAnchorBlockFamilyProjection
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply (k : Fin n)
  have hfactor : ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A → initializationOuterFeatureMatrixConditionalKernel n r e
        (⋂ i, (fun rows ↦
          initializationOuterFeatureAnchorBlockFamilyProjection (r := r) blocks rows i) ⁻¹'
          (Prod.mk e ⁻¹' C i)) =
        ∏ i, initializationOuterFeatureMatrixConditionalKernel n r e
          ((fun rows ↦
            initializationOuterFeatureAnchorBlockFamilyProjection (r := r) blocks rows i) ⁻¹'
            (Prod.mk e ⁻¹' C i)) := by
    refine Filter.Eventually.of_forall ?_
    intro e he
    exact initializationOuterFeatureMatrixConditionalKernel_iInter_anchorBlockFamily_eq_prod
      blocks hdisjoint e (fun i ↦ Prod.mk e ⁻¹' C i)
      (fun i ↦ (hC i).preimage (measurable_const.prodMk measurable_id))
  have hsmall' : ∀ i, ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A → initializationOuterFeatureMatrixConditionalKernel n r e
        ((fun rows ↦
          initializationOuterFeatureAnchorBlockFamilyProjection (r := r) blocks rows i) ⁻¹'
          (Prod.mk e ⁻¹' C i)) ≤ q i := by
    simpa only [C] using hsmall
  let _ : IsSFiniteKernel (initializationOuterFeatureMatrixConditionalKernel n r) := by
    unfold initializationOuterFeatureMatrixConditionalKernel
    infer_instance
  have htail :=
    HasCondDistrib.measure_iInter_preimage_pair_le_measure_map_compl_add_prod_of_ae_factor
    (initialization_outerFeatureMatrix_hasCondDistrib_namedKernel n r)
    hF hA C hC hfactor hsmall'
  have hnonamplitude : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hadaptive : MeasurableSet
      (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y d) :=
    measurableSet_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent x y d
  rw [Measure.map_apply hnonamplitude hadaptive.compl]
  refine (measure_mono ?_).trans htail
  intro z hz
  intro i
  simp only [C, Set.mem_compl_iff]
  intro hgood
  apply hz
  refine ⟨s i, hs i, ?_⟩
  have hmargin :
      (outerFeatureMatrixEnvironmentTuple n r z,
        initializationOuterFeatureAnchorRows n r (blocks i) z) ∈
        frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
          (n := n) (r := r) (M := M) (blocks i) x y (a i) (s i) := by
    change (outerFeatureMatrixEnvironmentTuple n r z,
      initializationOuterFeatureAnchorRows n r (blocks i) z) ∈
      frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
        (n := n) (r := r) (M := M) (blocks i) x y (a i) (s i)
    change (outerFeatureMatrixEnvironmentTuple n r z,
      initializationOuterFeatureAnchorRows n r (blocks i) z) ∈
      frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
        (n := n) (r := r) (M := M) (blocks i) x y (a i) (s i) at hgood
    exact hgood
  exact preimage_anchorColumnMarginEvent_subset_referenceCosineMinor_det_floor
    hn (blocks i) x y (s i) (hanchor i) (ha i) (hfloor i) hmargin

end

end MMNNTrain
