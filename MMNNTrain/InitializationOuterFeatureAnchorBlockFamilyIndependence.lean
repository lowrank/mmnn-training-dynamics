import MMNNTrain.FiniteIndependentAmplification
import MMNNTrain.InitializationOuterFeatureAnchorBlocksIndependence
import Mathlib.Probability.Independence.InfinitePi

/-!
Mutual independence of a finite family of disjoint initialized anchor blocks.

The earlier anchor-block API recorded only the binary consequence of rowwise
product structure.  Iterated amplification needs the corresponding finite
family statement: a collection of pairwise disjoint blocks is mutually
independent after the common non-outer-feature environment is exposed.

This file proves that grouping fact once.  It has no determinant, margin, or
probability-floor hypothesis; the remaining analytic argument must still
supply a width-uniform one-block failure probability before this result can
produce an inverse-log tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Grouping a mutually independent finite family by a dependent finite
partition preserves mutual independence.  This is the finite product-measure
calculation absent from the binary `indepFun_finset` API. -/
theorem iIndepFun_piCurry_of_iIndepFun
    {ι Ω : Type*} [MeasurableSpace Ω] [Fintype ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {β : (i : ι) → κ i → Type*} [∀ i j, MeasurableSpace (β i j)]
    {μ : Measure Ω} {X : ∀ i, ∀ j, Ω → β i j}
    (hX : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun p : Sigma κ ↦ X p.1 p.2) μ) :
    iIndepFun (fun i (ω : Ω) j ↦ X i j ω) μ := by
  have hprobability : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let _ : ∀ i j, IsProbabilityMeasure (μ.map (X i j)) := fun i j ↦
    Measure.isProbabilityMeasure_map (hX i j).aemeasurable
  have hblock (i : ι) : iIndepFun (X i) μ := by
    refine hindep.precomp (g := fun j : κ i ↦ Sigma.mk i j) ?_
    intro j k hjk
    cases hjk
    rfl
  have hblockMap (i : ι) :
      μ.map (fun (ω : Ω) j ↦ X i j ω) = Measure.pi (fun j ↦ μ.map (X i j)) := by
    exact (iIndepFun_iff_map_fun_eq_pi_map
      (μ := μ) (f := X i) fun j ↦ (hX i j).aemeasurable).mp (hblock i)
  have hselectedMap :
      μ.map (fun (ω : Ω) (p : Sigma κ) ↦ X p.1 p.2 ω) =
        Measure.pi (fun p : Sigma κ ↦ μ.map (X p.1 p.2)) := by
    exact hindep.map_fun_eq_pi_map fun p ↦ (hX p.1 p.2).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (μ := μ) (f := fun i (ω : Ω) j ↦ X i j ω)
    fun i ↦ (measurable_pi_lambda _ fun j ↦ hX i j).aemeasurable).mpr ?_
  calc
    μ.map (fun (ω : Ω) i j ↦ X i j ω) =
        (μ.map (fun (ω : Ω) (p : Sigma κ) ↦ X p.1 p.2 ω)).map
          (MeasurableEquiv.piCurry β) := by
      rw [Measure.map_map (MeasurableEquiv.piCurry β).measurable
        (measurable_pi_lambda _ fun p ↦ hX p.1 p.2)]
      rfl
    _ = (Measure.pi (fun p : Sigma κ ↦ μ.map (X p.1 p.2))).map
        (MeasurableEquiv.piCurry β) := by rw [hselectedMap]
    _ = Measure.pi (fun i ↦ Measure.pi (fun j ↦ μ.map (X i j))) := by
      calc
        (Measure.pi (fun p : Sigma κ ↦ μ.map (X p.1 p.2))).map
            (MeasurableEquiv.piCurry β) =
            Measure.infinitePi (fun i ↦ Measure.infinitePi
              (fun j ↦ μ.map (X i j))) := by
          calc
            (Measure.pi (fun p : Sigma κ ↦ μ.map (X p.1 p.2))).map
                (MeasurableEquiv.piCurry β) =
                (Measure.infinitePi (fun p : Sigma κ ↦ μ.map (X p.1 p.2))).map
                  (MeasurableEquiv.piCurry β) := by
              rw [Measure.infinitePi_eq_pi]
            _ = Measure.infinitePi (fun i ↦ Measure.infinitePi
                (fun j ↦ μ.map (X i j))) :=
              Measure.infinitePi_map_piCurry (fun i j ↦ μ.map (X i j))
        _ = Measure.pi (fun i ↦ Measure.pi (fun j ↦ μ.map (X i j))) := by
          rw [Measure.infinitePi_eq_pi]
          congr with i
          rw [Measure.infinitePi_eq_pi]
    _ = Measure.pi (fun i ↦ μ.map (fun (ω : Ω) j ↦ X i j ω)) := by
      congr 1
      funext i
      exact (hblockMap i).symm

/-- Projection of a complete outer-row array to each block of a finite anchor
family.  The codomain remains dependent because the blocks may have distinct
cardinalities. -/
def initializationOuterFeatureAnchorBlockFamilyProjection
    {n r m : ℕ} (blocks : Fin m → Finset (Fin n)) :
    (Fin n → ℝ × (Fin r → ℝ)) → ∀ i, blocks i → ℝ × (Fin r → ℝ) :=
  fun rows i k ↦ rows k

/-- Pairwise disjoint finite anchor blocks are mutually independent under the
literal complete-row product law. -/
theorem initialization_outerFeatureMatrix_iIndepFun_anchorBlockFamily_of_pairwiseDisjoint
    {n r m : ℕ} (blocks : Fin m → Finset (Fin n))
    (hdisjoint : ∀ ⦃i j : Fin m⦄, i ≠ j → Disjoint (blocks i) (blocks j)) :
    iIndepFun
      (fun i (rows : Fin n → ℝ × (Fin r → ℝ)) ↦
        initializationOuterFeatureAnchorBlockFamilyProjection (r := r) blocks rows i)
      (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := by
  let ν : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)
  let _ : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  have hrows : iIndepFun
      (fun k (rows : Fin n → ℝ × (Fin r → ℝ)) ↦ rows k) (Measure.pi ν) := by
    simpa only [id_eq] using
      (iIndepFun_pi (X := fun _ : Fin n ↦ id) fun _ ↦ measurable_id.aemeasurable)
  have hinjective : Function.Injective
      (fun p : Sigma (fun i ↦ blocks i) ↦ p.2.1) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    change (j : Fin n) = (j' : Fin n) at h
    by_cases hij : i = i'
    · subst i'
      congr
      exact Subtype.ext h
    · exfalso
      apply (Finset.disjoint_left.1 (hdisjoint hij) j.2)
      simpa only [h] using j'.2
  have hselected : iIndepFun
      (fun (p : Sigma (fun i ↦ blocks i))
          (rows : Fin n → ℝ × (Fin r → ℝ)) ↦ rows p.2.1) (Measure.pi ν) :=
    hrows.precomp hinjective
  have hgrouped : iIndepFun
      (fun i (rows : Fin n → ℝ × (Fin r → ℝ)) (j : blocks i) ↦ rows (j : Fin n))
        (Measure.pi ν) :=
    iIndepFun_piCurry_of_iIndepFun
      (κ := fun i ↦ blocks i)
      (β := fun _ _ ↦ ℝ × (Fin r → ℝ))
      (X := fun i j (rows : Fin n → ℝ × (Fin r → ℝ)) ↦ rows (j : Fin n))
      (fun i j ↦ measurable_pi_apply (j : Fin n)) hselected
  change iIndepFun
    (fun i (rows : Fin n → ℝ × (Fin r → ℝ)) (j : blocks i) ↦ rows (j : Fin n))
    (Measure.pi ν)
  exact hgrouped

/-- The same mutual independence holds in the literal conditional kernel after
the common non-outer-feature environment has been exposed. -/
theorem initialization_outerFeatureMatrix_kernel_iIndepFun_anchorBlockFamily_of_pairwiseDisjoint
    {n r m : ℕ} (blocks : Fin m → Finset (Fin n))
    (hdisjoint : ∀ ⦃i j : Fin m⦄, i ≠ j → Disjoint (blocks i) (blocks j)) :
    Kernel.iIndepFun
      (fun i (rows : Fin n → ℝ × (Fin r → ℝ)) ↦
        initializationOuterFeatureAnchorBlockFamilyProjection (r := r) blocks rows i)
      (initializationOuterFeatureMatrixConditionalKernel n r)
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r)) := by
  simpa only [initializationOuterFeatureMatrixConditionalKernel] using
    (kernel_iIndepFun_const_of_iIndepFun
      (ν := (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r))
      (initialization_outerFeatureMatrix_iIndepFun_anchorBlockFamily_of_pairwiseDisjoint
        blocks hdisjoint))

/-- At every frozen common environment, measurable events on a pairwise
disjoint finite anchor-block family have exactly factorized probabilities.
This pointwise form is the one needed for environment-dependent margin
events, whose fibers cannot be placed directly in the fixed-event kernel API. -/
theorem initializationOuterFeatureMatrixConditionalKernel_iInter_anchorBlockFamily_eq_prod
    {n r m : ℕ} (blocks : Fin m → Finset (Fin n))
    (hdisjoint : ∀ ⦃i j : Fin m⦄, i ≠ j → Disjoint (blocks i) (blocks j))
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (C : ∀ i, Set (blocks i → ℝ × (Fin r → ℝ)))
    (hC : ∀ i, MeasurableSet (C i)) :
    initializationOuterFeatureMatrixConditionalKernel n r e
        (⋂ i, (fun rows ↦
          initializationOuterFeatureAnchorBlockFamilyProjection (r := r) blocks rows i) ⁻¹' C i) =
      ∏ i, initializationOuterFeatureMatrixConditionalKernel n r e
        ((fun rows ↦
          initializationOuterFeatureAnchorBlockFamilyProjection (r := r) blocks rows i) ⁻¹' C i) :=
    by
  rw [initializationOuterFeatureMatrixConditionalKernel, Kernel.const_apply]
  simpa only [initializationOuterFeatureAnchorBlockFamilyProjection] using
    (initialization_outerFeatureMatrix_iIndepFun_anchorBlockFamily_of_pairwiseDisjoint
      blocks hdisjoint).meas_iInter (fun i ↦ ⟨C i, hC i, rfl⟩)

end

end MMNNTrain
