import MMNNTrain.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.InitializationOuterFeatureMatrixAnchorRemainderIndependence

/-!
Independence of disjoint initialized anchor blocks.

The conditional reference-cosine margin uses a finite anchor block of outer
phase/weight rows.  Two blocks with disjoint row indices are genuinely
independent under the initialized product law.  This file records the exact
two-block factorization that a later disjoint-block amplification argument
needs; it makes no claim that a nonlinear determinant event has a uniform
success probability.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Disjoint finite anchor blocks of initialized outer rows are independent.
This is a direct specialization of Mathlib's finite-set independence theorem
for the already established independent family of complete outer rows. -/
theorem initialization_outerFeatureAnchorRows_indepFun_of_disjoint
    {n r : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T) :
    IndepFun
      (initializationOuterFeatureAnchorRows n r S)
      (initializationOuterFeatureAnchorRows n r T)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hrow : ∀ k : Fin n, Measurable (initializationOuterFeatureRowPair n r k) := by
    intro k
    unfold initializationOuterFeatureRowPair
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)
  change IndepFun
    (fun z (k : S) ↦ initializationOuterFeatureRowPair n r k z)
    (fun z (k : T) ↦ initializationOuterFeatureRowPair n r k z)
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
  exact (initialization_outerFeatureRowPair_iIndepFun n r).indepFun_finset S T hST hrow

/-- Measurable events depending respectively on two disjoint initialized
anchor blocks have exactly factorized probability.  The conclusion is stated
before conditioning: later use may condition on the common non-outer-feature
environment, but the independent row coordinates themselves are unchanged. -/
theorem measure_inter_preimage_initializationOuterFeatureAnchorRows_eq_mul_of_disjoint
    {n r : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T)
    (A : Set (S → ℝ × (Fin r → ℝ))) (B : Set (T → ℝ × (Fin r → ℝ)))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((initializationOuterFeatureAnchorRows n r S) ⁻¹' A ∩
          (initializationOuterFeatureAnchorRows n r T) ⁻¹' B) =
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ((initializationOuterFeatureAnchorRows n r S) ⁻¹' A) *
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ((initializationOuterFeatureAnchorRows n r T) ⁻¹' B) := by
  exact ProbabilityTheory.IndepFun.measure_inter_preimage_eq_mul
    (initialization_outerFeatureAnchorRows_indepFun_of_disjoint S T hST) A B hA hB

/-- The literal conditional kernel for the complete outer row array.  Naming
this constant product kernel prevents subsequent block arguments from
silently replacing conditional independence by unconditional independence. -/
def initializationOuterFeatureMatrixConditionalKernel (n r : ℕ) :
    Kernel
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ)
      (Fin n → ℝ × (Fin r → ℝ)) :=
  Kernel.const
    ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k))

/-- Every fiber of the named outer-row conditional kernel is the actual law
of the complete initialized outer row array. -/
theorem initializationOuterFeatureMatrixConditionalKernel_apply
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    initializationOuterFeatureMatrixConditionalKernel n r e =
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureMatrix n r) := by
  rw [initializationOuterFeatureMatrixConditionalKernel, Kernel.const_apply]
  exact (initialization_outerFeatureMatrix_map_eq_pi_rowPair n r).symm

/-- The named product kernel is the conditional distribution of all outer
rows after the common non-outer-feature coordinates are exposed. -/
theorem initialization_outerFeatureMatrix_hasCondDistrib_namedKernel
    (n r : ℕ) :
    HasCondDistrib
      (initializationOuterFeatureMatrix n r)
      (outerFeatureMatrixEnvironmentTuple n r)
      (initializationOuterFeatureMatrixConditionalKernel n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  simpa only [initializationOuterFeatureMatrixConditionalKernel] using
    initialization_outerFeatureMatrix_hasCondDistrib_pi_rowPair n r

/-- Given the common non-outer-feature environment, the two projections onto
disjoint anchor blocks are independent in the literal conditional product
kernel.  Unlike the preceding unconditional fact, this has the kernel form
needed before integrating environment-dependent margin events. -/
theorem initialization_outerFeatureMatrix_kernel_indepFun_anchorBlocks_of_disjoint
    {n r : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T) :
    Kernel.IndepFun
      (initializationOuterFeatureAnchorProjection (r := r) S)
      (initializationOuterFeatureAnchorProjection (r := r) T)
      (initializationOuterFeatureMatrixConditionalKernel n r)
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r)) := by
  have hrow : ∀ k : Fin n, Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦ rows k) := by
    intro k
    exact measurable_pi_apply k
  change Kernel.IndepFun
    (fun rows (k : S) ↦ rows k)
    (fun rows (k : T) ↦ rows k)
    (initializationOuterFeatureMatrixConditionalKernel n r)
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (outerFeatureMatrixEnvironmentTuple n r))
  exact (initialization_outerFeatureMatrix_kernel_iIndepFun_rowPair n r).indepFun_finset S T hST hrow

/-- Because the outer-row conditional kernel is constant, its disjoint-block
event factorization holds at every frozen environment.  The measurable block
events may consequently be specialized after the environment is fixed. -/
theorem initializationOuterFeatureMatrixConditionalKernel_inter_anchorBlocks_eq_mul_of_disjoint
    {n r : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (A : Set (S → ℝ × (Fin r → ℝ))) (B : Set (T → ℝ × (Fin r → ℝ)))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    initializationOuterFeatureMatrixConditionalKernel n r e
        ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹' A ∩
          (initializationOuterFeatureAnchorProjection (r := r) T) ⁻¹' B) =
      initializationOuterFeatureMatrixConditionalKernel n r e
          ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹' A) *
        initializationOuterFeatureMatrixConditionalKernel n r e
          ((initializationOuterFeatureAnchorProjection (r := r) T) ⁻¹' B) := by
  have hmatrix : Measurable (initializationOuterFeatureMatrix n r) :=
    measurable_initializationOuterFeatureMatrix n r
  have hprojectionS : Measurable (initializationOuterFeatureAnchorProjection (r := r) S) := by
    unfold initializationOuterFeatureAnchorProjection
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply (k : Fin n)
  have hprojectionT : Measurable (initializationOuterFeatureAnchorProjection (r := r) T) := by
    unfold initializationOuterFeatureAnchorProjection
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply (k : Fin n)
  have hAB : MeasurableSet
      ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹' A ∩
        (initializationOuterFeatureAnchorProjection (r := r) T) ⁻¹' B) :=
    (hA.preimage hprojectionS).inter (hB.preimage hprojectionT)
  have hAS : MeasurableSet ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹' A) :=
    hA.preimage hprojectionS
  have hBT : MeasurableSet ((initializationOuterFeatureAnchorProjection (r := r) T) ⁻¹' B) :=
    hB.preimage hprojectionT
  simp only [initializationOuterFeatureMatrixConditionalKernel_apply]
  rw [Measure.map_apply hmatrix hAB, Measure.map_apply hmatrix hAS,
    Measure.map_apply hmatrix hBT]
  change
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((initializationOuterFeatureAnchorRows n r S) ⁻¹' A ∩
          (initializationOuterFeatureAnchorRows n r T) ⁻¹' B) =
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ((initializationOuterFeatureAnchorRows n r S) ⁻¹' A) *
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ((initializationOuterFeatureAnchorRows n r T) ⁻¹' B)
  exact measure_inter_preimage_initializationOuterFeatureAnchorRows_eq_mul_of_disjoint
    S T hST A B hA hB

/-- The conditional product kernel has the exact two-block event
factorization.  This is deliberately an a.e. statement in the common
environment, as required by the general kernel independence interface. -/
theorem ae_measure_initializationOuterFeatureMatrix_kernel_inter_anchorBlocks_eq_mul_of_disjoint
    {n r : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T)
    (A : Set (S → ℝ × (Fin r → ℝ))) (B : Set (T → ℝ × (Fin r → ℝ)))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∀ᵐ e ∂((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r)),
      initializationOuterFeatureMatrixConditionalKernel n r e
          ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹' A ∩
            (initializationOuterFeatureAnchorProjection (r := r) T) ⁻¹' B) =
        initializationOuterFeatureMatrixConditionalKernel n r e
            ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹' A) *
          initializationOuterFeatureMatrixConditionalKernel n r e
              ((initializationOuterFeatureAnchorProjection (r := r) T) ⁻¹' B) := by
  exact ProbabilityTheory.Kernel.IndepFun.measure_inter_preimage_eq_mul
    (initialization_outerFeatureMatrix_kernel_indepFun_anchorBlocks_of_disjoint S T hST) A B hA hB

/-- Two disjoint outer-row block failures with environment-dependent
measurable fibers have a product conditional charge.  This is the concrete
two-block amplification interface for anchor-margin events: only the common
environment complement remains additive. -/
theorem measure_inter_preimage_outerFeatureAnchorBlocks_le_measure_map_compl_add_mul_of_ae_on
    {n r : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T)
    {A : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)}
    {C : Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (S → ℝ × (Fin r → ℝ)))}
    {D : Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (T → ℝ × (Fin r → ℝ)))}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hD : MeasurableSet D)
    {q : ℝ≥0∞}
    (hsmallS : ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A → initializationOuterFeatureMatrixConditionalKernel n r e
        ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹' (Prod.mk e ⁻¹' C)) ≤ q)
    (hsmallT : ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A → initializationOuterFeatureMatrixConditionalKernel n r e
        ((initializationOuterFeatureAnchorProjection (r := r) T) ⁻¹' (Prod.mk e ⁻¹' D)) ≤ q) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | (outerFeatureMatrixEnvironmentTuple n r z,
          initializationOuterFeatureAnchorRows n r S z) ∈ C ∧
          (outerFeatureMatrixEnvironmentTuple n r z,
            initializationOuterFeatureAnchorRows n r T z) ∈ D} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Aᶜ + q * q := by
  have hprojectionS : Measurable (initializationOuterFeatureAnchorProjection (r := r) S) := by
    unfold initializationOuterFeatureAnchorProjection
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply (k : Fin n)
  have hprojectionT : Measurable (initializationOuterFeatureAnchorProjection (r := r) T) := by
    unfold initializationOuterFeatureAnchorProjection
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply (k : Fin n)
  have hfactor : ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A → initializationOuterFeatureMatrixConditionalKernel n r e
        ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹' (Prod.mk e ⁻¹' C) ∩
          (initializationOuterFeatureAnchorProjection (r := r) T) ⁻¹' (Prod.mk e ⁻¹' D)) =
        initializationOuterFeatureMatrixConditionalKernel n r e
          ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹' (Prod.mk e ⁻¹' C)) *
          initializationOuterFeatureMatrixConditionalKernel n r e
            ((initializationOuterFeatureAnchorProjection (r := r) T) ⁻¹' (Prod.mk e ⁻¹' D)) := by
    refine Filter.Eventually.of_forall ?_
    intro e he
    exact initializationOuterFeatureMatrixConditionalKernel_inter_anchorBlocks_eq_mul_of_disjoint
      S T hST e _ _
      (hC.preimage (measurable_const.prodMk measurable_id))
      (hD.preimage (measurable_const.prodMk measurable_id))
  let _ : IsSFiniteKernel (initializationOuterFeatureMatrixConditionalKernel n r) := by
    unfold initializationOuterFeatureMatrixConditionalKernel
    infer_instance
  have htail :=
    HasCondDistrib.measure_inter_preimage_pair_le_measure_map_compl_add_mul_of_ae_on
      (initialization_outerFeatureMatrix_hasCondDistrib_namedKernel n r)
      hprojectionS hprojectionT hA hC hD hfactor hsmallS hsmallT
  convert htail using 1 <;> rfl

end

end MMNNTrain
