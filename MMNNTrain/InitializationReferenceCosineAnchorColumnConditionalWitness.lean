import MMNNTrain.ConditionalKernelTailIntegrationOnEvent
import MMNNTrain.InitializationOuterFeatureMatrixAnchorSupport
import MMNNTrain.InitializationReferenceCosineAnchorColumnContinuity
import MMNNTrain.InitializationReferenceCosineAnchorColumnEvent

/-!
Conditional anchor-column witness reduction.

Once the common environment has been fixed, anchor rows still have their
literal product law.  This file extracts the support-and-continuity consequence
needed for one conditional anchor block, without claiming uniformity over the
environment.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
/-- At a fixed common environment, a positive literal anchor-column minor at
an interior anchor witness gives a strictly positive conditional anchor-law
event.  This is a one-block statement: uniformity over environments and
disjoint-block amplification remain separate tasks. -/
theorem exists_pos_measure_anchorColumnDetFloor_of_interior_witness
    {n r M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n)
    {e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ}
    {anchor : S → ℝ × (Fin r → ℝ)}
    (hanchorPhase : ∀ k, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi)
    (hdet : 0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).det) :
    ∃ a : ℝ, 0 < a ∧ 0 <
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureAnchorRows n r S))
        {anchor' | a ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
          (M := M) e S anchor' x y s).det} := by
  let μ := (initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureAnchorRows n r S)
  let f : (S → ℝ × (Fin r → ℝ)) → ℝ := fun anchor' ↦
    (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor' x y s).det
  let a := f anchor / 2
  let U := {anchor' | a < f anchor'}
  have ha : 0 < a := by
    dsimp only [a, f]
    linarith
  have hcontinuous : Continuous f := by
    let g :
        (((Finset.univ \ initializationOuterFeatureCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ) ×
          (S → ℝ × (Fin r → ℝ))) → ℝ := fun p ↦
      (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
        (M := M) p.1 S p.2 x y s).det
    have hg : Continuous g := by
      simpa only [g] using
        continuous_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_det
          (M := M) S x y s
    convert hg.comp (continuous_const.prodMk continuous_id) using 1 <;> rfl
  have hUopen : IsOpen U := by
    dsimp only [U]
    exact isOpen_lt continuous_const hcontinuous
  have hanchorU : anchor ∈ U := by
    change f anchor / 2 < f anchor
    exact half_lt_self hdet
  have hUpos : 0 < μ U := by
    exact (Measure.mem_support_iff_forall anchor).mp
      (mem_support_initializationOuterFeatureAnchorRows hn hr S hanchorPhase)
      U (hUopen.mem_nhds hanchorU)
  refine ⟨a, ha, hUpos.trans_le ?_⟩
  apply measure_mono
  intro anchor' hanchor'
  exact (show a < f anchor' from hanchor').le

/-- The preceding conditional anchor-law event is exactly the measurable
anchor-margin fiber when the fixed common environment satisfies the required
frequency support. -/
theorem exists_pos_measure_anchorColumnMarginEvent_fiber_of_interior_witness
    {n r M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n)
    {e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ}
    {anchor : S → ℝ × (Fin r → ℝ)}
    (hfrequency : e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (hanchorPhase : ∀ k, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi)
    (hdet : 0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) e S anchor x y s).det) :
    ∃ a : ℝ, 0 < a ∧ 0 <
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureAnchorRows n r S))
        {anchor' | (e, anchor') ∈
          frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
            (n := n) (r := r) (M := M) S x y a s} := by
  obtain ⟨a, ha, hpositive⟩ :=
    exists_pos_measure_anchorColumnDetFloor_of_interior_witness
      (M := M) hn hr S x y s hanchorPhase hdet
  refine ⟨a, ha, ?_⟩
  have hset :
      {anchor' | a ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
        (M := M) e S anchor' x y s).det} =
        {anchor' | (e, anchor') ∈
          frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
            (n := n) (r := r) (M := M) S x y a s} := by
    ext anchor'
    simp only [frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent,
      Set.mem_setOf_eq, hfrequency, true_and]
  rw [← hset]
  exact hpositive

/-- A conditional literal anchor-margin estimate on a measurable good-environment set transports
to the initialized probability space.  The premise is deliberately the exact varying fiber of
the anchor conditional law: deriving its uniform inverse-logarithmic bound is the remaining
analytic task. -/
theorem measure_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent_le
    {n r M : ℕ} (S : Finset (Fin n)) (x y a : ℝ) (s : Fin 5 → Fin n)
    {A : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)} (hA : MeasurableSet A) {c : ℝ≥0∞}
    (hκ : ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A →
        (initializationOuterFeatureAnchorRemainderConditionalKernel n r S).fst e
          (Prod.mk e ⁻¹'
            frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) S x y a s) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | (outerFeatureMatrixEnvironmentTuple n r z,
          initializationOuterFeatureAnchorRows n r S z) ∈
            frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) S x y a s} ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Aᶜ + c := by
  let _ : IsSFiniteKernel (initializationOuterFeatureAnchorRemainderConditionalKernel n r S) := by
    unfold initializationOuterFeatureAnchorRemainderConditionalKernel
    infer_instance
  let _ : IsSFiniteKernel
      (initializationOuterFeatureAnchorRemainderConditionalKernel n r S).fst := by
    infer_instance
  simpa using
    HasCondDistrib.measure_preimage_pair_le_measure_map_compl_add_of_ae_on
      (initialization_outerFeatureAnchorRemainder_hasCondDistrib n r S).fst hA
      (measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
        (n := n) (r := r) (M := M) S x y a s) hκ

end

end MMNNTrain
