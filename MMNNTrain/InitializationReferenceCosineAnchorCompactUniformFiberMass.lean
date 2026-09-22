import MMNNTrain.InitializationReferenceCosineAnchorColumnConditionalWitness
import MMNNTrain.InitializationOuterFeatureAnchorBlocksIndependence
import Mathlib.Topology.Constructions.SumProd

/-!
Compact uniformization of literal anchor-column witnesses.

For a fixed compact common-environment set, pointwise interior anchor
witnesses with a positive determinant have a common determinant floor and a
common positive anchor-fiber mass.  This is deliberately qualitative: it
does not bound the complement of the compact set and it does not make the
positive mass uniform in width.  Those are the remaining analytic inputs
needed before independent anchor blocks can amplify the event.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Projecting the constant complete-row conditional kernel to one anchor
block recovers exactly the literal initialized anchor-row law. -/
theorem initializationOuterFeatureMatrixConditionalKernel_anchorProjection_apply
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (S : Finset (Fin n)) (B : Set (S → ℝ × (Fin r → ℝ)))
    (hB : MeasurableSet B) :
    initializationOuterFeatureMatrixConditionalKernel n r e
        ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹' B) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureAnchorRows n r S) B := by
  rw [initializationOuterFeatureMatrixConditionalKernel_apply]
  have hmatrix : Measurable (initializationOuterFeatureMatrix n r) :=
    measurable_initializationOuterFeatureMatrix n r
  have hprojection : Measurable (initializationOuterFeatureAnchorProjection (r := r) S) := by
    unfold initializationOuterFeatureAnchorProjection
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply (k : Fin n)
  rw [Measure.map_apply hmatrix (hB.preimage hprojection)]
  rw [Measure.map_apply (measurable_initializationOuterFeatureAnchorRows n r S) hB]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 200000 in
/-- A compact family of pointwise interior anchor witnesses has one positive
literal determinant floor and one positive lower bound for the corresponding
anchor-law fiber masses.  The theorem performs only finite-cover and support
bookkeeping; it does not claim a quantitative probability for `K`. -/
theorem exists_pos_uniform_anchorColumnDetFloor_measure_of_isCompact
    {n r M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n)
    {K : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hpoint : ∀ e ∈ K, ∃ anchor : S → ℝ × (Fin r → ℝ),
      (∀ k, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi) ∧
        0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
          (M := M) e S anchor x y s).det) :
    ∃ a : ℝ, 0 < a ∧ ∃ c : ℝ≥0∞, 0 < c ∧ ∀ e ∈ K,
      c ≤ ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureAnchorRows n r S))
        {anchor' | a ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
          (M := M) e S anchor' x y s).det} := by
  classical
  let μ := (initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureAnchorRows n r S)
  let f :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (S → ℝ × (Fin r → ℝ)) → ℝ := fun p ↦
    (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
      (M := M) p.1 S p.2 x y s).det
  have hf : Continuous f := by
    exact continuous_uncurry_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_det
      (M := M) S x y s
  choose anchor hphase hdet using fun p : K ↦ hpoint p.1 p.2
  let b : K → ℝ := fun p ↦ f (p.1, anchor p) / 2
  let W : K → Set
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) ×
        (S → ℝ × (Fin r → ℝ))) := fun p ↦ {q | b p < f q}
  have hWopen : ∀ p : K, IsOpen (W p) := by
    intro p
    exact isOpen_lt continuous_const hf
  have hanchorW : ∀ p : K, (p.1, anchor p) ∈ W p := by
    intro p
    change f (p.1, anchor p) / 2 < f (p.1, anchor p)
    exact half_lt_self (hdet p)
  choose U V hUopen hpU hVopen hanchorV hUV using fun p : K ↦
    mem_nhds_prod_iff'.mp ((hWopen p).mem_nhds (hanchorW p))
  have hVpos : ∀ p : K, 0 < μ (V p) := by
    intro p
    exact (Measure.mem_support_iff_forall (anchor p)).mp
      (mem_support_initializationOuterFeatureAnchorRows hn hr S (hphase p))
      (V p) ((hVopen p).mem_nhds (hanchorV p))
  have hcover : K ⊆ ⋃ p : K, U p := by
    intro e he
    exact Set.mem_iUnion.mpr ⟨⟨e, he⟩, hpU ⟨e, he⟩⟩
  obtain ⟨t, htcover⟩ := hK.elim_finite_subcover U hUopen hcover
  have htne : t.Nonempty := by
    obtain ⟨e, he⟩ := hKne
    obtain ⟨p, hpt, hep⟩ := Set.mem_iUnion₂.mp (htcover he)
    exact ⟨p, hpt⟩
  let a : ℝ := t.inf' htne b
  let c : ℝ≥0∞ := t.inf' htne fun p ↦ μ (V p)
  have ha : 0 < a := by
    obtain ⟨p, hpt, hp⟩ := Finset.exists_mem_eq_inf' htne b
    change 0 < t.inf' htne b
    rw [hp]
    change 0 < f (p.1, anchor p) / 2
    exact half_pos (hdet p)
  have hc : 0 < c := by
    obtain ⟨p, hpt, hp⟩ :=
      Finset.exists_mem_eq_inf' htne (fun p ↦ μ (V p))
    change 0 < t.inf' htne (fun p ↦ μ (V p))
    rw [hp]
    exact hVpos p
  refine ⟨a, ha, c, hc, ?_⟩
  intro e he
  obtain ⟨p, hpt, hep⟩ := Set.mem_iUnion₂.mp (htcover he)
  have hca : c ≤ μ (V p) := by
    exact Finset.inf'_le (fun p ↦ μ (V p)) hpt
  refine hca.trans (measure_mono ?_)
  intro anchor' hanchor'
  have hab : a ≤ b p := by
    exact Finset.inf'_le b hpt
  have hstrict : b p < f (e, anchor') := hUV p ⟨hep, hanchor'⟩
  change a ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
    (M := M) e S anchor' x y s).det
  simpa only [f] using hab.trans hstrict.le

/-- On a compact frequency-supported environment set, the uniform positive
fiber mass yields a strict one-block anchor-margin failure bound. This is the
form consumed by conditional block amplification, although neither `c` nor
the probability of the environment set is asserted to be width-uniform. -/
theorem exists_pos_uniform_anchorColumnMargin_failure_of_isCompact
    {n r M : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n)
    {K : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hfrequency : ∀ e ∈ K,
      e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (hpoint : ∀ e ∈ K, ∃ anchor : S → ℝ × (Fin r → ℝ),
      (∀ k, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi) ∧
        0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
          (M := M) e S anchor x y s).det) :
    ∃ a : ℝ, 0 < a ∧ ∃ c : ℝ≥0∞, 0 < c ∧ ∀ e ∈ K,
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureAnchorRows n r S))
        (Prod.mk e ⁻¹'
          frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
            (n := n) (r := r) (M := M) S x y a s)ᶜ ≤ 1 - c := by
  let μ := (initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureAnchorRows n r S)
  let _ : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map
      (measurable_initializationOuterFeatureAnchorRows n r S).aemeasurable
  obtain ⟨a, ha, c, hc, hfiber⟩ :=
    exists_pos_uniform_anchorColumnDetFloor_measure_of_isCompact
      (M := M) hn hr S x y s hK hKne hpoint
  refine ⟨a, ha, c, hc, ?_⟩
  intro e he
  let B := Prod.mk e ⁻¹'
    frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
      (n := n) (r := r) (M := M) S x y a s
  have hBmeasurable : MeasurableSet B := by
    exact (measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
      (n := n) (r := r) (M := M) S x y a s).preimage
        (measurable_const.prodMk measurable_id)
  have hB : B = {anchor' |
      a ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
        (M := M) e S anchor' x y s).det} := by
    ext anchor'
    simp only [B,
      frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent,
      Set.mem_preimage, Set.mem_setOf_eq, hfrequency e he, true_and]
  change μ Bᶜ ≤ 1 - c
  apply prob_compl_le_one_sub_of_le_prob _ hBmeasurable
  rw [hB]
  exact hfiber e he

/-- A pointwise compact-set anchor-margin failure bound has the same form for
the literal complete-row conditional kernel. This is the projection bridge
between the one-block compact argument and disjoint block amplification. -/
theorem ae_initializationOuterFeatureMatrixConditionalKernel_anchorMargin_failure_le_of_forall_on
    {n r M : ℕ} (S : Finset (Fin n)) (x y a : ℝ) (s : Fin 5 → Fin n)
    {A : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)}
    {q : ℝ≥0∞}
    (hsmall : ∀ e ∈ A,
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureAnchorRows n r S))
        (Prod.mk e ⁻¹'
          frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
            (n := n) (r := r) (M := M) S x y a s)ᶜ ≤ q) :
    ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A → initializationOuterFeatureMatrixConditionalKernel n r e
        ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹'
          (Prod.mk e ⁻¹'
            frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) S x y a s)ᶜ) ≤ q := by
  refine Filter.Eventually.of_forall ?_
  intro e he
  have hfiber : MeasurableSet
      (Prod.mk e ⁻¹'
        frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
          (n := n) (r := r) (M := M) S x y a s)ᶜ := by
    exact (measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
      (n := n) (r := r) (M := M) S x y a s).preimage
        (measurable_const.prodMk measurable_id) |>.compl
  rw [initializationOuterFeatureMatrixConditionalKernel_anchorProjection_apply e S _ hfiber]
  exact hsmall e he

end

end MMNNTrain
