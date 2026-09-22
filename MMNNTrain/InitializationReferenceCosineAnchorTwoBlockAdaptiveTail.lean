import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveEvent
import MMNNTrain.InitializationOuterFeatureAnchorBlocksIndependence
import MMNNTrain.InitializationReferenceCosineAnchorDirectTail
import MMNNTrain.InitializationReferenceCosineAnchorColumnEvent
import MMNNTrain.InitializationReferenceCosineAnchorColumnTraceBound

/-!
Two-block amplification for literal reference-cosine anchor margins.

The one-block direct anchor argument gives a deterministic selected-minor
floor.  Two disjoint anchor blocks can use different selected minors; failure
of the adaptive minor event then forces both block margins to fail.  Combined
with the conditional product-kernel transport, this squares a supplied
blockwise fiber failure charge.  Establishing that supplied charge remains
the analytic anchor-margin problem.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- On the literal supported anchor-margin event, the selected full minor
has the direct determinant floor determined by the canonical trace cap. -/
theorem preimage_anchorColumnMarginEvent_subset_referenceCosineMinor_det_floor
    {n r M : ℕ} (hn : n ≠ 0) (S : Finset (Fin n)) (x y : ℝ)
    (s : Fin 5 → Fin n) (hanchor : ∀ i, s i ∈ S)
    {a d : ℝ} (ha : 0 ≤ a)
    (hfloor : d ≤ (a / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5) :
    (fun z : InitializationCoordinate n r → ℝ ↦
      (outerFeatureMatrixEnvironmentTuple n r z,
        initializationOuterFeatureAnchorRows n r S z)) ⁻¹'
        frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
          (n := n) (r := r) (M := M) S x y a s ⊆
      {z | d ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z))
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
          (nonAmplitudeEnvironmentTuple n r z)) s).det} := by
  intro z hz
  change outerFeatureMatrixEnvironmentTuple n r z ∈
      outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r ∧
      a ≤ (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
        (M := M) (outerFeatureMatrixEnvironmentTuple n r z) S
        (initializationOuterFeatureAnchorRows n r S z) x y s).det at hz
  have hnreal : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hSnonempty : S.Nonempty := ⟨s 0, hanchor 0⟩
  have hScard : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSnonempty
  have htraceCap : 0 < 5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by
    exact mul_pos (mul_pos (by norm_num) hScard) (sq_pos_of_pos (inv_pos.mpr hnreal))
  change d ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
    (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r z))
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y
      (nonAmplitudeEnvironmentTuple n r z)) s).det
  rw [← frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_rows_eq_minor
    (M := M) S z x y s]
  exact hfloor.trans
    (frozenHiddenTaylorConditionalReferenceCosineAnchorRemainderGram_det_lower
      (M := M) (outerFeatureMatrixEnvironmentTuple n r z) S
      (initializationOuterFeatureAnchorRows n r S z)
      (initializationOuterFeatureRemainderRows n r S z) x y s hanchor ha hz.2
      (trace_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram_le
        (M := M) hn (outerFeatureMatrixEnvironmentTuple n r z) hz.1 S
        (initializationOuterFeatureAnchorRows n r S z) x y s)
      htraceCap)

/-- If two disjoint anchor blocks each have conditional failure at most `q`
on a common environment event, then the literal adaptive five-row determinant
failure costs at most `q^2` plus the common-environment complement.  The two
blocks may certify different injected selected minors. -/
theorem measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_two_anchor_blocks
    {n r M : ℕ} (hn : n ≠ 0) (S T : Finset (Fin n)) (hST : Disjoint S T)
    (x y : ℝ) (sS sT : Fin 5 → Fin n)
    (hsS : Function.Injective sS) (hsT : Function.Injective sT)
    (hanchorS : ∀ i, sS i ∈ S) (hanchorT : ∀ i, sT i ∈ T)
    {aS aT d : ℝ} (haS : 0 ≤ aS) (haT : 0 ≤ aT)
    (hfloorS : d ≤ (aS / (5 * (S.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5)
    (hfloorT : d ≤ (aT / (5 * (T.card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5)
    {A : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)} (hA : MeasurableSet A)
    {q : ℝ≥0∞}
    (hsmallS : ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A → initializationOuterFeatureMatrixConditionalKernel n r e
        ((initializationOuterFeatureAnchorProjection (r := r) S) ⁻¹'
          (Prod.mk e ⁻¹'
            (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) S x y aS sS)ᶜ)) ≤ q)
    (hsmallT : ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ A → initializationOuterFeatureMatrixConditionalKernel n r e
        ((initializationOuterFeatureAnchorProjection (r := r) T) ⁻¹'
          (Prod.mk e ⁻¹'
            (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) T x y aT sT)ᶜ)) ≤ q) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)
      (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y d)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Aᶜ + q * q := by
  let CS := frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
    (n := n) (r := r) (M := M) S x y aS sS
  let CT := frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
    (n := n) (r := r) (M := M) T x y aT sT
  have hCS : MeasurableSet CS :=
    measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
      S x y aS sS
  have hCT : MeasurableSet CT :=
    measurableSet_frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
      T x y aT sT
  have hboth :=
    measure_inter_preimage_outerFeatureAnchorBlocks_le_measure_map_compl_add_mul_of_ae_on
      S T hST hA hCS.compl hCT.compl hsmallS hsmallT
  have hnonamplitude : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hadaptive : MeasurableSet
      (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y d) :=
    measurableSet_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent x y d
  rw [Measure.map_apply hnonamplitude hadaptive.compl]
  refine (measure_mono ?_).trans hboth
  intro z hz
  have hnot : nonAmplitudeEnvironmentTuple n r z ∉
      frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y d := hz
  constructor
  · simp only [Set.mem_compl_iff]
    intro hgood
    apply hnot
    refine ⟨sS, hsS, ?_⟩
    exact preimage_anchorColumnMarginEvent_subset_referenceCosineMinor_det_floor
      hn S x y sS hanchorS haS hfloorS hgood
  · simp only [Set.mem_compl_iff]
    intro hgood
    apply hnot
    refine ⟨sT, hsT, ?_⟩
    exact preimage_anchorColumnMarginEvent_subset_referenceCosineMinor_det_floor
      hn T x y sT hanchorT haT hfloorT hgood

end

end MMNNTrain
