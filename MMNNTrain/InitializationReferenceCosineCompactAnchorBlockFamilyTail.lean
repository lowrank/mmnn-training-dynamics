import MMNNTrain.InitializationReferenceCosineAnchorBlockFamilyAdaptiveTail
import MMNNTrain.InitializationReferenceCosineAnchorCompactUniformFiberMass

/-!
Qualitative finite-block amplification from compact anchor witnesses.

This is the many-block version of the compact two-anchor construction.  It
uniformizes every fixed block over the same compact common-environment set and
then applies the literal finite-family adaptive-minor amplifier.  As before,
the resulting `q` is only positive-width qualitative data: no bound on the
compact complement or on `q` as width grows is asserted here.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- Compact pointwise interior witnesses for a finite family of pairwise
disjoint anchor blocks yield a literal `q ^ m` adaptive-minor tail.  The
single common compact environment complement is charged once. -/
theorem exists_referenceCosineAdaptiveFiveRowMinor_tail_of_compactAnchorBlockFamilyWitnesses
    {n r M m : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (blocks : Fin m → Finset (Fin n))
    (hdisjoint : ∀ ⦃i j : Fin m⦄, i ≠ j → Disjoint (blocks i) (blocks j))
    (x y : ℝ) (s : ∀ i : Fin m, Fin 5 → Fin n)
    (hs : ∀ i, Function.Injective (s i))
    (hanchor : ∀ i j, s i j ∈ blocks i)
    {K : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)}
    (hKmeasurable : MeasurableSet K) (hKcompact : IsCompact K) (hKne : K.Nonempty)
    (hfrequency : ∀ e ∈ K,
      e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (hpoint : ∀ (i : Fin m) (e : _), e ∈ K → ∃ anchor : blocks i → ℝ × (Fin r → ℝ),
      (∀ k : blocks i, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi) ∧
        0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
          (M := M) e (blocks i) anchor x y (s i)).det) :
    ∃ a : Fin m → ℝ, (∀ i, 0 < a i) ∧ ∃ c : Fin m → ℝ≥0∞, (∀ i, 0 < c i) ∧
      ∃ q : ℝ≥0∞, (∀ i, 1 - c i ≤ q) ∧ ∀ {d : ℝ},
        (∀ i, d ≤ (a i / (5 * ((blocks i).card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5) →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)
          (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
            (n := n) (r := r) (M := M) x y d)ᶜ ≤
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (outerFeatureMatrixEnvironmentTuple n r) Kᶜ + q ^ m := by
  choose a ha c hc hfailure using fun i ↦
    exists_pos_uniform_anchorColumnMargin_failure_of_isCompact
      (M := M) hn hr (blocks i) x y (s i) hKcompact hKne hfrequency
      (fun e he ↦ hpoint i e he)
  let q : ℝ≥0∞ := ⨆ i : Fin m, 1 - c i
  have hq : ∀ i, 1 - c i ≤ q := by
    intro i
    exact le_iSup (fun j : Fin m ↦ 1 - c j) i
  have hsmall : ∀ i, ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ K → initializationOuterFeatureMatrixConditionalKernel n r e
        ((fun rows ↦
          initializationOuterFeatureAnchorBlockFamilyProjection (r := r) blocks rows i) ⁻¹'
          (Prod.mk e ⁻¹'
            (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) (blocks i) x y (a i) (s i))ᶜ)) ≤ q := by
    intro i
    have hkernel :=
      ae_initializationOuterFeatureMatrixConditionalKernel_anchorMargin_failure_le_of_forall_on
        (M := M) (blocks i) x y (a i) (s i) (hfailure i)
    filter_upwards [hkernel] with e he hmem
    have hbound := by
      simpa only [initializationOuterFeatureAnchorProjection,
        initializationOuterFeatureAnchorBlockFamilyProjection] using he hmem
    exact hbound.trans (hq i)
  refine ⟨a, ha, c, hc, q, hq, ?_⟩
  intro d hfloor
  simpa [Finset.prod_const, Fintype.card_fin] using
    (measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_anchorBlockFamily
      (M := M) hn blocks hdisjoint x y s hs hanchor (fun i ↦ (ha i).le) hfloor
      hKmeasurable hsmall)

/-- The finite-block compact-witness tail can choose its common failure charge
strictly below one as soon as the block family is nonempty.  The earlier
qualitative endpoint retained only the domination inequalities; this version
uses the finite minimum of the positive fibre masses, which is the datum
needed to turn a block count into genuine amplification. -/
theorem exists_referenceCosineAdaptiveFiveRowMinor_tail_of_compactAnchorBlockFamilyWitnesses_lt_one
    {n r M m : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hm : m ≠ 0)
    (blocks : Fin m → Finset (Fin n))
    (hdisjoint : ∀ ⦃i j : Fin m⦄, i ≠ j → Disjoint (blocks i) (blocks j))
    (x y : ℝ) (s : ∀ i : Fin m, Fin 5 → Fin n)
    (hs : ∀ i, Function.Injective (s i))
    (hanchor : ∀ i j, s i j ∈ blocks i)
    {K : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)}
    (hKmeasurable : MeasurableSet K) (hKcompact : IsCompact K) (hKne : K.Nonempty)
    (hfrequency : ∀ e ∈ K,
      e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (hpoint : ∀ (i : Fin m) (e : _), e ∈ K → ∃ anchor : blocks i → ℝ × (Fin r → ℝ),
      (∀ k : blocks i, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi) ∧
        0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
          (M := M) e (blocks i) anchor x y (s i)).det) :
    ∃ a : Fin m → ℝ, (∀ i, 0 < a i) ∧ ∃ c : Fin m → ℝ≥0∞, (∀ i, 0 < c i) ∧
      ∃ q : ℝ≥0∞, q < 1 ∧ (∀ i, 1 - c i ≤ q) ∧ ∀ {d : ℝ},
        (∀ i, d ≤ (a i / (5 * ((blocks i).card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5) →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)
          (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
            (n := n) (r := r) (M := M) x y d)ᶜ ≤
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (outerFeatureMatrixEnvironmentTuple n r) Kᶜ + q ^ m := by
  choose a ha c hc hfailure using fun i ↦
    exists_pos_uniform_anchorColumnMargin_failure_of_isCompact
      (M := M) hn hr (blocks i) x y (s i) hKcompact hKne hfrequency
      (fun e he ↦ hpoint i e he)
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  let i0 : Fin m := ⟨0, hmpos⟩
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  let cmin : ℝ≥0∞ := Finset.univ.inf' huniv c
  have hcmin : 0 < cmin := by
    obtain ⟨i, hi, hci⟩ := Finset.exists_mem_eq_inf' huniv c
    dsimp [cmin]
    rw [hci]
    exact hc i
  let q : ℝ≥0∞ := 1 - cmin
  have hqLt : q < 1 := by
    dsimp only [q]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) hcmin.ne'
  have hq : ∀ i, 1 - c i ≤ q := by
    intro i
    dsimp only [q, cmin]
    exact tsub_le_tsub_left (Finset.inf'_le c (Finset.mem_univ i)) 1
  have hsmall : ∀ i, ∀ᵐ e ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map (outerFeatureMatrixEnvironmentTuple n r),
      e ∈ K → initializationOuterFeatureMatrixConditionalKernel n r e
        ((fun rows ↦
          initializationOuterFeatureAnchorBlockFamilyProjection (r := r) blocks rows i) ⁻¹'
          (Prod.mk e ⁻¹'
            (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGramMarginEvent
              (n := n) (r := r) (M := M) (blocks i) x y (a i) (s i))ᶜ)) ≤ q := by
    intro i
    have hkernel :=
      ae_initializationOuterFeatureMatrixConditionalKernel_anchorMargin_failure_le_of_forall_on
        (M := M) (blocks i) x y (a i) (s i) (hfailure i)
    filter_upwards [hkernel] with e he hmem
    have hbound := by
      simpa only [initializationOuterFeatureAnchorProjection,
        initializationOuterFeatureAnchorBlockFamilyProjection] using he hmem
    exact hbound.trans (hq i)
  refine ⟨a, ha, c, hc, q, hqLt, hq, ?_⟩
  intro d hfloor
  simpa [Finset.prod_const, Fintype.card_fin] using
    (measure_map_referenceCosineAdaptiveFiveRowMinorDetEvent_compl_le_anchorBlockFamily
      (M := M) hn blocks hdisjoint x y s hs hanchor (fun i ↦ (ha i).le) hfloor
      hKmeasurable hsmall)

end

end MMNNTrain
