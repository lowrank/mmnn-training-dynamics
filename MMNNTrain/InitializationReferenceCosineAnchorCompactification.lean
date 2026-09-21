import MMNNTrain.CompactEventRegularization
import MMNNTrain.InitializationReferenceCosineCompactAnchorBlockFamilyTail

/-!
Compactification of a measurable literal anchor-witness event.

This removes compact-set construction from the analytic tail problem.  A
future analytic argument need only prove a measurable common-environment event
of high probability on which every block has a pointwise interior witness.
Finite-dimensional inner regularity then supplies the compact input needed by
the literal anchor-fibre and independent-block arguments.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A measurable high-probability family of literal anchor witnesses can be
compactified before applying finite independent-block amplification.  The
result retains the strictly subunit block failure charge supplied by the
finite minimum of the compact fibre masses. -/
theorem exists_referenceCosineAdaptiveFiveRowMinor_tail_of_measurable_anchorBlockFamilyWitnesses
    {n r M m : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hm : m ≠ 0)
    (blocks : Fin m → Finset (Fin n))
    (hdisjoint : ∀ ⦃i j : Fin m⦄, i ≠ j → Disjoint (blocks i) (blocks j))
    (x y : ℝ) (s : ∀ i : Fin m, Fin 5 → Fin n)
    (hs : ∀ i, Function.Injective (s i))
    (hanchor : ∀ i j, s i j ∈ blocks i)
    {A : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)}
    (hAmeasurable : MeasurableSet A) {epsilon : ℝ≥0∞} (hepsilon : epsilon ≠ 0)
    (hprobability :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r) Aᶜ + epsilon < 1)
    (hfrequency : ∀ e ∈ A,
      e ∈ outerFeatureMatrixEnvironmentInnerFrequencyUnitEvent n r)
    (hpoint : ∀ (i : Fin m)
      (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ),
      e ∈ A → ∃ anchor : blocks i → ℝ × (Fin r → ℝ),
      (∀ k : blocks i, (anchor k).1 ∈ Set.Ioo (-Real.pi) Real.pi) ∧
        0 < (frozenHiddenTaylorConditionalReferenceCosineAnchorColumnGram
          (M := M) e (blocks i) anchor x y (s i)).det) :
    ∃ K : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ),
      K ⊆ A ∧ IsCompact K ∧
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Kᶜ ≤
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (outerFeatureMatrixEnvironmentTuple n r) Aᶜ + epsilon ∧
        ∃ a : Fin m → ℝ, (∀ i, 0 < a i) ∧ ∃ c : Fin m → ℝ≥0∞, (∀ i, 0 < c i) ∧
          ∃ q : ℝ≥0∞, q < 1 ∧ (∀ i, 1 - c i ≤ q) ∧ ∀ {d : ℝ},
            (∀ i, d ≤ (a i / (5 * ((blocks i).card : ℝ) * ((n : ℝ)⁻¹) ^ 2) ^ 4) ^ 5) →
            (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
              (nonAmplitudeEnvironmentTuple n r)
              (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
                (n := n) (r := r) (M := M) x y d)ᶜ ≤
              (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
                (outerFeatureMatrixEnvironmentTuple n r) Aᶜ + epsilon + q ^ m := by
  let μ : Measure ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (outerFeatureMatrixEnvironmentTuple n r)
  have hμmeasurable : Measurable (outerFeatureMatrixEnvironmentTuple n r) := by
    unfold outerFeatureMatrixEnvironmentTuple
    exact measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _
  let _ : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map hμmeasurable.aemeasurable
  obtain ⟨K, hKA, hKcompact, hKcomplement⟩ :=
    exists_isCompact_subset_measure_compl_le_add μ hAmeasurable hepsilon
  have hprobability' : μ Aᶜ + epsilon < 1 := by
    simpa only [μ] using hprobability
  have hKnonempty : K.Nonempty := by
    by_contra hKempty
    rw [Set.not_nonempty_iff_eq_empty.mp hKempty] at hKcomplement
    simp only [measure_empty, compl_empty] at hKcomplement
    have huniv : μ Set.univ = 1 := measure_univ
    apply (not_le_of_gt hprobability')
    simpa only [huniv] using hKcomplement
  obtain ⟨a, ha, c, hc, q, hqLt, hq, htail⟩ :=
    exists_referenceCosineAdaptiveFiveRowMinor_tail_of_compactAnchorBlockFamilyWitnesses_lt_one
      (M := M) hn hr hm blocks hdisjoint x y s hs hanchor hKcompact.measurableSet hKcompact
      hKnonempty (fun e he ↦ hfrequency e (hKA he))
      (fun i e he ↦ hpoint i e (hKA he))
  refine ⟨K, hKA, hKcompact, ?_, a, ha, c, hc, q, hqLt, hq, ?_⟩
  · simpa only [μ] using hKcomplement
  · intro d hfloor
    calc
      _ ≤ μ Kᶜ + q ^ m := htail hfloor
      _ = q ^ m + μ Kᶜ := by ac_rfl
      _ ≤ q ^ m + (μ Aᶜ + epsilon) :=
        add_le_add_right hKcomplement (q ^ m)
      _ = μ Aᶜ + epsilon + q ^ m := by ac_rfl

end

end MMNNTrain
