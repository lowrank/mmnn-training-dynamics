import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineCommonEvent
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorAdaptiveOn
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMeasurability

/-!
The measurable adaptive five-row event for the literal reference-cosine
minor.  The finite family of selectors makes the existential determinant
certificate measurable; a chosen selector is used only fibrewise.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

local notation "adaptiveMinorSingularLower" =>
  frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_lower_of_det_trace

/-- Some injective selected reference-cosine five-row minor has the stated
literal Gram-determinant floor. -/
def frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
    {n r M : ℕ} (x y delta : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  {e | ∃ s : Fin 5 → Fin n, Function.Injective s ∧
    delta ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det}

/-- The adaptive determinant event is a finite union of fixed-minor events,
and is therefore measurable. -/
theorem measurableSet_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
    {n r M : ℕ} (x y delta : ℝ) :
    MeasurableSet
      (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y delta) := by
  let minors : {s : Fin 5 → Fin n // Function.Injective s} →
      Set (NonAmplitudeEnvironment n r) := fun s ↦
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent
      (n := n) (r := r) (M := M) x y delta s.1
  have hset :
      frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
          (n := n) (r := r) (M := M) x y delta = ⋃ s, minors s := by
    ext e
    simp only [frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent,
      minors, frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent,
      Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs, hdet⟩
      exact ⟨⟨s, hs⟩, hdet⟩
    · rintro ⟨s, hdet⟩
      exact ⟨s.1, s.2, hdet⟩
  rw [hset]
  exact MeasurableSet.iUnion fun s ↦
    measurableSet_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent
      x y delta s.1

/-- Any injective fixed selected minor witnessing the determinant floor also
witnesses the adaptive event. -/
theorem frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent_subset_adaptive
    {n r M : ℕ} (x y delta : ℝ) (s : Fin 5 → Fin n) (hs : Function.Injective s) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent
        (n := n) (r := r) (M := M) x y delta s ⊆
      frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
        (n := n) (r := r) (M := M) x y delta := by
  intro e he
  exact ⟨s, hs, he⟩

/-- The adaptive determinant failure is no more likely than the failure of
any one injective fixed selected minor. -/
theorem measure_adaptiveFiveRowMinorDetEvent_compl_le_of_fixedMinor
    {n r M : ℕ} (x y delta : ℝ) (s : Fin 5 → Fin n) (hs : Function.Injective s)
    (μ : Measure (NonAmplitudeEnvironment n r)) :
    μ (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
      (n := n) (r := r) (M := M) x y delta)ᶜ ≤
      μ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent
        (n := n) (r := r) (M := M) x y delta s)ᶜ := by
  apply measure_mono
  exact compl_subset_compl.mpr
    (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGramDetEvent_subset_adaptive
      (n := n) (r := r) (M := M) x y delta s hs)

/-- The event on which the compactified section has its exact unit envelope
and an adaptive determinant minor is available. -/
def frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorFrequencyEvent
    {n r M : ℕ} (x y delta : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r ∩
    frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
      (n := n) (r := r) (M := M) x y delta

/-- The adaptive frequency-and-determinant event is measurable. -/
theorem
    measurableSet_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorFrequencyEvent
    {n r M : ℕ} (x y delta : ℝ) :
    MeasurableSet
      (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorFrequencyEvent
        (n := n) (r := r) (M := M) x y delta) := by
  exact (measurableSet_nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r).inter
    (measurableSet_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
      x y delta)

/-- A total selector for an adaptive minor.  Outside its event the value is
irrelevant; on the event, the chosen selector satisfies the determinant
certificate below. -/
noncomputable def frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection
    {n r M : ℕ} (hn : n ≠ 0) (x y delta : ℝ) (e : NonAmplitudeEnvironment n r) :
    Fin 5 → Fin n :=
  if h : ∃ s : Fin 5 → Fin n, Function.Injective s ∧
      delta ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det then
    Classical.choose h
  else
    fun _ ↦ ⟨0, Nat.pos_of_ne_zero hn⟩

/-- On the adaptive event, the total selector is injective and carries its
literal determinant floor. -/
theorem frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection_spec
    {n r M : ℕ} (hn : n ≠ 0) (x y delta : ℝ) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
      (n := n) (r := r) (M := M) x y delta) :
    Function.Injective
        (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection
          (n := n) (r := r) (M := M) hn x y delta e) ∧
      delta ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection
          (n := n) (r := r) (M := M) hn x y delta e)).det := by
  change ∃ s : Fin 5 → Fin n, Function.Injective s ∧
    delta ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s).det at he
  rw [frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection, dite_eq_left he]
  exact Classical.choose_spec he

/-- The measurable adaptive-minor event supplies a global compactified
coefficient-energy lower tail.  Its only environmental charge is the
complement of the literal adaptive determinant event; the unit-frequency
complement has zero initialization probability. -/
theorem
    measure_compactifiedChordConditionalCoefficientEnergy_le_of_adaptiveFiveRowMinor
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    {covarianceRadius biasCap envelopeRadius q delta sigma u : ℝ}
    (hdelta : 0 < delta) (hcovarianceRadius : 0 < covarianceRadius)
    (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ e ∈
      frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorFrequencyEvent
        (n := n) (r := r) (M := M) x y delta,
      |outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤
        biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsigmaSq : sigma ^ 2 ≤ delta / (5 / (n : ℝ)) ^ 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)
          (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
            (n := n) (r := r) (M := M) x y delta)ᶜ +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  let F := nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r
  let A := frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorDetEvent
    (n := n) (r := r) (M := M) x y delta
  let E := frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorFrequencyEvent
    (n := n) (r := r) (M := M) x y delta
  let P : NonAmplitudeEnvironment n r → Matrix (Fin 5) (Fin n) ℝ := fun e ↦
    frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix
      (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection
        (n := n) (r := r) (M := M) hn x y delta e)
  have hE : MeasurableSet E := by
    exact
      measurableSet_frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorFrequencyEvent
        x y delta
  have htail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r) Eᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r) Aᶜ := by
    have hsubset : Eᶜ ⊆ Fᶜ ∪ Aᶜ := by
      intro e he
      change e ∉ F ∩ A at he
      by_cases hf : e ∈ F
      · exact Or.inr fun ha ↦ he ⟨hf, ha⟩
      · exact Or.inl hf
    calc
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r) Eᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r) (Fᶜ ∪ Aᶜ) :=
        measure_mono hsubset
      _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r) Fᶜ +
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r) Aᶜ := measure_union_le _ _
      _ = (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r) Aᶜ := by
        rw [show F = nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r by rfl,
          measure_map_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_compl_eq_zero, zero_add]
  have henergy :=
    measure_compactifiedChordConditionalCoefficientEnergy_le_of_rowCombination_frequencyUnit_on
      (m := 5) (M := M) hn target x y E hE (fun e he ↦ by
        change e ∈ F ∩ A at he
        exact he.1) P hcovarianceRadius hbiasCap
      (fun e he a ↦ by
        change e ∈ F ∩ A at he
        exact frozenHiddenTaylorConditionalReferenceCosineFiveRowSelection_rowContraction
          _ (frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection_spec
            hn x y delta e he.2).1 a)
      (fun e he ↦ by
        change e ∈ F ∩ A at he
        exact hbias e (by change e ∈ E; exact he)) henvelopeRadius hu hsigma hbudget
      (fun e he ↦ by
        change e ∈ F ∩ A at he
        let s := frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection
          (n := n) (r := r) (M := M) hn x y delta e
        have hs := frozenHiddenTaylorConditionalReferenceCosineAdaptiveFiveRowMinorSelection_spec
          hn x y delta e he.2
        have htrace :=
          trace_referenceCosineFiveRowMinorGram_compactifiedChordSection_le_five_div
            (M := M) hn e x y s he.1
        have htraceCap : 0 < 5 / (n : ℝ) := by
          exact div_pos (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hn)
        change sigma ≤ LinearMap.singularValues
          ((Real.sqrt (1 / 3 : ℝ) •
            (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
              (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
                (n := n) (r := r) (M := M) e
                (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s))).comp
                (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e
                  (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
                  (continuous_nonAmplitudeEnvironmentCompactifiedChordSection
                    n r x y e))).toLinearMap)
            4
        rw [← frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_eq_exact]
        exact adaptiveMinorSingularLower e _ _ s hdelta hs.2 htrace htraceCap hsigma hsigmaSq)
  exact henergy.trans (add_le_add_left htail _)

end

end MMNNTrain
