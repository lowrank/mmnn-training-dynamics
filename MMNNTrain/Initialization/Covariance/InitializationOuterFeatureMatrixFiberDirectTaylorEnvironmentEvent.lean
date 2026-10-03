import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixReassembly

/-!
The measurable common-environment event for the direct-Taylor fiber tail.

It contains only non-outer-feature conditions: unit inner-frequency support
and the established remaining-trainable coordinate cap.  Thus it can be used
with the complete outer-row conditional law.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Set every outer phase and outer-weight row to zero, retaining exactly the
common non-outer-feature environment. -/
def outerFeatureMatrixEnvironmentRepresentative (n r : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    InitializationCoordinate n r → ℝ :=
  outerFeatureMatrixReassembly n r e (fun _ ↦ (0, fun _ ↦ 0))

/-- The direct-Taylor environment event: unit inner frequencies and no
remaining trainable coordinate at or above `H`. -/
def outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent (n r : ℕ) (H : ℝ) :
    Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  (outerFeatureMatrixEnvironmentRepresentative n r) ⁻¹'
    (allInnerFrequencyUnitEvent n r ∩ (remainingTrainableAbsTailEvent n r H)ᶜ)

/-- The canonical representative of the common environment is measurable. -/
theorem measurable_outerFeatureMatrixEnvironmentRepresentative (n r : ℕ) :
    Measurable (outerFeatureMatrixEnvironmentRepresentative n r) := by
  unfold outerFeatureMatrixEnvironmentRepresentative
  have hrows : Measurable (fun _ :
      (Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ ↦
      (fun _ : Fin n ↦ ((0 : ℝ), fun _ : Fin r ↦ (0 : ℝ)))) := measurable_const
  exact (measurable_outerFeatureMatrixReassembly n r).comp
    (measurable_id.prodMk hrows)

/-- The simultaneous inner-frequency support event is measurable. -/
theorem measurableSet_allInnerFrequencyUnitEvent (n r : ℕ) :
    MeasurableSet (allInnerFrequencyUnitEvent n r) := by
  unfold allInnerFrequencyUnitEvent
  have hset : {z : InitializationCoordinate n r → ℝ |
      ∀ j : Fin n, |z (.innerFrequency j)| ≤ 1} =
      ⋂ j : Fin n, {z : InitializationCoordinate n r → ℝ |
        |z (.innerFrequency j)| ≤ 1} := by
    ext z
    simp
  rw [hset]
  refine MeasurableSet.iInter fun j : Fin n ↦ ?_
  change MeasurableSet ((fun z : InitializationCoordinate n r → ℝ =>
    ‖z (.innerFrequency j)‖) ⁻¹' Iic 1)
  exact measurableSet_Iic.preimage ((measurable_pi_apply _).norm)

/-- The direct-Taylor common-environment event is Borel. -/
theorem measurableSet_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent
    (n r : ℕ) (H : ℝ) :
    MeasurableSet (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H) := by
  unfold outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent
  exact (measurableSet_allInnerFrequencyUnitEvent n r).inter
    (measurableSet_remainingTrainableAbsTailEvent n r H).compl |>.preimage
      (measurable_outerFeatureMatrixEnvironmentRepresentative n r)

/-- For a raw initialization sample, the good environment event is exactly
the corresponding support and remaining-trainable conditions. -/
theorem mem_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent_iff
    {n r : ℕ} (H : ℝ) (z : InitializationCoordinate n r → ℝ) :
    outerFeatureMatrixEnvironmentTuple n r z ∈
      outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H ↔
      z ∈ allInnerFrequencyUnitEvent n r ∩ (remainingTrainableAbsTailEvent n r H)ᶜ := by
  constructor
  · rintro ⟨hfrequency, htrainable⟩
    constructor
    · exact hfrequency
    · intro htail
      apply htrainable
      rcases (mem_remainingTrainableAbsTailEvent_iff n r H z).mp htail with h | h | h
      · exact (mem_remainingTrainableAbsTailEvent_iff n r H
          (outerFeatureMatrixEnvironmentRepresentative n r
            (outerFeatureMatrixEnvironmentTuple n r z))).mpr (Or.inl h)
      · exact (mem_remainingTrainableAbsTailEvent_iff n r H
          (outerFeatureMatrixEnvironmentRepresentative n r
            (outerFeatureMatrixEnvironmentTuple n r z))).mpr (Or.inr (Or.inl h))
      · exact (mem_remainingTrainableAbsTailEvent_iff n r H
          (outerFeatureMatrixEnvironmentRepresentative n r
            (outerFeatureMatrixEnvironmentTuple n r z))).mpr (Or.inr (Or.inr h))
  · rintro ⟨hfrequency, htrainable⟩
    constructor
    · exact hfrequency
    · intro htail
      apply htrainable
      rcases (mem_remainingTrainableAbsTailEvent_iff n r H
        (outerFeatureMatrixEnvironmentRepresentative n r
          (outerFeatureMatrixEnvironmentTuple n r z))).mp htail with h | h | h
      · exact (mem_remainingTrainableAbsTailEvent_iff n r H z).mpr (Or.inl h)
      · exact (mem_remainingTrainableAbsTailEvent_iff n r H z).mpr (Or.inr (Or.inl h))
      · exact (mem_remainingTrainableAbsTailEvent_iff n r H z).mpr (Or.inr (Or.inr h))

/-- Membership in the environment event supplies exactly the two coordinate
bounds consumed by the direct-Taylor fiber tail. -/
theorem mem_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent_bounds
    {n r : ℕ} {H : ℝ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (he : e ∈ outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H) :
    (∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1) ∧
      ∀ a : Fin r, ∀ b : Fin n,
        |e ⟨.hiddenWeight a b, by
          simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
            initializationOuterWeightCoordinates]⟩| ≤ H := by
  rcases he with ⟨hfrequency, htrainable⟩
  constructor
  · exact hfrequency
  · intro a b
    have hnot : ¬ H ≤
        |(outerFeatureMatrixEnvironmentRepresentative n r e) (.hiddenWeight a b)| := by
      intro hbound
      apply htrainable
      exact (mem_remainingTrainableAbsTailEvent_iff n r H
        (outerFeatureMatrixEnvironmentRepresentative n r e)).mpr
        (Or.inr (Or.inr ⟨a, b, hbound⟩))
    change |e ⟨.hiddenWeight a b, by
      simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
        initializationOuterWeightCoordinates]⟩| ≤ H
    exact (lt_of_not_ge hnot).le

/-- The complement of the direct-Taylor common-environment event has the
existing finite remaining-trainable-coordinate Gaussian union charge. -/
theorem measureReal_map_outerFeatureMatrixEnvironmentTuple_environmentGoodEvent_compl_le
    {n r : ℕ} {H : ℝ} (hH : 0 ≤ H) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (outerFeatureMatrixEnvironmentTuple n r)).real
      (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ ≤
      2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
      (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
      (∑ _i : Fin r, ∑ _j : Fin n,
        2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : (InitializationCoordinate n r → ℝ) →
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) := outerFeatureMatrixEnvironmentTuple n r
  let E := outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H
  let S := allInnerFrequencyUnitEvent n r ∩ (remainingTrainableAbsTailEvent n r H)ᶜ
  have hX : Measurable X := by
    dsimp only [X, outerFeatureMatrixEnvironmentTuple]
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hE : MeasurableSet E := by
    dsimp only [E]
    exact measurableSet_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H
  have hpreimage : X ⁻¹' Eᶜ = Sᶜ := by
    ext z
    change X z ∈ Eᶜ ↔ z ∈ Sᶜ
    simp only [Set.mem_compl_iff]
    exact not_congr (mem_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent_iff H z)
  have hae : Sᶜ =ᵐ[μ]
      Set.inter (allInnerFrequencyUnitEvent n r) Sᶜ := by
    filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with z hfrequency
    apply propext
    constructor
    · intro h
      exact ⟨hfrequency, h⟩
    · exact fun h ↦ h.2
  have hsubset : Set.inter (allInnerFrequencyUnitEvent n r) Sᶜ ⊆
      remainingTrainableAbsTailEvent n r H := by
    intro z hz
    by_contra htail
    apply hz.2
    exact ⟨hz.1, htail⟩
  calc
    (μ.map X).real Eᶜ = μ.real (X ⁻¹' Eᶜ) := by
      change (μ.map X Eᶜ).toReal = (μ (X ⁻¹' Eᶜ)).toReal
      rw [Measure.map_apply hX hE.compl]
    _ = μ.real Sᶜ := by rw [hpreimage]
    _ = μ.real (Set.inter (allInnerFrequencyUnitEvent n r) Sᶜ) := measureReal_congr hae
    _ ≤ μ.real (remainingTrainableAbsTailEvent n r H) := measureReal_mono hsubset
    _ ≤ _ := initialization_remainingTrainable_absTail_measure_le n r hH

end

end MMNNTrain
