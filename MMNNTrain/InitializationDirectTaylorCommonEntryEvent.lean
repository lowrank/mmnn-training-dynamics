import MMNNTrain.InitializationFullEntryGaussianBudgetCalibration
import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEvent
import MMNNTrain.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure

/-!
The full-sample common event for the direct-Taylor initialization tail.

The direct-Taylor environment event is naturally stated on the exposed
non-outer-feature coordinates.  This module pulls it back to the original
initialization space and combines it with the finite full-entry event, so
later determinant and first-kick arguments can use one measurable event and
one failure ledger.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The full initialization event retaining both ordinary entry bounds and
the common direct-Taylor environment bounds. -/
def initializationDirectTaylorCommonEntryEvent
    (n r : ℕ) (B A W H : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  fullEntryEvent n r B A W H ∩
    (outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
      outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H

/-- The finite environment-coordinate Gaussian failure budget used by the
direct-Taylor common event. -/
def initializationDirectTaylorEnvironmentFailureBudget (n r : ℕ) (H : ℝ) : ℝ :=
  2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
    (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
    (∑ _i : Fin r, ∑ _j : Fin n,
      2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))))

/-- The full-sample common direct-Taylor event is measurable. -/
theorem measurableSet_initializationDirectTaylorCommonEntryEvent
    (n r : ℕ) (B A W H : ℝ) :
    MeasurableSet (initializationDirectTaylorCommonEntryEvent n r B A W H) := by
  have htuple : Measurable (outerFeatureMatrixEnvironmentTuple n r) := by
    unfold outerFeatureMatrixEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦
      measurable_pi_apply (j : InitializationCoordinate n r)
  exact (measurableSet_fullEntryEvent n r B A W H).inter
    ((measurableSet_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H).preimage
      htuple)

/-- The common event's failure is contained in the union of full-entry and
environment failures. -/
theorem initializationDirectTaylorCommonEntryEvent_compl_subset_failure_union
    (n r : ℕ) (B A W H : ℝ) :
    (initializationDirectTaylorCommonEntryEvent n r B A W H)ᶜ ⊆
      (fullEntryEvent n r B A W H)ᶜ ∪
        (outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
          (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ := by
  intro z hz
  simp only [initializationDirectTaylorCommonEntryEvent, mem_compl_iff,
    mem_inter_iff, mem_preimage, not_and_or] at hz
  exact hz

/-- The common event has one explicit real failure budget: ordinary finite
entry failures plus the exposed-environment direct-Taylor failures. -/
theorem measureReal_initializationDirectTaylorCommonEntryEvent_compl_le
    (n r : ℕ) {B A W H : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationDirectTaylorCommonEntryEvent n r B A W H)ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H +
        initializationDirectTaylorEnvironmentFailureBudget n r H := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hfull : μ.real (fullEntryEvent n r B A W H)ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H := by
    have hgood := initialization_fullEntry_measure_lower_bound_calibrated
      n r hB hA hW hH
    have hsum : μ.real (fullEntryEvent n r B A W H) +
        μ.real (fullEntryEvent n r B A W H)ᶜ = 1 :=
      probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B A W H)
    change 1 - fullEntryGaussianFailureBudget n r B A W H ≤
      μ.real (fullEntryEvent n r B A W H) at hgood
    dsimp only [μ] at hsum ⊢
    linarith
  have htuple : Measurable (outerFeatureMatrixEnvironmentTuple n r) := by
    unfold outerFeatureMatrixEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦
      measurable_pi_apply (j : InitializationCoordinate n r)
  have henv : μ.real
      ((outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
        (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ) ≤
      initializationDirectTaylorEnvironmentFailureBudget n r H := by
    rw [← map_measureReal_apply]
    · simpa only [initializationDirectTaylorEnvironmentFailureBudget] using
        (measureReal_map_outerFeatureMatrixEnvironmentTuple_environmentGoodEvent_compl_le hH)
    · exact htuple
    · exact (measurableSet_outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H).compl
  change μ.real (initializationDirectTaylorCommonEntryEvent n r B A W H)ᶜ ≤ _
  calc
    μ.real (initializationDirectTaylorCommonEntryEvent n r B A W H)ᶜ ≤
        μ.real ((fullEntryEvent n r B A W H)ᶜ ∪
          (outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
            (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ) :=
      measureReal_mono
        (initializationDirectTaylorCommonEntryEvent_compl_subset_failure_union n r B A W H)
        (measure_ne_top _ _)
    _ ≤ μ.real (fullEntryEvent n r B A W H)ᶜ +
        μ.real ((outerFeatureMatrixEnvironmentTuple n r) ⁻¹'
          (outerFeatureMatrixFiberDirectTaylorEnvironmentGoodEvent n r H)ᶜ) :=
      measureReal_union_le _ _
    _ ≤ fullEntryGaussianFailureBudget n r B A W H +
        initializationDirectTaylorEnvironmentFailureBudget n r H :=
      add_le_add hfull henv

end

end MMNNTrain
