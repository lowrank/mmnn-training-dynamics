import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetFiniteSum

/-!
An economical quantile calibration for the finite full-entry Gaussian union
bound.

All charged trainable coordinates use one threshold and all outer coordinates
use another.  Every scalar tail receives the same share of the requested
failure budget.  This is a finite union-bound calculation only: it neither
selects the manuscript rank/degree schedules nor supplies a trajectory bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The number of scalar Gaussian tails charged by the full-entry event. -/
def fullEntryGaussianCoordinateCount (n r : ℕ) : ℕ :=
  2 + n + n * r + r + r * n

/-- The common trainable-coordinate quantile for the full-entry failure budget. -/
noncomputable def fullEntryGaussianTrainableThreshold (n r : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * (trainableVariance n : ℝ) *
    Real.log (2 * (fullEntryGaussianCoordinateCount n r : ℝ) / δ))

/-- The common outer-coordinate quantile for the full-entry failure budget. -/
noncomputable def fullEntryGaussianOuterThreshold (n r : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * (outerWeightVariance r : ℝ) *
    Real.log (2 * (fullEntryGaussianCoordinateCount n r : ℝ) / δ))

private theorem fullEntryGaussianCoordinateCount_pos (n r : ℕ) :
    0 < (fullEntryGaussianCoordinateCount n r : ℝ) := by
  unfold fullEntryGaussianCoordinateCount
  positivity

theorem gaussian_tail_at_shared_quantile
    {variance count δ : ℝ} (hvariance : 0 < variance) (hcount : 0 < count)
    (hδ : 0 < δ) (hbudget : δ ≤ 2 * count) :
    2 * Real.exp
        (-(Real.sqrt (2 * variance * Real.log (2 * count / δ))) ^ 2 / (2 * variance)) =
      δ / count := by
  have hratio : 0 < 2 * count / δ := by positivity
  have hratioOne : 1 ≤ 2 * count / δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [one_mul] using hbudget
  have hlog : 0 ≤ Real.log (2 * count / δ) := Real.log_nonneg hratioOne
  have hrad : 0 ≤ 2 * variance * Real.log (2 * count / δ) := by positivity
  have hexponent :
      -(Real.sqrt (2 * variance * Real.log (2 * count / δ))) ^ 2 / (2 * variance) =
        -Real.log (2 * count / δ) := by
    rw [Real.sq_sqrt hrad]
    field_simp [hvariance.ne']
  rw [hexponent, Real.exp_neg, Real.exp_log hratio]
  field_simp [hcount.ne', hδ.ne']

/-- Every trainable-coordinate tail at the shared quantile consumes exactly
one equal share of the displayed finite full-entry failure budget. -/
theorem fullEntryGaussian_trainableTail_eq_sharedBudget
    (n r : ℕ) (hn : n ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hbudget : δ ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ)) :
    2 * Real.exp
        (-fullEntryGaussianTrainableThreshold n r δ ^ 2 /
          (2 * (trainableVariance n : ℝ))) =
      δ / (fullEntryGaussianCoordinateCount n r : ℝ) := by
  apply gaussian_tail_at_shared_quantile
  · rw [trainableVariance_coe]
    positivity
  · exact fullEntryGaussianCoordinateCount_pos n r
  · exact hδ
  · exact hbudget

/-- Every outer-coordinate tail at the shared quantile consumes exactly one
equal share of the displayed finite full-entry failure budget. -/
theorem fullEntryGaussian_outerTail_eq_sharedBudget
    (n r : ℕ) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hbudget : δ ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ)) :
    2 * Real.exp
        (-fullEntryGaussianOuterThreshold n r δ ^ 2 /
          (2 * (outerWeightVariance r : ℝ))) =
      δ / (fullEntryGaussianCoordinateCount n r : ℝ) := by
  apply gaussian_tail_at_shared_quantile
  · rw [outerWeightVariance_coe]
    positivity
  · exact fullEntryGaussianCoordinateCount_pos n r
  · exact hδ
  · exact hbudget

/-- The explicit shared quantiles make the complete finite full-entry
Gaussian failure budget at most `δ`. -/
theorem fullEntryGaussianFailureBudget_le_sharedQuantile
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hbudget : δ ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ)) :
    fullEntryGaussianFailureBudget n r
      (fullEntryGaussianTrainableThreshold n r δ)
      (fullEntryGaussianTrainableThreshold n r δ)
      (fullEntryGaussianOuterThreshold n r δ)
      (fullEntryGaussianTrainableThreshold n r δ) ≤ δ := by
  have htrain := fullEntryGaussian_trainableTail_eq_sharedBudget n r hn hδ hbudget
  have houter := fullEntryGaussian_outerTail_eq_sharedBudget n r hr hδ hbudget
  calc
    fullEntryGaussianFailureBudget n r
        (fullEntryGaussianTrainableThreshold n r δ)
        (fullEntryGaussianTrainableThreshold n r δ)
        (fullEntryGaussianOuterThreshold n r δ)
        (fullEntryGaussianTrainableThreshold n r δ) ≤
        (fullEntryGaussianCoordinateCount n r : ℝ) *
          (δ / (fullEntryGaussianCoordinateCount n r : ℝ)) :=
      fullEntryGaussianFailureBudget_le_common_coordinate_tail n r
        (fullEntryGaussianTrainableThreshold n r δ)
        (fullEntryGaussianTrainableThreshold n r δ)
        (fullEntryGaussianOuterThreshold n r δ)
        (fullEntryGaussianTrainableThreshold n r δ)
        (δ / (fullEntryGaussianCoordinateCount n r : ℝ))
        htrain.le htrain.le houter.le htrain.le
    _ = δ := by
      field_simp [ne_of_gt (fullEntryGaussianCoordinateCount_pos n r)]

/-- The finite full-entry event has failure at most the requested shared
quantile budget. -/
theorem initialization_fullEntry_measure_lower_sharedQuantile
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hbudget : δ ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ)) :
    1 - δ ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r
          (fullEntryGaussianTrainableThreshold n r δ)
          (fullEntryGaussianTrainableThreshold n r δ)
          (fullEntryGaussianOuterThreshold n r δ)
          (fullEntryGaussianTrainableThreshold n r δ)) := by
  have hnonnegTrainable : 0 ≤ fullEntryGaussianTrainableThreshold n r δ :=
    Real.sqrt_nonneg _
  have hnonnegOuter : 0 ≤ fullEntryGaussianOuterThreshold n r δ := Real.sqrt_nonneg _
  have hfull := initialization_fullEntry_measure_lower_bound_calibrated n r
    hnonnegTrainable hnonnegTrainable hnonnegOuter hnonnegTrainable
  have hfailure := fullEntryGaussianFailureBudget_le_sharedQuantile n r hn hr hδ hbudget
  exact (sub_le_sub_left hfailure 1).trans hfull

end

end MMNNTrain
