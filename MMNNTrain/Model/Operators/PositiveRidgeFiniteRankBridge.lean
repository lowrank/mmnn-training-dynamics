import MMNNTrain.Model.Operators.PositiveRidgeLowFilter
import MMNNTrain.Initialization.EntryKick.Output.InitializationActualPostKickStrictSplitBridge
import MMNNTrain.Model.Operators.FiniteRankCovarianceRidgeEnergy

/-!
The finite-source realization of the rational positive-ridge low filter.

For a finite Euclidean source map, the generic positive-ridge resolvent is
the existing finite-rank covariance resolvent.  This identifies the rational
low-filter and its high-pass coercivity with the finite-source covariances
used by the strict-reference construction.  The file is deterministic
operator algebra; it supplies no covariance comparison, target parametrix,
or probability estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The generic positive-ridge shift of a finite-source covariance is exactly
the existing finite-rank covariance shift. -/
theorem positiveRidgeShift_finiteSourceFeatureCovariance_eq_finiteRankCovarianceShift
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure) (mu : ℝ) :
    positiveRidgeShift (finiteSourceFeatureCovariance T) mu =
      finiteRankCovarianceShift T mu :=
  rfl

/-- The generic positive-ridge resolvent of a finite-source covariance equals
the existing finite-rank covariance resolvent.  The positivity proof is an
arbitrary proof of the same proposition, so no proof-specific resolvent is
introduced. -/
theorem positiveRidgeResolvent_finiteSourceFeatureCovariance_eq_finiteRankCovarianceResolvent
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    (hpositive : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      0 ≤ inner ℝ (finiteSourceFeatureCovariance T f) f)
    {mu : ℝ} (hmu : 0 < mu) :
    positiveRidgeResolvent (finiteSourceFeatureCovariance T) hpositive hmu =
      finiteRankCovarianceResolvent T mu hmu := by
  have hright : finiteRankCovarianceShift T mu *
      positiveRidgeResolvent (finiteSourceFeatureCovariance T) hpositive hmu = 1 := by
    rw [← positiveRidgeShift_finiteSourceFeatureCovariance_eq_finiteRankCovarianceShift]
    exact positiveRidgeShift_mul_resolvent (finiteSourceFeatureCovariance T) hpositive hmu
  have hleft : finiteRankCovarianceResolvent T mu hmu *
      finiteRankCovarianceShift T mu = 1 :=
    finiteRankCovarianceResolvent_mul_shift T hmu
  calc
    positiveRidgeResolvent (finiteSourceFeatureCovariance T) hpositive hmu =
        1 * positiveRidgeResolvent (finiteSourceFeatureCovariance T) hpositive hmu :=
      (one_mul _).symm
    _ = (finiteRankCovarianceResolvent T mu hmu * finiteRankCovarianceShift T mu) *
        positiveRidgeResolvent (finiteSourceFeatureCovariance T) hpositive hmu := by
          rw [hleft]
    _ = finiteRankCovarianceResolvent T mu hmu *
        (finiteRankCovarianceShift T mu *
          positiveRidgeResolvent (finiteSourceFeatureCovariance T) hpositive hmu) := by
          rw [mul_assoc]
    _ = finiteRankCovarianceResolvent T mu hmu := by rw [hright, mul_one]

/-- A finite-source covariance has nonnegative quadratic form. -/
theorem finiteSourceFeatureCovariance_quadratic_nonneg
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    0 ≤ inner ℝ (finiteSourceFeatureCovariance T f) f := by
  change 0 ≤ inner ℝ (T (ContinuousLinearMap.adjoint T f)) f
  rw [← ContinuousLinearMap.adjoint_inner_right T (ContinuousLinearMap.adjoint T f) f,
    real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- The exact rational low filter for a finite-source covariance. -/
noncomputable def finiteRankCovarianceRidgeLowFilter
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {mu : ℝ} (hmu : 0 < mu) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  mu • finiteRankCovarianceResolvent T mu hmu

/-- The finite-rank rational low filter is the generic positive-ridge filter
applied to the finite-source covariance. -/
theorem finiteRankCovarianceRidgeLowFilter_eq_positiveRidgeLowFilter
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    (hpositive : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      0 ≤ inner ℝ (finiteSourceFeatureCovariance T f) f)
    {mu : ℝ} (hmu : 0 < mu) :
    finiteRankCovarianceRidgeLowFilter T hmu =
      positiveRidgeLowFilter (finiteSourceFeatureCovariance T) hpositive hmu := by
  unfold finiteRankCovarianceRidgeLowFilter positiveRidgeLowFilter
  rw [positiveRidgeResolvent_finiteSourceFeatureCovariance_eq_finiteRankCovarianceResolvent]

/-- The finite-rank rational low-filter norm is bounded by the finite-rank
covariance ridge quadratic form. -/
theorem sq_norm_finiteRankCovarianceRidgeLowFilter_le_resolvent_quadratic
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {mu : ℝ} (hmu : 0 < mu) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖finiteRankCovarianceRidgeLowFilter T hmu f‖ ^ 2 ≤
      mu * inner ℝ (finiteRankCovarianceResolvent T mu hmu f) f := by
  have hpositive : ∀ g : Lp ℝ 2 normalizedIntervalMeasure,
      0 ≤ inner ℝ (finiteSourceFeatureCovariance T g) g :=
    finiteSourceFeatureCovariance_quadratic_nonneg T
  calc
    ‖finiteRankCovarianceRidgeLowFilter T hmu f‖ ^ 2 =
        ‖positiveRidgeLowFilter (finiteSourceFeatureCovariance T) hpositive hmu f‖ ^ 2 := by
      rw [finiteRankCovarianceRidgeLowFilter_eq_positiveRidgeLowFilter T hpositive hmu]
    _ ≤ mu * inner ℝ
        (positiveRidgeResolvent (finiteSourceFeatureCovariance T) hpositive hmu f) f :=
      sq_norm_positiveRidgeLowFilter_le_resolvent_quadratic
        (finiteSourceFeatureCovariance T) hpositive hmu f
    _ = mu * inner ℝ (finiteRankCovarianceResolvent T mu hmu f) f := by
      rw [positiveRidgeResolvent_finiteSourceFeatureCovariance_eq_finiteRankCovarianceResolvent]

/-- The complement of the finite-rank rational low filter has covariance
energy at the ridge scale. -/
theorem finiteRankCovarianceRidgeLowFilter_complement_coercive
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {mu : ℝ} (hmu : 0 < mu) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    mu * ‖f - finiteRankCovarianceRidgeLowFilter T hmu f‖ ^ 2 ≤
      inner ℝ (finiteSourceFeatureCovariance T f) f := by
  have hpositive : ∀ g : Lp ℝ 2 normalizedIntervalMeasure,
      0 ≤ inner ℝ (finiteSourceFeatureCovariance T g) g :=
    finiteSourceFeatureCovariance_quadratic_nonneg T
  have hself : IsSelfAdjoint (finiteSourceFeatureCovariance T) := by
    change IsSelfAdjoint (T.comp (ContinuousLinearMap.adjoint T))
    exact (ContinuousLinearMap.isPositive_self_comp_adjoint T).isSelfAdjoint
  calc
    mu * ‖f - finiteRankCovarianceRidgeLowFilter T hmu f‖ ^ 2 =
        mu * ‖f - positiveRidgeLowFilter
          (finiteSourceFeatureCovariance T) hpositive hmu f‖ ^ 2 := by
      rw [finiteRankCovarianceRidgeLowFilter_eq_positiveRidgeLowFilter T hpositive hmu]
    _ ≤ inner ℝ (finiteSourceFeatureCovariance T f) f :=
      positiveRidgeLowFilter_complement_coercive
        (finiteSourceFeatureCovariance T) hself hpositive hmu f

end

end MMNNTrain
