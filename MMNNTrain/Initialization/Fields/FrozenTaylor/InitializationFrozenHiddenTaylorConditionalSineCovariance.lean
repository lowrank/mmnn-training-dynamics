import MMNNTrain.Scaffold.LinearAlgebra.FiniteRankL2Energy
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualSectionAffine
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceChernoffEnergy

/-!
The literal unweighted frozen sine and cosine covariances.

The residual affine map already supplies sine rows after multiplication by a
test section.  Setting that section equal to one gives the finite-rank sine
covariance; the matching unweighted cosine covariance removes the output
amplitude variance factor from the existing reference covariance.  These are
the covariances of the current frozen-Taylor features; they do not identify
the manuscript's compressed surrogate covariances, prove a factorization, or
supply a spectral margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The normalized `L²` representative of one unweighted frozen sine row. -/
def frozenHiddenTaylorConditionalSineFeatureL2 (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (k : Fin n) : Lp ℝ 2 normalizedIntervalMeasure :=
  frozenHiddenTaylorConditionalSineSectionL2 n r M e (fun _ ↦ 1) continuous_const k

/-- The unweighted sine-row representative agrees a.e. with the frozen sine feature. -/
theorem frozenHiddenTaylorConditionalSineFeatureL2_coeFn_ae
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    frozenHiddenTaylorConditionalSineFeatureL2 n r M e k =ᵐ[normalizedIntervalMeasure]
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k := by
  change frozenHiddenTaylorConditionalSineSectionL2 n r M e (fun _ ↦ 1) continuous_const k =ᵐ[
      normalizedIntervalMeasure]
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k
  convert frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e
      (fun _ ↦ 1) continuous_const k using 1
  funext x
  simp [frozenHiddenTaylorConditionalSineSection]

/-- Every unweighted frozen sine row has normalized-source `L²` norm at most one. -/
theorem frozenHiddenTaylorConditionalSineFeatureL2_norm_le_one
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    ‖frozenHiddenTaylorConditionalSineFeatureL2 n r M e k‖ ≤ 1 := by
  simpa only [frozenHiddenTaylorConditionalSineFeatureL2] using
    frozenHiddenTaylorConditionalSineSectionL2_norm_le_of_bound n r M e (fun _ ↦ 1)
      continuous_const (by norm_num) (by intro x hx; norm_num) k

/-- The unweighted empirical covariance of the frozen cosine rows. -/
def frozenHiddenTaylorConditionalCosineCovariance (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (n : ℝ)⁻¹ • finiteRankL2EnergyOperator normalizedIntervalMeasure
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))

/-- The existing cosine reference covariance is one third of the unweighted
literal cosine covariance. -/
theorem frozenHiddenTaylorConditionalReferenceCosineCovariance_eq_third_smul
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e =
      (1 / 3 : ℝ) • frozenHiddenTaylorConditionalCosineCovariance n r M e := by
  rfl

/-- The literal unweighted frozen cosine covariance is a positive contraction.
This is the deterministic norm input for the covariance square-root step. -/
theorem norm_frozenHiddenTaylorConditionalCosineCovariance_le_one {n : ℕ} (hn : n ≠ 0)
    (r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ ≤ 1 := by
  unfold frozenHiddenTaylorConditionalCosineCovariance
  apply norm_normalized_finiteRankL2EnergyOperator_le_one hn
  intro k
  exact frozenCosineFeatureL2_norm_le_one n r M
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k

/-- The literal unweighted frozen cosine covariance is self-adjoint. -/
theorem isSelfAdjoint_frozenHiddenTaylorConditionalCosineCovariance
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    IsSelfAdjoint (frozenHiddenTaylorConditionalCosineCovariance n r M e) := by
  exact isSelfAdjoint_normalized_finiteRankL2EnergyOperator normalizedIntervalMeasure _

/-- The unweighted cosine covariance has its literal empirical Gram quadratic form. -/
theorem inner_frozenHiddenTaylorConditionalCosineCovariance_apply
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (frozenHiddenTaylorConditionalCosineCovariance n r M e f) f =
      (n : ℝ)⁻¹ * ∑ k,
        (inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k) f) ^ 2 :=
    by
  unfold frozenHiddenTaylorConditionalCosineCovariance
  rw [smul_apply, inner_smul_left, inner_finiteRankL2EnergyOperator_apply]
  simp only [starRingEnd_apply, star_trivial]

/-- The literal frozen cosine covariance has its empirical bilinear Gram
formula. -/
theorem inner_frozenHiddenTaylorConditionalCosineCovariance_apply_bilinear
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (frozenHiddenTaylorConditionalCosineCovariance n r M e f) g =
      (n : ℝ)⁻¹ * ∑ k,
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k) f *
          inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
              (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
              (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k) g := by
  unfold frozenHiddenTaylorConditionalCosineCovariance
  rw [smul_apply, inner_smul_left, inner_finiteRankL2EnergyOperator_apply_bilinear]
  simp only [starRingEnd_apply, star_trivial]

/-- The real polarization formula for the literal frozen cosine covariance. -/
theorem inner_frozenHiddenTaylorConditionalCosineCovariance_apply_polarization
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (frozenHiddenTaylorConditionalCosineCovariance n r M e f) g =
      (inner ℝ (frozenHiddenTaylorConditionalCosineCovariance n r M e (f + g)) (f + g) -
        inner ℝ (frozenHiddenTaylorConditionalCosineCovariance n r M e (f - g)) (f - g)) / 4 := by
  unfold frozenHiddenTaylorConditionalCosineCovariance
  simp only [smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]
  rw [inner_finiteRankL2EnergyOperator_apply_polarization]
  ring

/-- The literal frozen cosine covariance is positive semidefinite. -/
theorem frozenHiddenTaylorConditionalCosineCovariance_quadratic_nonneg
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    0 ≤ inner ℝ (frozenHiddenTaylorConditionalCosineCovariance n r M e f) f := by
  rw [inner_frozenHiddenTaylorConditionalCosineCovariance_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The empirical covariance of the unweighted frozen sine rows. -/
def frozenHiddenTaylorConditionalSineCovariance (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (n : ℝ)⁻¹ • finiteRankL2EnergyOperator normalizedIntervalMeasure
    (frozenHiddenTaylorConditionalSineFeatureL2 n r M e)

/-- The literal unweighted frozen sine covariance is a positive contraction.
Together with the cosine analogue, this supplies the norm hypotheses used by
the manuscript's covariance square-root comparison. -/
theorem norm_frozenHiddenTaylorConditionalSineCovariance_le_one {n : ℕ} (hn : n ≠ 0)
    (r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    ‖frozenHiddenTaylorConditionalSineCovariance n r M e‖ ≤ 1 := by
  unfold frozenHiddenTaylorConditionalSineCovariance
  apply norm_normalized_finiteRankL2EnergyOperator_le_one hn
  exact frozenHiddenTaylorConditionalSineFeatureL2_norm_le_one n r M e

/-- The literal unweighted frozen sine covariance is self-adjoint. -/
theorem isSelfAdjoint_frozenHiddenTaylorConditionalSineCovariance
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    IsSelfAdjoint (frozenHiddenTaylorConditionalSineCovariance n r M e) := by
  exact isSelfAdjoint_normalized_finiteRankL2EnergyOperator normalizedIntervalMeasure _

/-- The sine covariance has its literal empirical Gram quadratic form. -/
theorem inner_frozenHiddenTaylorConditionalSineCovariance_apply
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (frozenHiddenTaylorConditionalSineCovariance n r M e f) f =
      (n : ℝ)⁻¹ * ∑ k,
        (inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k) f) ^ 2 := by
  unfold frozenHiddenTaylorConditionalSineCovariance
  rw [smul_apply, inner_smul_left, inner_finiteRankL2EnergyOperator_apply]
  simp only [starRingEnd_apply, star_trivial]

/-- The literal frozen sine covariance has its empirical bilinear Gram
formula. -/
theorem inner_frozenHiddenTaylorConditionalSineCovariance_apply_bilinear
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (frozenHiddenTaylorConditionalSineCovariance n r M e f) g =
      (n : ℝ)⁻¹ * ∑ k,
        inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k) f *
          inner ℝ (frozenHiddenTaylorConditionalSineFeatureL2 n r M e k) g := by
  unfold frozenHiddenTaylorConditionalSineCovariance
  rw [smul_apply, inner_smul_left, inner_finiteRankL2EnergyOperator_apply_bilinear]
  simp only [starRingEnd_apply, star_trivial]

/-- Real polarization reduces every frozen sine covariance bilinear entry to
its two quadratic directions. -/
theorem inner_frozenHiddenTaylorConditionalSineCovariance_apply_polarization
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (frozenHiddenTaylorConditionalSineCovariance n r M e f) g =
      (inner ℝ (frozenHiddenTaylorConditionalSineCovariance n r M e (f + g)) (f + g) -
        inner ℝ (frozenHiddenTaylorConditionalSineCovariance n r M e (f - g)) (f - g)) / 4 := by
  unfold frozenHiddenTaylorConditionalSineCovariance
  simp only [smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]
  rw [inner_finiteRankL2EnergyOperator_apply_polarization]
  ring

/-- The literal frozen sine covariance is positive semidefinite. -/
theorem frozenHiddenTaylorConditionalSineCovariance_quadratic_nonneg
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    0 ≤ inner ℝ (frozenHiddenTaylorConditionalSineCovariance n r M e f) f := by
  rw [inner_frozenHiddenTaylorConditionalSineCovariance_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end

end MMNNTrain
