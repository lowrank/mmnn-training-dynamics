import MMNNTrain.Model.Operators.OuterCovarianceApply
import MMNNTrain.Model.Operators.OuterFeatureL2
import MMNNTrain.Model.Calculus.NetworkBounds

/-!
The elementary upper bound for the normalized output-feature covariance.
This file uses only that sine features have normalized `L²` norm at most one;
it makes no lower spectral, empirical, ridge, or dynamics assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Every outer sine feature has normalized `L²` norm at most one. -/
theorem norm_outerFeatureL2_le_one {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (k : Fin n) :
    ‖outerFeatureL2 fixed parameters k‖ ≤ 1 := by
  rw [outerFeatureL2, Lp.norm_toLp]
  have hbound := eLpNorm_le_of_ae_bound (p := (2 : ENNReal))
    (μ := normalizedIntervalMeasure) (f := outerFeature fixed parameters k)
    (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using abs_outerFeature_le_one fixed parameters k x)
  have hright :
      (normalizedIntervalMeasure Set.univ ^ (2 : ENNReal).toReal⁻¹ *
        ENNReal.ofReal (1 : ℝ)).toReal = 1 := by
    rw [normalizedIntervalMeasure_univ]
    norm_num
  rw [← hright]
  apply (ENNReal.toReal_le_toReal
    (outerFeature_memLpTwo fixed parameters k).eLpNorm_ne_top (by
      rw [normalizedIntervalMeasure_univ]
      simp)).mpr
  exact hbound

/-- At nonzero width, every normalized output-feature covariance has operator
norm at most one.  Unlike the initialization-specific source-map proof, this
uses only the finite bounded-feature expansion and hence applies after an
arbitrary parameter update. -/
theorem opNorm_normalizedOutputFeatureCovariance_le_one
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    ‖normalizedOutputFeatureCovariance fixed parameters‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  have hterm (k : Fin n) :
      |inner ℝ (outerFeatureL2 fixed parameters k) f| *
          ‖outerFeatureL2 fixed parameters k‖ ≤ ‖f‖ := by
    calc
      |inner ℝ (outerFeatureL2 fixed parameters k) f| *
          ‖outerFeatureL2 fixed parameters k‖ ≤
          (‖outerFeatureL2 fixed parameters k‖ * ‖f‖) *
            ‖outerFeatureL2 fixed parameters k‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖outerFeatureL2 fixed parameters k‖ ^ 2 * ‖f‖ := by ring
      _ ≤ 1 ^ 2 * ‖f‖ := by
        apply mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr
            (norm_outerFeatureL2_le_one fixed parameters k))
          (norm_nonneg _)
      _ = ‖f‖ := by ring
  have hsum :
      ‖∑ k, (inner ℝ (outerFeatureL2 fixed parameters k) f) •
          outerFeatureL2 fixed parameters k‖ ≤ ∑ _k : Fin n, ‖f‖ := by
    calc
      ‖∑ k, (inner ℝ (outerFeatureL2 fixed parameters k) f) •
          outerFeatureL2 fixed parameters k‖ ≤
          ∑ k, ‖(inner ℝ (outerFeatureL2 fixed parameters k) f) •
            outerFeatureL2 fixed parameters k‖ := norm_sum_le _ _
      _ = ∑ k, |inner ℝ (outerFeatureL2 fixed parameters k) f| *
          ‖outerFeatureL2 fixed parameters k‖ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _k : Fin n, ‖f‖ := Finset.sum_le_sum fun k _ => hterm k
  rw [normalizedOutputFeatureCovariance_apply_eq_outerFeatureL2, norm_smul,
    Real.norm_eq_abs]
  calc
    |(n : ℝ)⁻¹| * ‖∑ k, (inner ℝ (outerFeatureL2 fixed parameters k) f) •
        outerFeatureL2 fixed parameters k‖ ≤
        |(n : ℝ)⁻¹| * ∑ _k : Fin n, ‖f‖ :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 1 * ‖f‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        abs_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ (n : ℝ)))]
      have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp

/-- The normalized output-feature covariance quadratic form is at most the
ambient normalized `L²` squared norm.  This is only an upper bound. -/
theorem normalizedOutputFeatureCovariance_quadratic_le_norm_sq {n r : ℕ}
    (hn : n ≠ 0) (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (normalizedOutputFeatureCovariance fixed parameters f) f ≤ ‖f‖ ^ 2 := by
  rw [inner_normalizedOutputFeatureCovariance_apply]
  simp_rw [← outerFeatureL2_eq_tangentCoordinateFeatureL2_outputAmplitude fixed parameters]
  have hterm (k : Fin n) :
      (inner ℝ (outerFeatureL2 fixed parameters k) f) ^ 2 ≤ ‖f‖ ^ 2 := by
    calc
      (inner ℝ (outerFeatureL2 fixed parameters k) f) ^ 2 =
          |inner ℝ (outerFeatureL2 fixed parameters k) f| ^ 2 := by simp
      _ ≤ (‖outerFeatureL2 fixed parameters k‖ * ‖f‖) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
          (abs_real_inner_le_norm _ _)
      _ ≤ (1 * ‖f‖) ^ 2 :=
        (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg zero_le_one (norm_nonneg _))).mpr
          (mul_le_mul_of_nonneg_right (norm_outerFeatureL2_le_one fixed parameters k)
            (norm_nonneg _))
      _ = ‖f‖ ^ 2 := by ring
  have hsum : ∑ k, (inner ℝ (outerFeatureL2 fixed parameters k) f) ^ 2 ≤
      ∑ _k : Fin n, ‖f‖ ^ 2 :=
    Finset.sum_le_sum fun k _ => hterm k
  calc
    (n : ℝ)⁻¹ * ∑ k, (inner ℝ (outerFeatureL2 fixed parameters k) f) ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ _k : Fin n, ‖f‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ‖f‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

end

end MMNNTrain
