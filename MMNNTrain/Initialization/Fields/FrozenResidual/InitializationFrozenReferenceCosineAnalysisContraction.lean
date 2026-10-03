import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineSmallBall
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceChernoffEnergy

/-!
# The finite reference-cosine analysis vector

The manuscript's weighted residual norm can be represented without an
infinite-dimensional operator square root: it is the Euclidean norm of the
width-normalized cosine-row analysis vector. The analysis map is contractive
because every frozen cosine row has normalized `L²` norm at most one.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The width-normalized cosine-row analysis map on a fixed non-amplitude
environment. Its squared norm is three times the reference covariance energy. -/
noncomputable def frozenHiddenTaylorConditionalReferenceCosineAnalysis
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt (n : ℝ))⁻¹ •
    RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
      (fun k ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)

/-- The reference-cosine analysis vector has squared norm equal to three
times the deterministic reference covariance energy. -/
theorem norm_sq_frozenHiddenTaylorConditionalReferenceCosineAnalysis
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖frozenHiddenTaylorConditionalReferenceCosineAnalysis n r M e f‖ ^ 2 =
      3 * inner ℝ (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e f) f := by
  have hnreal : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnzero : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hnorm :
      ‖frozenHiddenTaylorConditionalReferenceCosineAnalysis n r M e f‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ k : Fin n,
          (inner ℝ
            (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
              (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
              (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)
            f) ^ 2 := by
    unfold frozenHiddenTaylorConditionalReferenceCosineAnalysis
    rw [smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))),
      mul_pow, inv_pow, Real.sq_sqrt hnreal, EuclideanSpace.real_norm_sq_eq]
    simp only [RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose_apply]
  rw [hnorm, inner_frozenHiddenTaylorConditionalReferenceCosineCovariance_apply]
  field_simp [hnzero]

/-- The finite reference-cosine analysis is contractive in normalized `L²`. -/
theorem norm_frozenHiddenTaylorConditionalReferenceCosineAnalysis_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖frozenHiddenTaylorConditionalReferenceCosineAnalysis n r M e f‖ ≤ ‖f‖ := by
  let phi : Fin n → Lp ℝ 2 normalizedIntervalMeasure := fun k ↦
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k
  have hrow (k : Fin n) : (inner ℝ (phi k) f) ^ 2 ≤ ‖f‖ ^ 2 := by
    have hphi : ‖phi k‖ ≤ 1 :=
      frozenCosineFeatureL2_norm_le_one n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k
    have habs : |inner ℝ (phi k) f| ≤ ‖f‖ := by
      calc
        |inner ℝ (phi k) f| ≤ ‖phi k‖ * ‖f‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hphi (norm_nonneg _)
        _ = ‖f‖ := one_mul _
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr habs
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsum : (n : ℝ)⁻¹ * ∑ k : Fin n, (inner ℝ (phi k) f) ^ 2 ≤ ‖f‖ ^ 2 := by
    calc
      (n : ℝ)⁻¹ * ∑ k : Fin n, (inner ℝ (phi k) f) ^ 2 ≤
          (n : ℝ)⁻¹ * ∑ _k : Fin n, ‖f‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hnpos.le)
        exact Finset.sum_le_sum (fun k _ ↦ hrow k)
      _ = ‖f‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hnpos.ne']
  have hnormSq : ‖frozenHiddenTaylorConditionalReferenceCosineAnalysis n r M e f‖ ^ 2 ≤
      ‖f‖ ^ 2 := by
    rw [norm_sq_frozenHiddenTaylorConditionalReferenceCosineAnalysis hn e f,
      inner_frozenHiddenTaylorConditionalReferenceCosineCovariance_apply]
    change 3 * ((1 / 3 : ℝ) * (n : ℝ)⁻¹ *
      ∑ k : Fin n, (inner ℝ (phi k) f) ^ 2) ≤ ‖f‖ ^ 2
    calc
      3 * ((1 / 3 : ℝ) * (n : ℝ)⁻¹ * ∑ k : Fin n,
          (inner ℝ (phi k) f) ^ 2) =
          (n : ℝ)⁻¹ * ∑ k : Fin n, (inner ℝ (phi k) f) ^ 2 := by ring
      _ ≤ ‖f‖ ^ 2 := hsum
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnormSq

end

end MMNNTrain
