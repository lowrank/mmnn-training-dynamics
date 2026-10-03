import MMNNTrain.Model.Operators.OuterCovarianceUpperBound
import MMNNTrain.Model.Target.TargetL2Subspace

/-!
# A parametrix ridge for the normalized output covariance

The finite rank-one expansion gives a covariance Cauchy--Schwarz inequality.
Consequently, an approximate right inverse with controlled norm yields a
quadratic lower bound without a separate dual-energy hypothesis.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The bilinear form of the normalized finite output-feature covariance
satisfies the covariance Cauchy--Schwarz inequality. -/
theorem sq_abs_inner_normalizedOutputFeatureCovariance_apply_le {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    |inner ℝ (normalizedOutputFeatureCovariance fixed parameters f) g| ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed parameters f) f *
        inner ℝ (normalizedOutputFeatureCovariance fixed parameters g) g := by
  let φ : Fin n → Lp ℝ 2 normalizedIntervalMeasure := fun k ↦
    tangentCoordinateFeatureL2 fixed parameters (.outputAmplitude k)
  have hbilinear :
      inner ℝ (normalizedOutputFeatureCovariance fixed parameters f) g =
        (n : ℝ)⁻¹ * ∑ k, inner ℝ (φ k) f * inner ℝ (φ k) g := by
    rw [normalizedOutputFeatureCovariance, smul_apply, inner_smul_left,
      inner_finiteRankL2EnergyOperator_apply_bilinear]
    simp only [one_div, starRingEnd_apply, star_trivial]
    rfl
  have hf :
      inner ℝ (normalizedOutputFeatureCovariance fixed parameters f) f =
        (n : ℝ)⁻¹ * ∑ k, (inner ℝ (φ k) f) ^ 2 := by
    simpa [φ] using inner_normalizedOutputFeatureCovariance_apply fixed parameters f
  have hg :
      inner ℝ (normalizedOutputFeatureCovariance fixed parameters g) g =
        (n : ℝ)⁻¹ * ∑ k, (inner ℝ (φ k) g) ^ 2 := by
    simpa [φ] using inner_normalizedOutputFeatureCovariance_apply fixed parameters g
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun k ↦ inner ℝ (φ k) f) (fun k ↦ inner ℝ (φ k) g)
  rw [hbilinear, hf, hg]
  calc
    |(n : ℝ)⁻¹ * ∑ k, inner ℝ (φ k) f * inner ℝ (φ k) g| ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 *
          (∑ k, inner ℝ (φ k) f * inner ℝ (φ k) g) ^ 2 := by
      simp only [abs_mul, mul_pow, sq_abs]
    _ ≤ ((n : ℝ)⁻¹) ^ 2 *
        ((∑ k, (inner ℝ (φ k) f) ^ 2) * ∑ k, (inner ℝ (φ k) g) ^ 2) :=
      mul_le_mul_of_nonneg_left hCauchy (sq_nonneg _)
    _ = ((n : ℝ)⁻¹ * ∑ k, (inner ℝ (φ k) f) ^ 2) *
        ((n : ℝ)⁻¹ * ∑ k, (inner ℝ (φ k) g) ^ 2) := by ring

/-- For the literal normalized output covariance, an approximate right inverse
of norm at most `B` yields a ridge of size `(1 - ε)² / B²` on any subspace.
No additional dual-energy hypothesis is needed. -/
theorem quadratic_lower_on_subspace_of_normalizedOutputFeatureCovariance_parametrix
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r)
    (Q : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    (V : Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure)) {ε B : ℝ}
    (_hε0 : 0 ≤ ε) (hε1 : ε < 1) (hB : 0 < B)
    (hdefect : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ V →
      ‖f - normalizedOutputFeatureCovariance fixed parameters (Q f)‖ ≤ ε * ‖f‖)
    (hQ : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ V → ‖Q f‖ ≤ B * ‖f‖)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hfV : f ∈ V) :
    ((1 - ε) ^ 2 / B ^ 2) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed parameters f) f := by
  let C := normalizedOutputFeatureCovariance fixed parameters
  have herror : inner ℝ (f - C (Q f)) f ≤ ε * ‖f‖ ^ 2 := by
    calc
      inner ℝ (f - C (Q f)) f ≤ ‖f - C (Q f)‖ * ‖f‖ := real_inner_le_norm _ _
      _ ≤ (ε * ‖f‖) * ‖f‖ := by
        gcongr
        exact hdefect f hfV
      _ = ε * ‖f‖ ^ 2 := by ring
  have hparam : (1 - ε) * ‖f‖ ^ 2 ≤ inner ℝ (C (Q f)) f := by
    calc
      (1 - ε) * ‖f‖ ^ 2 = inner ℝ f f - ε * ‖f‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
        ring
      _ ≤ inner ℝ f f - inner ℝ (f - C (Q f)) f := sub_le_sub_left herror _
      _ = inner ℝ (C (Q f)) f := by
        have hsplit : f = C (Q f) + (f - C (Q f)) := by module
        rw [show inner ℝ f f = inner ℝ (C (Q f)) f + inner ℝ (f - C (Q f)) f by
          calc
            inner ℝ f f = inner ℝ (C (Q f) + (f - C (Q f))) f :=
              congrArg (fun x ↦ inner ℝ x f) hsplit
            _ = _ := by rw [inner_add_left]]
        ring
  have hleft_nonneg : 0 ≤ (1 - ε) * ‖f‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hε1.le) (sq_nonneg _)
  have hcross_nonneg : 0 ≤ inner ℝ (C (Q f)) f := hleft_nonneg.trans hparam
  have hparam_sq : ((1 - ε) * ‖f‖ ^ 2) ^ 2 ≤
      |inner ℝ (C (Q f)) f| ^ 2 := by
    rw [abs_of_nonneg hcross_nonneg]
    exact (sq_le_sq₀ hleft_nonneg hcross_nonneg).mpr hparam
  have hcovariance :=
    sq_abs_inner_normalizedOutputFeatureCovariance_apply_le fixed parameters (Q f) f
  have hQenergy : inner ℝ (C (Q f)) (Q f) ≤ (B * ‖f‖) ^ 2 := by
    calc
      inner ℝ (C (Q f)) (Q f) ≤ ‖Q f‖ ^ 2 := by
        exact normalizedOutputFeatureCovariance_quadratic_le_norm_sq hn fixed parameters (Q f)
      _ ≤ (B * ‖f‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB.le (norm_nonneg _))).mpr (hQ f hfV)
  have hfenergy_nonneg : 0 ≤ inner ℝ (C f) f :=
    normalizedOutputFeatureCovariance_quadratic_nonneg fixed parameters f
  have hmaster : ((1 - ε) * ‖f‖ ^ 2) ^ 2 ≤
      (B * ‖f‖) ^ 2 * inner ℝ (C f) f :=
    hparam_sq.trans <| hcovariance.trans <|
      mul_le_mul_of_nonneg_right hQenergy hfenergy_nonneg
  by_cases hfzero : f = 0
  · subst f
    simp
  · have hnormsq : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfzero)
    have hcancel : (1 - ε) ^ 2 * ‖f‖ ^ 2 ≤
        B ^ 2 * inner ℝ (C f) f := by
      have hmul : ‖f‖ ^ 2 * ((1 - ε) ^ 2 * ‖f‖ ^ 2) ≤
          ‖f‖ ^ 2 * (B ^ 2 * inner ℝ (C f) f) := by
        nlinarith [hmaster]
      exact le_of_mul_le_mul_left hmul hnormsq
    calc
      ((1 - ε) ^ 2 / B ^ 2) * ‖f‖ ^ 2 =
          (B ^ 2)⁻¹ * ((1 - ε) ^ 2 * ‖f‖ ^ 2) := by ring
      _ ≤ (B ^ 2)⁻¹ * (B ^ 2 * inner ℝ (C f) f) := by
        exact mul_le_mul_of_nonneg_left hcancel (inv_nonneg.mpr (sq_nonneg B))
      _ = inner ℝ (C f) f := by
        field_simp

namespace RealTrigPolynomial

/-- The normalized-output-covariance parametrix ridge on the concrete
two-generator target subspace. -/
theorem quadratic_lower_on_targetL2Subspace_of_normalizedOutputFeatureCovariance_parametrix
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (Q : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {ε B : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hB : 0 < B)
    (hdefect : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
      ‖f - normalizedOutputFeatureCovariance fixed parameters (Q f)‖ ≤ ε * ‖f‖)
    (hQ : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
      ‖Q f‖ ≤ B * ‖f‖)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - ε) ^ 2 / B ^ 2) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance fixed parameters f) f := by
  exact quadratic_lower_on_subspace_of_normalizedOutputFeatureCovariance_parametrix hn
    fixed parameters Q target.targetL2Subspace hε0 hε1 hB hdefect hQ f hf

end RealTrigPolynomial

end

end MMNNTrain
