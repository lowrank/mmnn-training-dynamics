import MMNNTrain.Model.Operators.OuterCovarianceUpperBound

/-!
Finite `L²` synthesis from the MMNN outer features.  The sole result here is
the almost-everywhere pointwise expansion of that finite linear combination.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Synthesis of a finite outer-feature coefficient vector in the normalized
source `L²` space. -/
def outerFeatureSynthesis {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (a : Fin n → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  ∑ k, a k • outerFeatureL2 fixed parameters k

/-- The finite outer-feature synthesis agrees almost everywhere with its
pointwise linear combination. -/
theorem outerFeatureSynthesis_coeFn_ae {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (a : Fin n → ℝ) :
    outerFeatureSynthesis fixed parameters a =ᵐ[normalizedIntervalMeasure]
      fun x => ∑ k, a k * outerFeature fixed parameters k x := by
  unfold outerFeatureSynthesis
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  have hterms : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ k : Fin n,
      (a k • outerFeatureL2 fixed parameters k) x =
        a k * outerFeature fixed parameters k x := by
    rw [ae_all_iff]
    intro k
    change (↑(a k • outerFeatureL2 fixed parameters k) : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure]
      fun x => a k * outerFeature fixed parameters k x
    simpa only [Pi.smul_def, smul_eq_mul] using
      (Lp.coeFn_smul (a k) (outerFeatureL2 fixed parameters k)).trans
        ((outerFeatureL2_coeFn_ae fixed parameters k).const_smul (a k))
  filter_upwards [hterms] with x hx
  exact Finset.sum_congr rfl fun k _ => hx k

/-- A finite synthesis of moving outer features is bounded by the `ell¹`
coefficient norm, since every individual feature has normalized `L²` norm at
most one. -/
theorem norm_outerFeatureSynthesis_le_sum_abs {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (a : Fin n → ℝ) :
    ‖outerFeatureSynthesis fixed parameters a‖ ≤ ∑ k, |a k| := by
  unfold outerFeatureSynthesis
  calc
    ‖∑ k, a k • outerFeatureL2 fixed parameters k‖ ≤
        ∑ k, ‖a k • outerFeatureL2 fixed parameters k‖ :=
      norm_sum_le _ _
    _ = ∑ k, |a k| * ‖outerFeatureL2 fixed parameters k‖ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ k, |a k| := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_outerFeatureL2_le_one _ _ _)

/-- If each outer feature moves by at most `E` in normalized `L²`, then a
fixed coefficient synthesis moves by its amplitude-weighted error sum. -/
theorem norm_sub_outerFeatureSynthesis_le_of_outerFeatureL2_close
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters₀ parameters₁ : TrainableParameters n r) (a : Fin n → ℝ)
    (E : ℝ) (hclose : ∀ k,
      ‖outerFeatureL2 fixed parameters₁ k - outerFeatureL2 fixed parameters₀ k‖ ≤ E) :
    ‖outerFeatureSynthesis fixed parameters₁ a -
      outerFeatureSynthesis fixed parameters₀ a‖ ≤ ∑ k, |a k| * E := by
  unfold outerFeatureSynthesis
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ k, (a k • outerFeatureL2 fixed parameters₁ k -
        a k • outerFeatureL2 fixed parameters₀ k)‖ ≤
        ∑ k, ‖a k • outerFeatureL2 fixed parameters₁ k -
          a k • outerFeatureL2 fixed parameters₀ k‖ :=
      norm_sum_le _ _
    _ = ∑ k, |a k| * ‖outerFeatureL2 fixed parameters₁ k -
        outerFeatureL2 fixed parameters₀ k‖ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ k, |a k| * E := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (hclose k) (abs_nonneg _)

end

end MMNNTrain
