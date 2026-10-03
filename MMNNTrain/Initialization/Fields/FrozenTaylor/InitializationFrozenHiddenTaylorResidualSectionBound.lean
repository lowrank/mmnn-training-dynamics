import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorWeightedCosineEnergy

/-!
Deterministic envelopes for frozen hidden-Taylor residual sections.

The amplitude and bias coordinates remain in the exposed environment, while
the projected outer matrix affects only sine phases of absolute value at most
one.  Consequently this module removes residual-section upper tails from the
conditional covariance problem once ordinary coordinate caps are imposed.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A pointwise frozen residual bound from an output-bias cap and a uniform
physical output-amplitude cap. -/
theorem abs_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual_le_of_bounds
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) {biasCap targetCap amplitudeCap : ℝ}
    (_hbiasCap : 0 ≤ biasCap) (_htargetCap : 0 ≤ targetCap)
    (hamplitudeCap : 0 ≤ amplitudeCap)
    (hbias : |outerWeightMatrixEnvironmentOutputBias n r e| ≤ biasCap)
    (htarget : ∀ x, |target x| ≤ targetCap)
    (hamplitude : ∀ k, |outerWeightMatrixEnvironmentOutputAmplitude n r e k| ≤ amplitudeCap)
    (x : ℝ) :
    |outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x| ≤
      biasCap + targetCap + (n : ℝ) * amplitudeCap := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
  calc
    |outerWeightMatrixEnvironmentOutputBias n r e - target x +
        ∑ k, outerWeightMatrixEnvironmentOutputAmplitude n r e k *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| ≤
        |outerWeightMatrixEnvironmentOutputBias n r e - target x| +
          |∑ k, outerWeightMatrixEnvironmentOutputAmplitude n r e k *
            outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| :=
      abs_add_le _ _
    _ ≤ (|outerWeightMatrixEnvironmentOutputBias n r e| + |target x|) +
          ∑ k, |outerWeightMatrixEnvironmentOutputAmplitude n r e k *
            outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| := by
      exact add_le_add (by
        simpa using abs_sub_le (outerWeightMatrixEnvironmentOutputBias n r e) 0 (target x))
        (Finset.abs_sum_le_sum_abs _ _)
    _ = |outerWeightMatrixEnvironmentOutputBias n r e| + |target x| +
          ∑ k, |outerWeightMatrixEnvironmentOutputAmplitude n r e k| *
            |outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| := by
      simp only [abs_mul]
    _ ≤ biasCap + targetCap + ∑ _k : Fin n, amplitudeCap := by
      apply add_le_add
      · exact add_le_add hbias (htarget x)
      · apply Finset.sum_le_sum
        intro k _
        have hsine : |outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| ≤
            1 := by
          unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
          exact Real.abs_sin_le_one _
        calc
          |outerWeightMatrixEnvironmentOutputAmplitude n r e k| *
              |outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| ≤
              amplitudeCap * 1 :=
            mul_le_mul (hamplitude k) hsine (abs_nonneg _) hamplitudeCap
          _ = amplitudeCap := by ring
    _ = biasCap + targetCap + (n : ℝ) * amplitudeCap := by simp

/-- A uniformly bounded section converts the pointwise frozen-residual
envelope into a normalized-source `L²` bound. -/
theorem norm_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_le_of_bounds
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (htargetCont : Continuous target) (hvCont : Continuous v)
    {biasCap targetCap amplitudeCap sectionCap : ℝ}
    (hbiasCap : 0 ≤ biasCap) (htargetCap : 0 ≤ targetCap) (hamplitudeCap : 0 ≤ amplitudeCap)
    (hsectionCap : 0 ≤ sectionCap)
    (hbias : |outerWeightMatrixEnvironmentOutputBias n r e| ≤ biasCap)
    (htarget : ∀ x, |target x| ≤ targetCap)
    (hamplitude : ∀ k, |outerWeightMatrixEnvironmentOutputAmplitude n r e k| ≤ amplitudeCap)
    (hsection : ∀ x ∈ Icc (-1 : ℝ) 1, |v x| ≤ sectionCap) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target v
      htargetCont hvCont‖ ≤
      (biasCap + targetCap + (n : ℝ) * amplitudeCap) * sectionCap := by
  let hmem := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection_memLpTwo
    n r M e A htargetCont hvCont
  have hresidualCap : 0 ≤ biasCap + targetCap + (n : ℝ) * amplitudeCap := by
    positivity
  have hbound : 0 ≤ (biasCap + targetCap + (n : ℝ) * amplitudeCap) * sectionCap :=
    mul_nonneg hresidualCap hsectionCap
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  change ‖hmem.toLp (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
    n r M e A target v)‖ ≤ _
  refine (Lp.norm_le_of_ae_bound (f := hmem.toLp
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection n r M e A target v))
    hbound ?_).trans_eq ?_
  · filter_upwards [hmem.coeFn_toLp, hIcc] with x hLp hx
    rw [hLp, Real.norm_eq_abs]
    unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
    rw [abs_mul]
    exact mul_le_mul
      (abs_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual_le_of_bounds
        n r M e A target hbiasCap htargetCap hamplitudeCap hbias htarget hamplitude x)
      (hsection x hx) (abs_nonneg _) hresidualCap
  · have hmass : measureUnivNNReal normalizedIntervalMeasure = 1 := by
      change (normalizedIntervalMeasure Set.univ).toNNReal = 1
      rw [normalizedIntervalMeasure_univ]
      norm_num
    simp [hmass]

end

end MMNNTrain
