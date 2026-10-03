import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorResidual

/-!
Continuity and normalized-source integrability of the frozen hidden-Taylor
residual coefficient integrands.  This is an analytic support layer only; it
does not compare the frozen objects with the actual score.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The environmental hidden-Taylor polynomial is continuous in its source variable. -/
theorem continuous_outerWeightMatrixEnvironmentHiddenTaylorPolynomial
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (i : Fin r) :
    Continuous (outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i) := by
  unfold outerWeightMatrixEnvironmentHiddenTaylorPolynomial
  apply continuous_finsetSum Finset.univ
  intro m _
  fun_prop

/-- The frozen hidden-Taylor phase is continuous in its rescaled source variable. -/
theorem continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    Continuous (outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M e A k) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase
  apply continuous_const.add
  apply continuous_finsetSum Finset.univ
  intro i _
  exact continuous_const.mul
    (continuous_outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M e i)

/-- The frozen sine feature is continuous in the original source coordinate. -/
theorem continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    Continuous (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
  apply Real.continuous_sin.comp
  exact (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M e A k).comp
    (by fun_prop)

/-- The frozen cosine feature is continuous in the original source coordinate. -/
theorem continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    Continuous (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
  apply Real.continuous_cos.comp
  exact (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M e A k).comp
    (by fun_prop)

/-- A continuous target gives a continuous frozen residual. -/
theorem continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Continuous (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
  apply (continuous_const.sub htarget).add
  apply continuous_finsetSum Finset.univ
  intro k _
  exact continuous_const.mul
    (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k)

/-- The frozen sine feature is integrable for the normalized source measure. -/
theorem integrable_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    Integrable (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k)
      normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  have hcontinuous : Continuous
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k) :=
    continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k
  exact hcontinuous.integrableOn_Icc.smul_measure (by norm_num)

/-- The frozen cosine feature is integrable for the normalized source measure. -/
theorem integrable_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    Integrable (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k)
      normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  have hcontinuous : Continuous
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k) :=
    continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k
  exact hcontinuous.integrableOn_Icc.smul_measure (by norm_num)

/-- A continuous target makes the frozen residual integrable for the normalized source measure. -/
theorem integrable_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Integrable (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target)
      normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  have hcontinuous : Continuous
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target) :=
    continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A htarget
  exact hcontinuous.integrableOn_Icc.smul_measure (by norm_num)

/-- The integrand defining each frozen row coefficient is continuous. -/
theorem continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientIntegrand
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v) (k : Fin n) :
    Continuous (fun x =>
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x * v x *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x) := by
  exact ((continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A htarget).mul
    hv).mul (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k)

/-- The integrand defining each frozen row coefficient is integrable for the normalized source
measure. -/
theorem integrable_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientIntegrand
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v) (k : Fin n) :
    Integrable (fun x =>
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x * v x *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x)
      normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact
    (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientIntegrand n r M e A
      htarget hv k).integrableOn_Icc.smul_measure (by norm_num)

end

end MMNNTrain
