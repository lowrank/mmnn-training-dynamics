import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorResidualIntegrable

/-!
Joint measurability of the frozen hidden-Taylor coefficient field after the
outer-free environment and a tangential outer matrix have been exposed.  This
is preparation for a parameter-dependent normal kernel; no probability claim
is made here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The retained output bias is measurable in the outer-free environment. -/
theorem measurable_outerWeightMatrixEnvironmentOutputBias (n r : ℕ) :
    Measurable (outerWeightMatrixEnvironmentOutputBias n r) := by
  unfold outerWeightMatrixEnvironmentOutputBias
  exact measurable_pi_apply _

/-- The retained output-amplitude vector is measurable in the outer-free environment. -/
theorem measurable_outerWeightMatrixEnvironmentOutputAmplitude (n r : ℕ) :
    Measurable (outerWeightMatrixEnvironmentOutputAmplitude n r) := by
  unfold outerWeightMatrixEnvironmentOutputAmplitude
  exact measurable_pi_lambda _ fun k => measurable_pi_apply _

/-- The environmental hidden-Taylor polynomial is jointly measurable with its source variable. -/
theorem measurable_uncurry_outerWeightMatrixEnvironmentHiddenTaylorPolynomial
    (n r M : ℕ) (i : Fin r) :
    Measurable (fun et : OuterWeightMatrixEnvironment n r × ℝ =>
      outerWeightMatrixEnvironmentHiddenTaylorPolynomial n r M et.1 i et.2) := by
  unfold outerWeightMatrixEnvironmentHiddenTaylorPolynomial
  apply Finset.measurable_sum
  intro m _
  exact (measurable_const.mul
    ((measurable_outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M).eval_matrix.comp
      measurable_fst)).mul (measurable_snd.pow_const m.1)

/-- The frozen hidden-Taylor phase is jointly measurable in environment, exposed matrix, and
source variable. -/
theorem measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase
    (n r M : ℕ) (k : Fin n) :
    Measurable (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ =>
      outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M eat.1.1 eat.1.2 k eat.2) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase
    outerWeightMatrixEnvironmentHiddenTaylorPolynomial
  apply Measurable.add
  · exact (measurable_pi_apply k).comp
      (measurable_snd.comp
        (measurable_snd.comp
          ((measurable_uniformFixedBlockFromOuterWeightMatrixEnvironment n r).comp
            (measurable_fst.comp measurable_fst))))
  · apply Finset.measurable_sum
    intro i _
    have hmatrix : Measurable (fun eat :
        (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ => eat.1.2 k i) :=
      (measurable_pi_apply i).comp
        ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))
    have hpolynomial : Measurable (fun eat :
        (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ =>
        ∑ m : Fin (M + 1),
          (m.1.factorial : ℝ)⁻¹ *
            outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M eat.1.1 i m * eat.2 ^ m.1) := by
      apply Finset.measurable_sum
      intro m _
      exact (measurable_const.mul
        ((measurable_outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M).eval_matrix.comp
          (measurable_fst.comp measurable_fst))).mul (measurable_snd.pow_const m.1)
    exact hmatrix.mul hpolynomial

/-- The frozen sine feature is jointly measurable in environment, exposed matrix, and original
source coordinate. -/
theorem measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
    (n r M : ℕ) (k : Fin n) :
    Measurable (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ =>
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M eat.1.1 eat.1.2 k eat.2) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
  apply Real.continuous_sin.measurable.comp
  have hrescale : Measurable (fun x : ℝ => (x + 1) / 2) :=
    (measurable_id.add measurable_const).div measurable_const
  have hreparam : Measurable (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ =>
      (eat.1, (eat.2 + 1) / 2)) :=
    measurable_fst.prodMk (hrescale.comp measurable_snd)
  exact (measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M k).comp
    hreparam

/-- The frozen cosine feature is jointly measurable in environment, exposed matrix, and original
source coordinate. -/
theorem measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
    (n r M : ℕ) (k : Fin n) :
    Measurable (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ =>
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M eat.1.1 eat.1.2 k
        eat.2) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
  apply Real.continuous_cos.measurable.comp
  have hrescale : Measurable (fun x : ℝ => (x + 1) / 2) :=
    (measurable_id.add measurable_const).div measurable_const
  have hreparam : Measurable (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ =>
      (eat.1, (eat.2 + 1) / 2)) :=
    measurable_fst.prodMk (hrescale.comp measurable_snd)
  exact (measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M k).comp
    hreparam

/-- The frozen residual is jointly measurable when the target is continuous. -/
theorem measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
    (n r M : ℕ) {target : ℝ → ℝ} (htarget : Continuous target) :
    Measurable (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ =>
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M eat.1.1 eat.1.2 target
        eat.2) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
  apply Measurable.add
  · exact (measurable_outerWeightMatrixEnvironmentOutputBias n r).comp
      (measurable_fst.comp measurable_fst) |>.sub (htarget.measurable.comp measurable_snd)
  · apply Finset.measurable_sum
    intro k _
    exact ((measurable_pi_apply k).comp
      ((measurable_outerWeightMatrixEnvironmentOutputAmplitude n r).comp
        (measurable_fst.comp measurable_fst))).mul
      (measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M k)

/-- The coefficient integrand is jointly measurable in exposed data and source for continuous
target and test functions. -/
theorem measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientIntegrand
    (n r M : ℕ) {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (k : Fin n) :
    Measurable (fun eat :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ =>
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M eat.1.1 eat.1.2 target eat.2 *
        v eat.2 *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M eat.1.1 eat.1.2 k
            eat.2) := by
  exact
    ((measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M htarget).mul
      (hv.measurable.comp measurable_snd)).mul
      (measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M k)

/-- Each frozen row coefficient is measurable in the outer-free environment and exposed matrix. -/
theorem measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
    (n r M : ℕ) {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v)
    (k : Fin n) :
    Measurable (fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) =>
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ea.1 ea.2 target v k) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
  have hjoint : Measurable (fun eax :
      (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) × ℝ =>
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M eax.1.1 eax.1.2 target eax.2 *
        v eax.2 *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M eax.1.1 eax.1.2 k
            eax.2) :=
    measurable_uncurry_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficientIntegrand n r M
      htarget hv k
  have hintegral : Measurable (fun ea :
      OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) =>
      ∫ x,
        outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M ea.1 ea.2 target x * v x *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M ea.1 ea.2 k x
            ∂normalizedIntervalMeasure) :=
    hjoint.stronglyMeasurable.integral_prod_right'.measurable
  exact ((measurable_pi_apply k).comp
    ((measurable_outerWeightMatrixEnvironmentOutputAmplitude n r).comp measurable_fst)).mul
    hintegral

/-- The full finite frozen coefficient vector is measurable in the exposed environment and
tangential matrix. -/
theorem measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient_asFunction
    (n r M : ℕ) {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v) :
    Measurable (fun ea : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) =>
      fun k : Fin n =>
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M ea.1 ea.2 target v k) := by
  exact measurable_pi_lambda _ fun k =>
    measurable_outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M htarget hv k

end

end MMNNTrain
