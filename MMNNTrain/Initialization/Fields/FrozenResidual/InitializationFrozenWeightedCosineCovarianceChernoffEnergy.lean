import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovarianceChernoffMassCap

/-!
An energy-only Chernoff tail for one frozen cosine covariance direction.

Frozen cosine rows have normalized `L²` norm at most one.  Cauchy--Schwarz
therefore supplies the coordinate cap needed by the mass-and-cap reduction.
Only the total overlap-energy lower bound remains an input.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Every frozen cosine row has normalized-source `L²` norm at most one. -/
theorem frozenCosineFeatureL2_norm_le_one (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (k : Fin n) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k‖ ≤ 1 := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2, Lp.norm_toLp]
  have hbound := eLpNorm_le_of_ae_bound (p := (2 : ENNReal))
    (μ := normalizedIntervalMeasure)
    (f := outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k)
    (Filter.Eventually.of_forall fun x ↦ by
      change |Real.cos (outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M e A k
        ((x + 1) / 2))| ≤ 1
      exact Real.abs_cos_le_one _)
  have hright :
      (normalizedIntervalMeasure Set.univ ^ (2 : ENNReal).toReal⁻¹ *
        ENNReal.ofReal (1 : ℝ)).toReal = 1 := by
    rw [normalizedIntervalMeasure_univ]
    norm_num
  rw [← hright]
  apply (ENNReal.toReal_le_toReal
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_memLpTwo
      n r M e A k).eLpNorm_ne_top
      (by
        rw [normalizedIntervalMeasure_univ]
        simp)).mpr
  exact hbound

/-- Squared frozen cosine-feature overlap is bounded by the squared norm of
the tested direction. -/
theorem frozenCosineFeatureL2_sq_inner_le_norm_sq (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ) (k : Fin n)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    (inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 ≤
      ‖f‖ ^ 2 := by
  calc
    (inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2 =
        |inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f| ^ 2 := by
          simp
    _ ≤ (‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k‖ * ‖f‖) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (abs_real_inner_le_norm _ _)
    _ ≤ (1 * ‖f‖) ^ 2 :=
      (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg zero_le_one (norm_nonneg _))).mpr
        (mul_le_mul_of_nonneg_right (frozenCosineFeatureL2_norm_le_one n r M e A k)
          (norm_nonneg _))
    _ = ‖f‖ ^ 2 := by ring

/-- A total squared overlap-energy lower bound alone gives the fixed-direction
frozen covariance Chernoff tail, because cosine rows supply the coordinate cap. -/
theorem initialization_frozenCosineCovariance_quadratic_chernoff_of_sum_lower
    (n r M m : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (threshold c lower mass : ℝ) (hc : 0 ≤ c) (hlower : 0 ≤ lower)
    (hmass : mass ≤ ∑ k,
      (inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) f) ^ 2)
    (hseparation : (m : ℝ) * ‖f‖ ^ 2 + (n : ℝ) * lower < mass) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | (n : ℝ) * inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f) f ≤ threshold} ≤
      Real.exp (c * threshold / 2) *
        (Real.sqrt (1 + c * lower * (1 / 3 : ℝ)))⁻¹ ^ m := by
  apply initialization_frozenCosineCovariance_quadratic_chernoff_of_sum_lower_of_upper
    n r M m hn e A f threshold c lower (‖f‖ ^ 2) mass hc hlower (sq_nonneg _)
  · intro k
    exact frozenCosineFeatureL2_sq_inner_le_norm_sq n r M e A k f
  · exact hmass
  · exact hseparation

end

end MMNNTrain
