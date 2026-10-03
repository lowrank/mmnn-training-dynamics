import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitCompactSectionContinuity

/-!
Uniform norm bounds for the limiting point and compactified-chord sections.

Both bounds retain the unit envelope of the underlying sine features.  The
compactified bound uses the interval-average representation across the
diagonal, avoiding a separate divided-difference estimate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private abbrev uniformTwoCoordinateMeasureNorm : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)

private instance : IsProbabilityMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]⟩

private theorem ae_uniformTwoCoordinate_frequency_mem_unitInterval_norm :
    ∀ᵐ u ∂uniformTwoCoordinateMeasureNorm, u 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hsource :
      ∀ᵐ w ∂normalizedIntervalMeasure, w ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  exact Measure.tendsto_eval_ae_ae.eventually hsource

/-- Every limiting point section has continuous-map norm at most one. -/
theorem norm_uniformSineFeatureLimitPointCompactSection_le_one (x : ℝ) :
    ‖uniformSineFeatureLimitPointCompactSection x‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro z
  rw [Real.norm_eq_abs]
  change |uniformSineFeatureInner x z| ≤ 1
  exact abs_uniformSineFeatureInner_le_one x z

/-- The derivative-valued diagonal section retains the unit sine-feature envelope. -/
theorem abs_uniformSineFeatureLimitDiagonalChordSection_le_one (x z : ℝ) :
    |uniformSineFeatureLimitDiagonalChordSection x z| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  unfold uniformSineFeatureLimitDiagonalChordSection
  calc
    ‖∫ u : Fin 2 → ℝ,
        u 0 * Real.cos (u 0 * x + u 1) * Real.sin (u 0 * z + u 1)
        ∂uniformTwoCoordinateMeasureNorm‖ ≤
        1 * uniformTwoCoordinateMeasureNorm.real Set.univ := by
      apply MeasureTheory.norm_integral_le_of_norm_le_const
      filter_upwards [ae_uniformTwoCoordinate_frequency_mem_unitInterval_norm] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hw : |u 0| ≤ 1 := abs_le.mpr hu
      exact mul_le_one₀ (mul_le_one₀ hw (abs_nonneg _) (Real.abs_cos_le_one _))
        (abs_nonneg _) (Real.abs_sin_le_one _)
    _ = 1 := by simp

/-- Every scalar compactified limiting chord section is bounded by one. -/
theorem abs_uniformSineFeatureLimitCompactifiedChordSection_le_one (x y z : ℝ) :
    |uniformSineFeatureLimitCompactifiedChordSection x y z| ≤ 1 := by
  rw [uniformSineFeatureLimitCompactifiedChordSection_eq_integral, ← Real.norm_eq_abs]
  calc
    ‖∫ t in (0 : ℝ)..1,
        uniformSineFeatureLimitDiagonalChordSection (y + t * (x - y)) z‖ ≤
        1 * |(1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t _
      simpa only [Real.norm_eq_abs] using
        abs_uniformSineFeatureLimitDiagonalChordSection_le_one
          (y + t * (x - y)) z
    _ = 1 := by norm_num

/-- Every compactified limiting chord has continuous-map norm at most one. -/
theorem norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one (x y : ℝ) :
    ‖uniformSineFeatureLimitCompactifiedChordCompactSection x y‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro z
  rw [Real.norm_eq_abs,
    uniformSineFeatureLimitCompactifiedChordCompactSection_apply]
  exact abs_uniformSineFeatureLimitCompactifiedChordSection_le_one x y z

end

end MMNNTrain
