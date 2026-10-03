import MMNNTrain.Initialization.Covariance.InitializationNearIdentityFiveAnalysis
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureCompactMomentTransport

/-!
The bounded radial densities associated with the five fixed trigonometric
tests.

This is the five-dimensional counterpart of the two-target density used by
the diagonal reference strictness proof.  It deliberately reuses the generic
tensor-moment and compact-functional interfaces: only continuity, a finite
envelope, and linear independence of the already orthonormal tests are new.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The radial-weighted density of a five-test coefficient vector. -/
def uniformSineFeatureTrigonometricFiveDensity (a : Fin 5 → ℝ) (x : ℝ) : ℝ :=
  uniformSineFeatureGaussianWeight x * ∑ i, a i * trigonometricFiveTest i x

/-- A finite pointwise envelope for the five-test radial density. -/
def uniformSineFeatureTrigonometricFiveDensityBound (a : Fin 5 → ℝ) : ℝ :=
  ∑ i, |a i| * 2

/-- The five-test radial density is continuous. -/
theorem continuous_uniformSineFeatureTrigonometricFiveDensity (a : Fin 5 → ℝ) :
    Continuous (uniformSineFeatureTrigonometricFiveDensity a) := by
  unfold uniformSineFeatureTrigonometricFiveDensity
  exact continuous_uniformSineFeatureGaussianWeight.mul
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_trigonometricFiveTest i))

/-- The finite five-test density envelope is nonnegative. -/
theorem uniformSineFeatureTrigonometricFiveDensityBound_nonneg (a : Fin 5 → ℝ) :
    0 ≤ uniformSineFeatureTrigonometricFiveDensityBound a := by
  unfold uniformSineFeatureTrigonometricFiveDensityBound
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (by norm_num)

/-- The radial five-test density obeys its explicit finite envelope. -/
theorem abs_uniformSineFeatureTrigonometricFiveDensity_le_bound
    (a : Fin 5 → ℝ) (x : ℝ) :
    |uniformSineFeatureTrigonometricFiveDensity a x| ≤
      uniformSineFeatureTrigonometricFiveDensityBound a := by
  have hsum : |∑ i, a i * trigonometricFiveTest i x| ≤
      uniformSineFeatureTrigonometricFiveDensityBound a := by
    calc
      |∑ i, a i * trigonometricFiveTest i x| ≤
          ∑ i, |a i * trigonometricFiveTest i x| :=
        Finset.abs_sum_le_sum_abs _ Finset.univ
      _ = ∑ i, |a i| * |trigonometricFiveTest i x| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul]
      _ ≤ ∑ i, |a i| * 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (abs_trigonometricFiveTest_le_two i x) (abs_nonneg _)
      _ = uniformSineFeatureTrigonometricFiveDensityBound a := rfl
  unfold uniformSineFeatureTrigonometricFiveDensity
  rw [abs_mul, abs_of_nonneg (uniformSineFeatureGaussianWeight_pos x).le]
  calc
    uniformSineFeatureGaussianWeight x * |∑ i, a i * trigonometricFiveTest i x| ≤
        1 * uniformSineFeatureTrigonometricFiveDensityBound a :=
      mul_le_mul (uniformSineFeatureGaussianWeight_le_one x) hsum (abs_nonneg _)
        (by norm_num)
    _ = uniformSineFeatureTrigonometricFiveDensityBound a := one_mul _

/-- The compact continuous density induced by a five-test coefficient vector. -/
def uniformSineFeatureCompactTrigonometricFiveDensity
    (a : Fin 5 → ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ uniformSineFeatureTrigonometricFiveDensity a x,
    (continuous_uniformSineFeatureTrigonometricFiveDensity a).comp continuous_subtype_val⟩

/-- The compact functional for the five-test density is the literal global
source integral, using that the normalized source law is interval-supported. -/
theorem uniformSineFeatureCompactFunctional_trigonometricFiveDensity_coordinate_pow_eq_integral
    (a : Fin 5 → ℝ) (m : ℕ) :
    uniformSineFeatureCompactFunctional (uniformSineFeatureCompactTrigonometricFiveDensity a)
      (uniformSineFeatureBoxCoordinateUnitInterval ^ m) =
      ∫ x, uniformSineFeatureTrigonometricFiveDensity a x *
        uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure := by
  rw [uniformSineFeatureCompactFunctional_apply]
  change (∫ x : Set.Icc (-1 : ℝ) 1,
    uniformSineFeatureTrigonometricFiveDensity a x *
      uniformSineFeatureBoxCoordinate x ^ m ∂uniformSineFeatureCompactMeasure) = _
  calc
    (∫ x : Set.Icc (-1 : ℝ) 1,
        uniformSineFeatureTrigonometricFiveDensity a x *
        uniformSineFeatureBoxCoordinate x ^ m ∂uniformSineFeatureCompactMeasure) =
        ∫ x in Set.Icc (-1 : ℝ) 1,
            uniformSineFeatureTrigonometricFiveDensity a x *
            uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure := by
          exact integral_subtype_comap (μ := normalizedIntervalMeasure)
            measurableSet_Icc
            (fun x : ℝ ↦ uniformSineFeatureTrigonometricFiveDensity a x *
              uniformSineFeatureBoxCoordinate x ^ m)
    _ = ∫ x, uniformSineFeatureTrigonometricFiveDensity a x *
          uniformSineFeatureBoxCoordinate x ^ m ∂normalizedIntervalMeasure := by
          rw [Measure.restrict_eq_self_of_ae_mem]
          rw [normalizedIntervalMeasure]
          exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

/-- A zero Gaussian-series quadratic form forces the compact five-test
density to vanish. -/
theorem uniformSineFeatureCompactTrigonometricFiveDensity_eq_zero_of_expQuadratic_eq_zero
    (a : Fin 5 → ℝ)
    (hzero : ∫ p : ℝ × ℝ,
      Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
        uniformSineFeatureTrigonometricFiveDensity a p.1 *
          uniformSineFeatureTrigonometricFiveDensity a p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) = 0) :
    uniformSineFeatureCompactTrigonometricFiveDensity a = 0 := by
  apply uniformSineFeatureCompactDensity_eq_zero_of_coordinate_powers_unconditional
  intro m
  rw [uniformSineFeatureCompactFunctional_trigonometricFiveDensity_coordinate_pow_eq_integral]
  exact integral_mul_uniformSineFeatureBoxCoordinate_pow_eq_zero_of_expQuadratic_eq_zero
    (uniformSineFeatureTrigonometricFiveDensity a)
    (continuous_uniformSineFeatureTrigonometricFiveDensity a).measurable
    (uniformSineFeatureTrigonometricFiveDensityBound_nonneg a)
    (abs_uniformSineFeatureTrigonometricFiveDensity_le_bound a) hzero m

/-- A nonzero five-test coefficient vector has a nonzero compact radial
density.  Positivity of the radial factor reduces this to the already proved
orthonormality of the five tests. -/
theorem uniformSineFeatureCompactTrigonometricFiveDensity_ne_zero
    (a : Fin 5 → ℝ) (ha : a ≠ 0) :
    uniformSineFeatureCompactTrigonometricFiveDensity a ≠ 0 := by
  intro hdensity
  have hsum_on_interval (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      ∑ i, a i * trigonometricFiveTest i x = 0 := by
    have hcompact : uniformSineFeatureCompactTrigonometricFiveDensity a ⟨x, hx⟩ = 0 := by
      rw [hdensity]
      change (0 : ℝ) = 0
      rfl
    change uniformSineFeatureGaussianWeight x *
      (∑ i, a i * trigonometricFiveTest i x) = 0 at hcompact
    exact (mul_eq_zero.mp hcompact).resolve_left
      (ne_of_gt (uniformSineFeatureGaussianWeight_pos x))
  have hprojection (j : Fin 5) :
      (∫ x, (∑ i, a i * trigonometricFiveTest i x) * trigonometricFiveTest j x
        ∂normalizedIntervalMeasure) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [show ∀ᵐ x ∂normalizedIntervalMeasure,
      x ∈ Set.Icc (-1 : ℝ) 1 by
        rw [normalizedIntervalMeasure]
        exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)]
      with x hx
    rw [hsum_on_interval x hx, zero_mul]
    change (0 : ℝ) = 0
    rfl
  have hcoefficient (j : Fin 5) : a j = 0 := by
    have hintegrable (i : Fin 5) : Integrable (fun x : ℝ ↦
        a i * (trigonometricFiveTest i x * trigonometricFiveTest j x))
        normalizedIntervalMeasure := by
      have hcontinuous : Continuous (fun x : ℝ ↦
          a i * (trigonometricFiveTest i x * trigonometricFiveTest j x)) :=
        continuous_const.mul ((continuous_trigonometricFiveTest i).mul
          (continuous_trigonometricFiveTest j))
      rw [normalizedIntervalMeasure]
      exact hcontinuous.integrableOn_Icc.smul_measure (by norm_num)
    have hrewrite :
        (∫ x, (∑ i, a i * trigonometricFiveTest i x) * trigonometricFiveTest j x
          ∂normalizedIntervalMeasure) = a j := by
      calc
        (∫ x, (∑ i, a i * trigonometricFiveTest i x) * trigonometricFiveTest j x
          ∂normalizedIntervalMeasure) =
            ∫ x, ∑ i, a i * (trigonometricFiveTest i x * trigonometricFiveTest j x)
              ∂normalizedIntervalMeasure := by
              apply integral_congr_ae
              filter_upwards with x
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = ∑ i, ∫ x, a i * (trigonometricFiveTest i x * trigonometricFiveTest j x)
              ∂normalizedIntervalMeasure :=
          integral_finsetSum Finset.univ fun i _ ↦ hintegrable i
        _ = ∑ i, a i * ∫ x, trigonometricFiveTest i x * trigonometricFiveTest j x
              ∂normalizedIntervalMeasure := by
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_const_mul]
        _ = a j := by simp [integral_trigonometricFiveTest_mul]
    simpa only [hrewrite] using hprojection j
  apply ha
  funext j
  exact hcoefficient j

end

end MMNNTrain
