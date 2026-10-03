import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestLimitPSD
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureTrigonometricFiveDensity

/-!
Strict positivity of the diagonal five-test Gaussian-chord reference limit.

The limiting quadratic form is identified with the already formalized
exponential sine-feature quadratic form of the radial five-test density.
That density is nonzero for every nonzero coefficient vector, so the compact
strictness argument supplies positive definiteness and hence an eventual
width-uniform normalized determinant floor.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

private theorem diagonalGaussianChordReferenceLimitKernel_nonneg_local (x y : ℝ) :
    0 ≤ diagonalGaussianChordReferenceLimitKernel x y := by
  unfold diagonalGaussianChordReferenceLimitKernel
  exact div_nonneg (Real.exp_pos _).le (by norm_num)

private theorem diagonalGaussianChordReferenceLimitKernel_le_half_local (x y : ℝ) :
    diagonalGaussianChordReferenceLimitKernel x y ≤ 1 / 2 := by
  have hq : 0 ≤ uniformSineChordSqMean x y := uniformSineChordSqMean_nonneg x y
  unfold diagonalGaussianChordReferenceLimitKernel
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  exact Real.exp_le_one_iff.mpr (by nlinarith)

private theorem measurable_diagonalGaussianChordReferenceLimitKernel_pair_fiveTest :
    Measurable (fun p : ℝ × ℝ ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2) =
      fun p ↦ uniformSineFeatureGaussianWeight p.1 * uniformSineFeatureGaussianWeight p.2 *
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) / 2 by
        funext p
        exact diagonalGaussianChordReferenceLimitKernel_eq_radial_inner p.1 p.2]
  exact (((continuous_uniformSineFeatureGaussianWeight.comp continuous_fst).mul
    (continuous_uniformSineFeatureGaussianWeight.comp continuous_snd)).mul
      (Real.continuous_exp.comp (continuous_uniformSineFeatureInner.div_const 9))).div_const 2
        |>.measurable

private theorem integrable_diagonalGaussianChordReferenceFiveTestMatrixLimit_entry
    (i j : Fin 5) :
    Integrable (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  apply integrable_trigonometricFiveWeightedKernel_of_bound i j
    (C := (1 / 2 : ℝ)) diagonalGaussianChordReferenceLimitKernel
  · exact measurable_diagonalGaussianChordReferenceLimitKernel_pair_fiveTest
  · norm_num
  · intro x y
    rw [abs_of_nonneg (diagonalGaussianChordReferenceLimitKernel_nonneg_local x y)]
    exact diagonalGaussianChordReferenceLimitKernel_le_half_local x y

/-- The limiting five-test quadratic form is exactly one half of the
exponential sine-feature quadratic form for its radial five-test density. -/
theorem dotProduct_mulVec_diagonalGaussianChordReferenceFiveTestMatrixLimit_eq_expQuadratic
    (a : Fin 5 → ℝ) :
    dotProduct a (Matrix.mulVec diagonalGaussianChordReferenceFiveTestMatrixLimit a) =
      (1 / 2 : ℝ) *
        ∫ p : ℝ × ℝ,
          Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
            uniformSineFeatureTrigonometricFiveDensity a p.1 *
              uniformSineFeatureTrigonometricFiveDensity a p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hintegrable (i j : Fin 5) :
      Integrable (fun p : ℝ × ℝ ↦
        diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2) (ν.prod ν) := by
    simpa only [ν] using
      integrable_diagonalGaussianChordReferenceFiveTestMatrixLimit_entry i j
  have hfactor (p : ℝ × ℝ) :
      (∑ i, ∑ j, a i *
        (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2) * a j) =
        (1 / 2 : ℝ) *
          (Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
            uniformSineFeatureTrigonometricFiveDensity a p.1 *
              uniformSineFeatureTrigonometricFiveDensity a p.2) := by
    rw [diagonalGaussianChordReferenceLimitKernel_eq_radial_inner]
    unfold uniformSineFeatureTrigonometricFiveDensity
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold diagonalGaussianChordReferenceFiveTestMatrixLimit
  change (∑ i, a i * ∑ j,
    (∫ p : ℝ × ℝ,
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
      ∂ν.prod ν) * a j) = _
  calc
    ∑ i, a i * ∑ j,
        (∫ p : ℝ × ℝ,
          diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
            trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2 ∂ν.prod ν) * a j =
        ∑ i, ∑ j, a i *
          ((∫ p : ℝ × ℝ,
            diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
              trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2 ∂ν.prod ν) * a j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ p : ℝ × ℝ,
        a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2) * a j ∂ν.prod ν := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ p : ℝ × ℝ, ∑ i, ∑ j,
        a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2) * a j ∂ν.prod ν := by
          symm
          calc
            ∫ p : ℝ × ℝ, ∑ i, ∑ j,
                a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
                  trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2) * a j ∂ν.prod ν =
                ∑ i, ∫ p : ℝ × ℝ, ∑ j,
                  a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
                    trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2) * a j
                  ∂ν.prod ν :=
              integral_finsetSum Finset.univ fun i _ ↦
                integrable_finsetSum Finset.univ fun j _ ↦
                  ((hintegrable i j).const_mul (a i)).mul_const (a j)
            _ = ∑ i, ∑ j, ∫ p : ℝ × ℝ,
                a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
                  trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2) * a j
                ∂ν.prod ν := by
              apply Finset.sum_congr rfl
              intro i _
              exact integral_finsetSum Finset.univ fun j _ ↦
                ((hintegrable i j).const_mul (a i)).mul_const (a j)
    _ = (1 / 2 : ℝ) * ∫ p : ℝ × ℝ,
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
          uniformSineFeatureTrigonometricFiveDensity a p.1 *
            uniformSineFeatureTrigonometricFiveDensity a p.2 ∂ν.prod ν := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with p
          exact hfactor p
    _ = (1 / 2 : ℝ) * ∫ p : ℝ × ℝ,
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
          uniformSineFeatureTrigonometricFiveDensity a p.1 *
            uniformSineFeatureTrigonometricFiveDensity a p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
          rfl

/-- The explicit diagonal five-test limit is positive definite. -/
theorem posDef_diagonalGaussianChordReferenceFiveTestMatrixLimit :
    Matrix.PosDef diagonalGaussianChordReferenceFiveTestMatrixLimit := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact posSemidef_diagonalGaussianChordReferenceFiveTestMatrixLimit.isHermitian
  · intro a ha
    simp only [star_trivial]
    rw [dotProduct_mulVec_diagonalGaussianChordReferenceFiveTestMatrixLimit_eq_expQuadratic]
    apply mul_pos (by norm_num)
    let Q : ℝ := ∫ p : ℝ × ℝ,
      Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
        uniformSineFeatureTrigonometricFiveDensity a p.1 *
          uniformSineFeatureTrigonometricFiveDensity a p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)
    have hQnonneg : 0 ≤ Q := by
      have hmatrix : 0 ≤ dotProduct a
          (Matrix.mulVec diagonalGaussianChordReferenceFiveTestMatrixLimit a) := by
        simpa only [star_trivial] using
          (posSemidef_diagonalGaussianChordReferenceFiveTestMatrixLimit.dotProduct_mulVec_nonneg a)
      rw [dotProduct_mulVec_diagonalGaussianChordReferenceFiveTestMatrixLimit_eq_expQuadratic]
        at hmatrix
      dsimp only [Q]
      nlinarith [hmatrix]
    apply lt_of_le_of_ne hQnonneg
    intro hQzero
    have hdensity_zero : uniformSineFeatureCompactTrigonometricFiveDensity a = 0 := by
      apply uniformSineFeatureCompactTrigonometricFiveDensity_eq_zero_of_expQuadratic_eq_zero
      simpa only [Q] using hQzero.symm
    exact uniformSineFeatureCompactTrigonometricFiveDensity_ne_zero a ha hdensity_zero

/-- The explicit diagonal five-test limit determinant is strictly positive. -/
theorem det_diagonalGaussianChordReferenceFiveTestMatrixLimit_pos :
    0 < diagonalGaussianChordReferenceFiveTestMatrixLimit.det :=
  posDef_diagonalGaussianChordReferenceFiveTestMatrixLimit.det_pos

/-- A positive width-independent normalized five-test determinant floor holds
at every sufficiently large diagonal width. -/
theorem exists_pos_eventually_diagonalGaussianChordReferenceFiveTest_det_lower :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℕ in atTop, d ≤
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix t t).det := by
  let D := diagonalGaussianChordReferenceFiveTestMatrixLimit.det
  have hD : 0 < D := det_diagonalGaussianChordReferenceFiveTestMatrixLimit_pos
  refine ⟨D / 2, by positivity, ?_⟩
  apply eventually_diagonalGaussianChordReferenceFiveTest_det_lower_of_limit_det_lt
  dsimp only [D]
  linarith

end

end MMNNTrain
