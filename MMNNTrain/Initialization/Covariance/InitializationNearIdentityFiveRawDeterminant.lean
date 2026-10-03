import MMNNTrain.Initialization.Covariance.InitializationNearIdentityFiveActualWitness
import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveMatrixDeterminantStability
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveGramRank
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveGramRawWitness

/-!
Determinant stability for the near-identity five-row raw witness.

The actual width-five, rank-one sample has a square source-analysis matrix.
This file transfers its explicit Fourier coefficient error to that matrix;
the remaining goal is to select one small positive scale inside the finite
determinant-stability neighborhood.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Each selected near-identity outer row has the same explicit source-test
coefficient error as its ideal Fourier mode. -/
theorem abs_integral_nearIdentityFiveOuterFeature_sub_ideal_mul_trigonometricFiveTest_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (j k : Fin 5) :
    |(∫ x, nearIdentityOuterFeature (nearIdentityFiveOuterPhase k)
        (nearIdentityFiveOuterFrequency k) epsilon x * trigonometricFiveTest j x
        ∂normalizedIntervalMeasure) -
        ∫ x, nearIdentityFiveIdealOuterFeature k x * trigonometricFiveTest j x
          ∂normalizedIntervalMeasure| ≤
      2 * (|nearIdentityFiveOuterFrequency k| * (epsilon ^ 2 / 6)) := by
  simp_rw [nearIdentityFiveIdealOuterFeature_eq_trigonometricFiveUnscaledMode]
  fin_cases k
  · simpa [nearIdentityFiveOuterPhase, nearIdentityFiveOuterFrequency,
      trigonometricFiveUnscaledMode, trigonometricFiveUnscaledScale,
      trigonometricFiveTest] using
      (abs_integral_nearIdentityOuterFeature_sub_cos_mul_trigonometricFiveTest_le
        (omega := 0) hepsilon j)
  · simpa [nearIdentityFiveOuterPhase, nearIdentityFiveOuterFrequency,
      trigonometricFiveUnscaledMode, trigonometricFiveUnscaledScale,
      trigonometricFiveTest] using
      (abs_integral_nearIdentityOuterFeature_sub_cos_mul_trigonometricFiveTest_le
        (omega := Real.pi) hepsilon j)
  · simpa [nearIdentityFiveOuterPhase, nearIdentityFiveOuterFrequency,
      trigonometricFiveUnscaledMode, trigonometricFiveUnscaledScale,
      trigonometricFiveTest] using
      (abs_integral_nearIdentityOuterFeature_sub_sin_mul_trigonometricFiveTest_le
        (omega := Real.pi) hepsilon j)
  · have hcos : ∀ x : ℝ, Real.cos (2 * Real.pi * x) =
      Real.cos (Real.pi * 2 * x) := fun x ↦ by
        congr 1
        ring
    simpa [nearIdentityFiveOuterPhase, nearIdentityFiveOuterFrequency,
      trigonometricFiveUnscaledMode, trigonometricFiveUnscaledScale,
      trigonometricFiveTest, hcos] using
      (abs_integral_nearIdentityOuterFeature_sub_cos_mul_trigonometricFiveTest_le
        (omega := 2 * Real.pi) hepsilon j)
  · have hsin : ∀ x : ℝ, Real.sin (2 * Real.pi * x) =
      Real.sin (Real.pi * 2 * x) := fun x ↦ by
        congr 1
        ring
    simpa [nearIdentityFiveOuterPhase, nearIdentityFiveOuterFrequency,
      trigonometricFiveUnscaledMode, trigonometricFiveUnscaledScale,
      trigonometricFiveTest, hsin] using
      (abs_integral_nearIdentityOuterFeature_sub_sin_mul_trigonometricFiveTest_le
        (omega := 2 * Real.pi) hepsilon j)

/-- The ideal witness rows have the expected diagonal source analysis. -/
theorem integral_nearIdentityFiveIdealOuterFeature_mul_trigonometricFiveTest
    (j k : Fin 5) :
    (∫ x, nearIdentityFiveIdealOuterFeature k x * trigonometricFiveTest j x
      ∂normalizedIntervalMeasure) =
      if k = j then trigonometricFiveUnscaledScale k else 0 := by
  simp_rw [nearIdentityFiveIdealOuterFeature_eq_trigonometricFiveUnscaledMode]
  exact integral_trigonometricFiveUnscaledMode_mul_test k j

/-- The diagonal ideal matrix is the normalized source analysis of the ideal
five Fourier rows. -/
theorem trigonometricFiveIdealAnalysisMatrix_apply_eq_integral
    (normalization : ℝ) (j k : Fin 5) :
    trigonometricFiveIdealAnalysisMatrix normalization j k = normalization *
      ∫ x, nearIdentityFiveIdealOuterFeature k x * trigonometricFiveTest j x
        ∂normalizedIntervalMeasure := by
  rw [trigonometricFiveIdealAnalysisMatrix, Matrix.diagonal_apply,
    integral_nearIdentityFiveIdealOuterFeature_mul_trigonometricFiveTest]
  by_cases h : j = k
  · subst k
    simp
  · have h' : k ≠ j := Ne.symm h
    simp [h, h']

/-- Positive normalization makes the diagonal ideal analysis matrix have
strictly positive determinant. -/
theorem trigonometricFiveIdealAnalysisMatrix_det_pos {normalization : ℝ}
    (hnormalization : 0 < normalization) :
    0 < (trigonometricFiveIdealAnalysisMatrix normalization).det := by
  rw [trigonometricFiveIdealAnalysisMatrix, Matrix.det_diagonal]
  apply Finset.prod_pos
  intro j _
  exact mul_pos hnormalization (trigonometricFiveUnscaledScale_pos j)

/-- The actual raw source-analysis coefficient is within the explicit
near-identity Fourier error of its ideal diagonal value. -/
theorem abs_sourceTrigonometricFiveAnalysisCoefficient_nearIdentityFiveWitnessSample_sub_ideal
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (j k : Fin 5) :
    |sourceTrigonometricFiveAnalysisCoefficient
        (nonAmplitudeEnvironmentTuple 5 1 (nearIdentityFiveWitnessSample epsilon)) j k -
        trigonometricFiveIdealAnalysisMatrix (Real.sqrt 5)⁻¹ j k| ≤
      (Real.sqrt 5)⁻¹ *
        (2 * (|nearIdentityFiveOuterFrequency k| * (epsilon ^ 2 / 6))) := by
  rw [sourceTrigonometricFiveAnalysisCoefficient_nearIdentityFiveWitnessSample,
    trigonometricFiveIdealAnalysisMatrix_apply_eq_integral]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt 5)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_nearIdentityFiveOuterFeature_sub_ideal_mul_trigonometricFiveTest_le
      hepsilon j k)
    (by positivity)

/-- The coefficient-error factor after pulling out `epsilon²`. -/
def nearIdentityFiveAnalysisErrorScale (k : Fin 5) : ℝ :=
  (Real.sqrt 5)⁻¹ * (2 * |nearIdentityFiveOuterFrequency k| / 6)

private theorem nearIdentityFiveAnalysisErrorScale_nonneg (k : Fin 5) :
    0 ≤ nearIdentityFiveAnalysisErrorScale k := by
  unfold nearIdentityFiveAnalysisErrorScale
  positivity

/-- A finite nonempty family of positive radii has one common smaller positive radius. -/
theorem exists_pos_lt_all_finite {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hpos : ∀ a, 0 < f a) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ a, epsilon < f a := by
  classical
  let S : Finset ℝ := Finset.univ.image f
  have hS : S.Nonempty := by
    let a : α := Classical.choice inferInstance
    exact ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  have hmin : 0 < S.min' hS := by
    rw [Finset.lt_min'_iff]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hpos a
  refine ⟨S.min' hS / 2, div_pos hmin (by norm_num), ?_⟩
  intro a
  have hle : S.min' hS ≤ f a :=
    Finset.min'_le S (f a) (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  exact (half_lt_self hmin).trans_le hle

/-- A sufficiently small positive near-identity scale places every actual
source-analysis entry inside any given positive finite stability radius. -/
theorem exists_pos_lt_one_finiteFiveMatrixEntrywiseClose_nearIdentityFiveWitnessSample
    (rho : Matrix (Fin 5) (Fin 5) ℝ) (hrho : ∀ j k, 0 < rho j k) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 ∧
      finiteFiveMatrixEntrywiseClose (trigonometricFiveIdealAnalysisMatrix (Real.sqrt 5)⁻¹)
        (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisMatrix
          (nonAmplitudeEnvironmentTuple 5 1 (nearIdentityFiveWitnessSample epsilon))) rho := by
  let radius : Fin 5 × Fin 5 → ℝ := fun p ↦
    min 1 (rho p.1 p.2 / (1 + nearIdentityFiveAnalysisErrorScale p.2))
  have hradius : ∀ p, 0 < radius p := by
    intro p
    dsimp only [radius]
    apply lt_min
    · norm_num
    · exact div_pos (hrho p.1 p.2)
        (add_pos_of_pos_of_nonneg zero_lt_one (nearIdentityFiveAnalysisErrorScale_nonneg p.2))
  obtain ⟨epsilon, hepsilon, hepsilon_radius⟩ :=
    exists_pos_lt_all_finite radius hradius
  refine ⟨epsilon, hepsilon, ?_, ?_⟩
  · exact lt_of_lt_of_le (hepsilon_radius (0, 0)) (min_le_left _ _)
  · intro j k
    have hepsilon_radius_jk := hepsilon_radius (j, k)
    have hepsilon_ratio : epsilon <
        rho j k / (1 + nearIdentityFiveAnalysisErrorScale k) :=
      lt_of_lt_of_le hepsilon_radius_jk (min_le_right _ _)
    have hden : 0 < 1 + nearIdentityFiveAnalysisErrorScale k :=
      add_pos_of_pos_of_nonneg zero_lt_one (nearIdentityFiveAnalysisErrorScale_nonneg k)
    have hmul : epsilon * (1 + nearIdentityFiveAnalysisErrorScale k) < rho j k :=
      (lt_div_iff₀ hden).mp hepsilon_ratio
    have hepsilon_one : epsilon < 1 :=
      lt_of_lt_of_le hepsilon_radius_jk (min_le_left _ _)
    have hsq : epsilon ^ 2 ≤ epsilon := by nlinarith [hepsilon.le, hepsilon_one.le]
    have hscale : nearIdentityFiveAnalysisErrorScale k * epsilon < rho j k := by
      calc
        nearIdentityFiveAnalysisErrorScale k * epsilon ≤
            epsilon * (1 + nearIdentityFiveAnalysisErrorScale k) := by
              nlinarith [mul_nonneg hepsilon.le (nearIdentityFiveAnalysisErrorScale_nonneg k)]
        _ < rho j k := hmul
    change |sourceTrigonometricFiveAnalysisCoefficient
        (nonAmplitudeEnvironmentTuple 5 1 (nearIdentityFiveWitnessSample epsilon)) j k -
        trigonometricFiveIdealAnalysisMatrix (Real.sqrt 5)⁻¹ j k| < rho j k
    calc
      _ ≤ (Real.sqrt 5)⁻¹ *
          (2 * (|nearIdentityFiveOuterFrequency k| * (epsilon ^ 2 / 6))) :=
        abs_sourceTrigonometricFiveAnalysisCoefficient_nearIdentityFiveWitnessSample_sub_ideal
          hepsilon j k
      _ = nearIdentityFiveAnalysisErrorScale k * epsilon ^ 2 := by
        unfold nearIdentityFiveAnalysisErrorScale
        ring
      _ ≤ nearIdentityFiveAnalysisErrorScale k * epsilon :=
        mul_le_mul_of_nonneg_left hsq (nearIdentityFiveAnalysisErrorScale_nonneg k)
      _ < rho j k := hscale

/-- The actual width-five, rank-one witness has strictly positive raw
trigonometric row-Gram determinant at one interior near-identity scale. -/
theorem
    exists_pos_lt_one_rawRowGram_det_nearIdentityFiveWitnessSample :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 ∧
      0 < (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
        (nonAmplitudeEnvironmentTuple 5 1 (nearIdentityFiveWitnessSample epsilon))).det := by
  have hnormalization : 0 < (Real.sqrt 5)⁻¹ := by positivity
  have hideal : 0 < (trigonometricFiveIdealAnalysisMatrix (Real.sqrt 5)⁻¹).det :=
    trigonometricFiveIdealAnalysisMatrix_det_pos hnormalization
  obtain ⟨rho, hrho, hstable⟩ :=
    exists_finiteFiveMatrixEntrywiseClose_det_lower_half_of_det_pos _ hideal
  obtain ⟨epsilon, hepsilon, hepsilon_one, hclose⟩ :=
    exists_pos_lt_one_finiteFiveMatrixEntrywiseClose_nearIdentityFiveWitnessSample rho hrho
  refine ⟨epsilon, hepsilon, hepsilon_one, ?_⟩
  have hmatrix : 0 < (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisMatrix
      (nonAmplitudeEnvironmentTuple 5 1 (nearIdentityFiveWitnessSample epsilon))).det :=
    lt_of_lt_of_le (half_pos hideal)
      (hstable _ hclose)
  rw [RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram_eq_matrix_mul_transpose,
    Matrix.det_mul, Matrix.det_transpose]
  exact mul_pos hmatrix hmatrix

/-- The literal width-five, rank-one initialization law has a strictly
positive canonical five-mode population-reference determinant. -/
theorem det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_nearIdentityWitness :
    0 < (initializationOuterFeatureMatrixFiberFivePopulationReference 5 1).det := by
  obtain ⟨epsilon, hepsilon, hepsilon_one, hdet⟩ :=
    exists_pos_lt_one_rawRowGram_det_nearIdentityFiveWitnessSample
  apply det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_interior_rowGram
    (n := 5) (r := 1) (z := nearIdentityFiveWitnessSample epsilon)
    (by norm_num) (by norm_num)
  · intro j
    simp [nearIdentityFiveWitnessSample]
    exact ⟨by linarith, hepsilon_one⟩
  · intro j
    simp [nearIdentityFiveWitnessSample]
  · intro k
    have hhalf : -Real.pi < Real.pi / 2 ∧ Real.pi / 2 < Real.pi := by
      constructor <;> nlinarith [Real.pi_pos]
    have hzero : -Real.pi < 0 ∧ 0 < Real.pi := by
      constructor <;> linarith [Real.pi_pos]
    fin_cases k
    · change -Real.pi < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
      exact hhalf
    · change -Real.pi < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
      exact hhalf
    · change -Real.pi < 0 ∧ 0 < Real.pi
      exact hzero
    · change -Real.pi < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
      exact hhalf
    · change -Real.pi < 0 ∧ 0 < Real.pi
      exact hzero
  · exact hdet

end

end MMNNTrain
