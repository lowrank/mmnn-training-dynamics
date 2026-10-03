import MMNNTrain.Initialization.Covariance.InitializationNearIdentityFiveRawDeterminant

/-!
The near-identity raw witness embedded at every width `5 + m` and rank
`1 + s`.  The first five output rows carry the Fourier witness; every extra
output row is identically zero.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Extend the five-row near-identity witness by zero outer rows and zero
extra hidden coordinates. -/
def nearIdentityFiveWidthWitnessSample (m s : ℕ) (epsilon : ℝ) :
    InitializationCoordinate (5 + m) (1 + s) → ℝ
  | .innerFrequency _ => epsilon
  | .innerPhase _ => 0
  | .outerWeight k i =>
      Fin.addCases
        (fun l ↦ Fin.addCases (fun _ ↦ nearIdentityFiveOuterFrequency l) (fun _ ↦ 0) i)
        (fun _ ↦ 0) k
  | .outerBias k => Fin.addCases nearIdentityFiveOuterPhase (fun _ ↦ 0) k
  | .outputBias => 0
  | .outputAmplitude _ => 0
  | .hiddenBias _ => 0
  | .hiddenWeight i j =>
      Fin.addCases
        (fun _ ↦ Fin.addCases
          (fun l ↦ Fin.cases epsilon⁻¹ (fun _ ↦ 0) l)
          (fun _ ↦ 0) j)
        (fun _ ↦ 0) i

/-- The first five decoded outer features in the extended witness are the
same near-identity Fourier rows as at width five. -/
theorem initialOuterFeature_nearIdentityFiveWidthWitnessSample
    (m s : ℕ) (epsilon : ℝ) (k : Fin 5) (x : ℝ) :
    initialOuterFeatureFromEnvironment
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (nearIdentityFiveWidthWitnessSample m s epsilon)) (Fin.castAdd m k) x =
      nearIdentityOuterFeature (nearIdentityFiveOuterPhase k)
        (nearIdentityFiveOuterFrequency k) epsilon x := by
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
  unfold outerFeature outerPhase hiddenCurve hiddenCoordinate innerFeature
  simp [decodeInitialization, nearIdentityFiveWidthWitnessSample,
    nearIdentityOuterFeature, nearIdentityHidden, Fin.sum_univ_succ,
    Fin.sum_univ_add, div_eq_mul_inv]
  ring

/-- Every output row added beyond the first five is identically zero. -/
theorem initialOuterFeature_nearIdentityFiveWidthWitnessSample_extra
    (m s : ℕ) (epsilon : ℝ) (k : Fin m) (x : ℝ) :
    initialOuterFeatureFromEnvironment
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (nearIdentityFiveWidthWitnessSample m s epsilon)) (Fin.natAdd 5 k) x = 0 := by
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
  unfold outerFeature outerPhase hiddenCurve hiddenCoordinate innerFeature
  simp [decodeInitialization, nearIdentityFiveWidthWitnessSample,
    Fin.sum_univ_succ, Fin.sum_univ_add]

/-- The first five source-analysis columns retain the literal width
normalization and the near-identity Fourier feature. -/
theorem sourceTrigonometricFiveAnalysisCoefficient_nearIdentityFiveWidthWitnessSample
    (m s : ℕ) (epsilon : ℝ) (j k : Fin 5) :
    sourceTrigonometricFiveAnalysisCoefficient
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (nearIdentityFiveWidthWitnessSample m s epsilon)) j (Fin.castAdd m k) =
      (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹ *
        ∫ x, nearIdentityOuterFeature (nearIdentityFiveOuterPhase k)
          (nearIdentityFiveOuterFrequency k) epsilon x * trigonometricFiveTest j x
          ∂normalizedIntervalMeasure := by
  unfold sourceTrigonometricFiveAnalysisCoefficient
  rw [show (fun x ↦ sourceInitialAmplitudeCoordinateFunction
      (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
        (nearIdentityFiveWidthWitnessSample m s epsilon)) none (Fin.castAdd m k) x *
        trigonometricFiveTest j x) =
      fun x ↦ (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹ *
        (initialOuterFeatureFromEnvironment
          (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
            (nearIdentityFiveWidthWitnessSample m s epsilon)) (Fin.castAdd m k) x *
          trigonometricFiveTest j x) by
        funext x
        unfold sourceInitialAmplitudeCoordinateFunction
        ring,
    integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [initialOuterFeature_nearIdentityFiveWidthWitnessSample]

/-- Every extra output column has zero source analysis. -/
theorem sourceTrigonometricFiveAnalysisCoefficient_nearIdentityFiveWidthWitnessSample_extra
    (m s : ℕ) (epsilon : ℝ) (j : Fin 5) (k : Fin m) :
    sourceTrigonometricFiveAnalysisCoefficient
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (nearIdentityFiveWidthWitnessSample m s epsilon)) j (Fin.natAdd 5 k) = 0 := by
  unfold sourceTrigonometricFiveAnalysisCoefficient sourceInitialAmplitudeCoordinateFunction
  rw [show (fun x ↦ (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹ *
      initialOuterFeatureFromEnvironment
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (nearIdentityFiveWidthWitnessSample m s epsilon)) (Fin.natAdd 5 k) x *
        trigonometricFiveTest j x) = fun _x ↦ 0 by
        funext x
        rw [initialOuterFeature_nearIdentityFiveWidthWitnessSample_extra]
        ring]
  simp

/-- The first five columns of the extended source-analysis matrix. -/
def nearIdentityFiveWidthWitnessAnalysisMinor (m s : ℕ) (epsilon : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun j k ↦ sourceTrigonometricFiveAnalysisCoefficient
    (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
      (nearIdentityFiveWidthWitnessSample m s epsilon)) j (Fin.castAdd m k)

/-- Zero extension leaves the source row Gram equal to the Gram of its first
five columns. -/
theorem sourceTrigonometricFiveOutputAnalysisRowGram_nearIdentityFiveWidthWitnessSample
    (m s : ℕ) (epsilon : ℝ) :
    RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (nearIdentityFiveWidthWitnessSample m s epsilon)) =
      nearIdentityFiveWidthWitnessAnalysisMinor m s epsilon *
        (nearIdentityFiveWidthWitnessAnalysisMinor m s epsilon).transpose := by
  ext i j
  simp only [RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram,
    Matrix.mul_apply, Matrix.transpose_apply, nearIdentityFiveWidthWitnessAnalysisMinor]
  rw [Fin.sum_univ_add]
  simp [sourceTrigonometricFiveAnalysisCoefficient_nearIdentityFiveWidthWitnessSample_extra]

/-- The extended five-column minor has the same explicit Fourier coefficient
error, with the literal normalization of width `5 + m`. -/
theorem abs_nearIdentityFiveWidthWitnessAnalysisMinor_sub_ideal
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (m s : ℕ) (j k : Fin 5) :
    |nearIdentityFiveWidthWitnessAnalysisMinor m s epsilon j k -
        trigonometricFiveIdealAnalysisMatrix (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹ j k| ≤
      (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹ *
        (2 * (|nearIdentityFiveOuterFrequency k| * (epsilon ^ 2 / 6))) := by
  rw [nearIdentityFiveWidthWitnessAnalysisMinor,
    sourceTrigonometricFiveAnalysisCoefficient_nearIdentityFiveWidthWitnessSample,
    trigonometricFiveIdealAnalysisMatrix_apply_eq_integral]
  rw [← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹)]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_nearIdentityFiveOuterFeature_sub_ideal_mul_trigonometricFiveTest_le
      hepsilon j k)
    (by positivity)

/-- The generic-width coefficient-error factor after pulling out `epsilon²`. -/
def nearIdentityFiveWidthWitnessAnalysisErrorScale (m : ℕ) (k : Fin 5) : ℝ :=
  (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹ * (2 * |nearIdentityFiveOuterFrequency k| / 6)

private theorem nearIdentityFiveWidthWitnessAnalysisErrorScale_nonneg (m : ℕ) (k : Fin 5) :
    0 ≤ nearIdentityFiveWidthWitnessAnalysisErrorScale m k := by
  unfold nearIdentityFiveWidthWitnessAnalysisErrorScale
  positivity

/-- Every generic-width near-identity minor enters an arbitrary positive
finite entrywise stability neighborhood at one positive scale below one. -/
theorem exists_pos_lt_one_finiteFiveMatrixEntrywiseClose_nearIdentityFiveWidthWitnessSample
    (m s : ℕ) (rho : Matrix (Fin 5) (Fin 5) ℝ) (hrho : ∀ j k, 0 < rho j k) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 ∧
      finiteFiveMatrixEntrywiseClose
        (trigonometricFiveIdealAnalysisMatrix (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹)
        (nearIdentityFiveWidthWitnessAnalysisMinor m s epsilon) rho := by
  let radius : Fin 5 × Fin 5 → ℝ := fun p ↦
    min 1 (rho p.1 p.2 / (1 + nearIdentityFiveWidthWitnessAnalysisErrorScale m p.2))
  have hradius : ∀ p, 0 < radius p := by
    intro p
    dsimp only [radius]
    apply lt_min
    · norm_num
    · exact div_pos (hrho p.1 p.2)
        (add_pos_of_pos_of_nonneg zero_lt_one
          (nearIdentityFiveWidthWitnessAnalysisErrorScale_nonneg m p.2))
  obtain ⟨epsilon, hepsilon, hepsilon_radius⟩ :=
    exists_pos_lt_all_finite radius hradius
  refine ⟨epsilon, hepsilon, ?_, ?_⟩
  · exact lt_of_lt_of_le (hepsilon_radius (0, 0)) (min_le_left _ _)
  · intro j k
    have hepsilon_radius_jk := hepsilon_radius (j, k)
    have hepsilon_ratio : epsilon <
        rho j k / (1 + nearIdentityFiveWidthWitnessAnalysisErrorScale m k) :=
      lt_of_lt_of_le hepsilon_radius_jk (min_le_right _ _)
    have hden : 0 < 1 + nearIdentityFiveWidthWitnessAnalysisErrorScale m k :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (nearIdentityFiveWidthWitnessAnalysisErrorScale_nonneg m k)
    have hmul : epsilon * (1 + nearIdentityFiveWidthWitnessAnalysisErrorScale m k) < rho j k :=
      (lt_div_iff₀ hden).mp hepsilon_ratio
    have hepsilon_one : epsilon < 1 :=
      lt_of_lt_of_le hepsilon_radius_jk (min_le_left _ _)
    have hsq : epsilon ^ 2 ≤ epsilon := by
      nlinarith [hepsilon.le, hepsilon_one.le]
    have hscale : nearIdentityFiveWidthWitnessAnalysisErrorScale m k * epsilon < rho j k := by
      calc
        nearIdentityFiveWidthWitnessAnalysisErrorScale m k * epsilon ≤
            epsilon * (1 + nearIdentityFiveWidthWitnessAnalysisErrorScale m k) := by
              nlinarith [mul_nonneg hepsilon.le
                (nearIdentityFiveWidthWitnessAnalysisErrorScale_nonneg m k)]
        _ < rho j k := hmul
    calc
      |nearIdentityFiveWidthWitnessAnalysisMinor m s epsilon j k -
          trigonometricFiveIdealAnalysisMatrix (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹ j k| ≤
          (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹ *
            (2 * (|nearIdentityFiveOuterFrequency k| * (epsilon ^ 2 / 6))) :=
        abs_nearIdentityFiveWidthWitnessAnalysisMinor_sub_ideal hepsilon m s j k
      _ = nearIdentityFiveWidthWitnessAnalysisErrorScale m k * epsilon ^ 2 := by
        unfold nearIdentityFiveWidthWitnessAnalysisErrorScale
        ring
      _ ≤ nearIdentityFiveWidthWitnessAnalysisErrorScale m k * epsilon :=
        mul_le_mul_of_nonneg_left hsq
          (nearIdentityFiveWidthWitnessAnalysisErrorScale_nonneg m k)
      _ < rho j k := hscale

/-- Every width `5 + m` and rank `1 + s` has an interior near-identity sample
with a strictly positive raw five-mode row-Gram determinant. -/
theorem exists_pos_lt_one_rawRowGram_det_nearIdentityFiveWidthWitnessSample (m s : ℕ) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 ∧
      0 < (RealTrigPolynomial.sourceTrigonometricFiveOutputAnalysisRowGram
        (nonAmplitudeEnvironmentTuple (5 + m) (1 + s)
          (nearIdentityFiveWidthWitnessSample m s epsilon))).det := by
  have hnormalization : 0 < (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹ := by positivity
  have hideal :
      0 < (trigonometricFiveIdealAnalysisMatrix (Real.sqrt ((5 + m : ℕ) : ℝ))⁻¹).det :=
    trigonometricFiveIdealAnalysisMatrix_det_pos hnormalization
  obtain ⟨rho, hrho, hstable⟩ :=
    exists_finiteFiveMatrixEntrywiseClose_det_lower_half_of_det_pos _ hideal
  obtain ⟨epsilon, hepsilon, hepsilon_one, hclose⟩ :=
    exists_pos_lt_one_finiteFiveMatrixEntrywiseClose_nearIdentityFiveWidthWitnessSample m s rho hrho
  refine ⟨epsilon, hepsilon, hepsilon_one, ?_⟩
  have hminor : 0 < (nearIdentityFiveWidthWitnessAnalysisMinor m s epsilon).det :=
    lt_of_lt_of_le (half_pos hideal) (hstable _ hclose)
  rw [sourceTrigonometricFiveOutputAnalysisRowGram_nearIdentityFiveWidthWitnessSample,
    Matrix.det_mul, Matrix.det_transpose]
  exact mul_pos hminor hminor

/-- The canonical five-mode population reference has positive determinant at
every width at least five and every positive hidden rank. -/
theorem det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_nearIdentityFiveWidth
    (m s : ℕ) :
    0 < (initializationOuterFeatureMatrixFiberFivePopulationReference (5 + m) (1 + s)).det := by
  obtain ⟨epsilon, hepsilon, hepsilon_one, hdet⟩ :=
    exists_pos_lt_one_rawRowGram_det_nearIdentityFiveWidthWitnessSample m s
  apply det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_interior_rowGram
    (n := 5 + m) (r := 1 + s) (z := nearIdentityFiveWidthWitnessSample m s epsilon)
    (by omega) (by omega)
  · intro j
    simp [nearIdentityFiveWidthWitnessSample]
    exact ⟨by linarith, hepsilon_one⟩
  · intro j
    simp [nearIdentityFiveWidthWitnessSample]
  · intro k
    have hhalf : -Real.pi < Real.pi / 2 ∧ Real.pi / 2 < Real.pi := by
      constructor <;> nlinarith [Real.pi_pos]
    have hzero : -Real.pi < 0 ∧ 0 < Real.pi := by
      constructor <;> linarith [Real.pi_pos]
    refine Fin.addCases ?_ ?_ k
    · intro l
      fin_cases l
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
    · intro l
      simpa [nearIdentityFiveWidthWitnessSample] using hzero
  · exact hdet

end

end MMNNTrain
