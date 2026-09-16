import MMNNTrain.InitializationNearIdentityTwoRowWidthWitness
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestActualGramRawWitness
import MMNNTrain.TargetCenteredFourierCorrelation

/-!
The two-row near-identity witness for the bounded centered-target Gram.

The first row is the constant source feature and the second realizes one
nonzero centered Fourier correlation.  The literal Gram is the product of a
two-column analysis minor with its transpose; its determinant is therefore
strictly positive as soon as that correlation is nonzero.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- A literal initialized row coefficient is the source integral of its
decoded outer feature. -/
theorem outerFeatureMatrixFiberRowTestCoefficient_initialized_eq_integral
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (row : Fin n)
    (test : ℝ → ℝ) :
    outerFeatureMatrixFiberRowTestCoefficient
      (outerFeatureMatrixEnvironmentTuple n r z) row
      (initializationOuterFeatureMatrix n r z row) test =
      ∫ x, initialOuterFeatureFromEnvironment (nonAmplitudeEnvironmentTuple n r z) row x * test x
        ∂normalizedIntervalMeasure := by
  unfold outerFeatureMatrixFiberRowTestCoefficient
  apply integral_congr_ae
  filter_upwards with x
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
  rw [← outerFeatureMatrixReassembly_environment_rows_eq z]
  rw [outerFeatureMatrixEnvironmentTuple_outerFeatureMatrixReassembly]
  rw [initializationOuterFeatureMatrix_outerFeatureMatrixReassembly]
  rw [outerFeature_outerFeatureMatrixReassembly]

/-- The two active columns of the literal width-extended target analysis. -/
def nearIdentityTwoRowTargetBasisTestAnalysisMinor
    (target : RealTrigPolynomial) (m s : ℕ) (mode : NearIdentityTwoRowMode)
    (k : ℕ) (epsilon : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i row ↦
    (Real.sqrt ((2 + m : ℕ) : ℝ))⁻¹ *
      outerFeatureMatrixFiberRowTestCoefficient
        (outerFeatureMatrixEnvironmentTuple (2 + m) (1 + s)
          (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon))
        (Fin.castAdd m row)
        (initializationOuterFeatureMatrix (2 + m) (1 + s)
          (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon)
          (Fin.castAdd m row))
        (target.centeredTargetL2BasisRepresentative i)

/-- Added zero witness rows have zero centered-target source coefficient. -/
theorem outerFeatureMatrixFiberRowTestCoefficient_nearIdentityTwoRow_extra_eq_zero
    (target : RealTrigPolynomial) (m s : ℕ) (mode : NearIdentityTwoRowMode)
    (k : ℕ) (epsilon : ℝ) (i : Fin 2) (row : Fin m) :
    outerFeatureMatrixFiberRowTestCoefficient
      (outerFeatureMatrixEnvironmentTuple (2 + m) (1 + s)
        (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon))
      (Fin.natAdd 2 row)
      (initializationOuterFeatureMatrix (2 + m) (1 + s)
        (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon)
        (Fin.natAdd 2 row))
      (target.centeredTargetL2BasisRepresentative i) = 0 := by
  rw [outerFeatureMatrixFiberRowTestCoefficient_initialized_eq_integral]
  rw [show (fun x ↦ initialOuterFeatureFromEnvironment
      (nonAmplitudeEnvironmentTuple (2 + m) (1 + s)
        (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon))
      (Fin.natAdd 2 row) x * target.centeredTargetL2BasisRepresentative i x) =
      fun _ ↦ 0 by
        funext x
        rw [initialOuterFeature_nearIdentityTwoRowWidthWitnessSample_extra]
        ring]
  simp

/-- The literal raw target Gram is the Gram matrix of its first two analysis
columns; every later witness row is zero. -/
theorem initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_nearIdentityTwoRow
    (target : RealTrigPolynomial) (m s : ℕ) (mode : NearIdentityTwoRowMode)
    (k : ℕ) (epsilon : ℝ) :
    target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
      (2 + m) (1 + s) (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon) =
      nearIdentityTwoRowTargetBasisTestAnalysisMinor target m s mode k epsilon *
        (nearIdentityTwoRowTargetBasisTestAnalysisMinor target m s mode k epsilon).transpose := by
  ext i j
  simp only [initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix,
    outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix,
    outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum,
    outerFeatureMatrixFiberTargetBasisTestGramEntrySummand, Matrix.mul_apply,
    Matrix.transpose_apply, nearIdentityTwoRowTargetBasisTestAnalysisMinor]
  rw [Fin.sum_univ_add]
  simp [outerFeatureMatrixFiberRowTestCoefficient_nearIdentityTwoRow_extra_eq_zero]

/-- The constant witness row has its literal normalized constant coefficient. -/
theorem nearIdentityTwoRowTargetBasisTestAnalysisMinor_zero_zero
    (target : RealTrigPolynomial) (m s : ℕ) (mode : NearIdentityTwoRowMode)
    (k : ℕ) (epsilon : ℝ) :
    nearIdentityTwoRowTargetBasisTestAnalysisMinor target m s mode k epsilon 0 0 =
      (Real.sqrt ((2 + m : ℕ) : ℝ))⁻¹ := by
  rw [nearIdentityTwoRowTargetBasisTestAnalysisMinor]
  rw [outerFeatureMatrixFiberRowTestCoefficient_initialized_eq_integral]
  rw [show (fun x ↦ initialOuterFeatureFromEnvironment
      (nonAmplitudeEnvironmentTuple (2 + m) (1 + s)
        (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon))
      (Fin.castAdd m (0 : Fin 2)) x * target.centeredTargetL2BasisRepresentative 0 x) =
      fun _ ↦ 1 by
        funext x
        rw [initialOuterFeature_nearIdentityTwoRowWidthWitnessSample_zero]
        simp [centeredTargetL2BasisRepresentative]]
  rw [normalized_integral_one]
  ring

/-- The constant witness row is orthogonal to the centered target direction. -/
theorem nearIdentityTwoRowTargetBasisTestAnalysisMinor_one_zero
    (target : RealTrigPolynomial) (m s : ℕ) (mode : NearIdentityTwoRowMode)
    (k : ℕ) (epsilon : ℝ) :
    nearIdentityTwoRowTargetBasisTestAnalysisMinor target m s mode k epsilon 1 0 = 0 := by
  rw [nearIdentityTwoRowTargetBasisTestAnalysisMinor]
  rw [outerFeatureMatrixFiberRowTestCoefficient_initialized_eq_integral]
  rw [show (fun x ↦ initialOuterFeatureFromEnvironment
      (nonAmplitudeEnvironmentTuple (2 + m) (1 + s)
        (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon))
      (Fin.castAdd m (0 : Fin 2)) x * target.centeredTargetL2BasisRepresentative 1 x) =
      fun x ↦ target.eval x - target.cosine 0 by
        funext x
        rw [initialOuterFeature_nearIdentityTwoRowWidthWitnessSample_zero]
        simp [centeredTargetL2BasisRepresentative]]
  rw [target.normalized_integral_centeredTarget_eq_zero]
  ring

/-- A nonzero cosine correlation makes the nonconstant witness coefficient
nonzero. -/
theorem nearIdentityTwoRowTargetBasisTestAnalysisMinor_cosine_one_one_ne_zero
    (target : RealTrigPolynomial) (m s : ℕ) (k : ℕ) (epsilon : ℝ)
    (hcorrelation :
      (∫ x, (target.eval x - target.cosine 0) *
        nearIdentityOuterFeature (Real.pi / 2) (nearIdentityTwoRowOuterFrequency k) epsilon x
          ∂normalizedIntervalMeasure) ≠ 0) :
    nearIdentityTwoRowTargetBasisTestAnalysisMinor target m s .cosine k epsilon 1 1 ≠ 0 := by
  rw [nearIdentityTwoRowTargetBasisTestAnalysisMinor]
  rw [outerFeatureMatrixFiberRowTestCoefficient_initialized_eq_integral]
  rw [show (fun x ↦ initialOuterFeatureFromEnvironment
      (nonAmplitudeEnvironmentTuple (2 + m) (1 + s)
        (nearIdentityTwoRowWidthWitnessSample m s .cosine k epsilon))
      (Fin.castAdd m (1 : Fin 2)) x * target.centeredTargetL2BasisRepresentative 1 x) =
      fun x ↦ (target.eval x - target.cosine 0) *
        nearIdentityOuterFeature (Real.pi / 2) (nearIdentityTwoRowOuterFrequency k) epsilon x by
        funext x
        rw [initialOuterFeature_nearIdentityTwoRowWidthWitnessSample_one]
        simp [nearIdentityTwoRowModePhase, centeredTargetL2BasisRepresentative]
        ring]
  exact mul_ne_zero (by positivity) hcorrelation

/-- A nonzero sine correlation makes the nonconstant witness coefficient
nonzero. -/
theorem nearIdentityTwoRowTargetBasisTestAnalysisMinor_sine_one_one_ne_zero
    (target : RealTrigPolynomial) (m s : ℕ) (k : ℕ) (epsilon : ℝ)
    (hcorrelation :
      (∫ x, (target.eval x - target.cosine 0) *
        nearIdentityOuterFeature 0 (nearIdentityTwoRowOuterFrequency k) epsilon x
          ∂normalizedIntervalMeasure) ≠ 0) :
    nearIdentityTwoRowTargetBasisTestAnalysisMinor target m s .sine k epsilon 1 1 ≠ 0 := by
  rw [nearIdentityTwoRowTargetBasisTestAnalysisMinor]
  rw [outerFeatureMatrixFiberRowTestCoefficient_initialized_eq_integral]
  rw [show (fun x ↦ initialOuterFeatureFromEnvironment
      (nonAmplitudeEnvironmentTuple (2 + m) (1 + s)
        (nearIdentityTwoRowWidthWitnessSample m s .sine k epsilon))
      (Fin.castAdd m (1 : Fin 2)) x * target.centeredTargetL2BasisRepresentative 1 x) =
      fun x ↦ (target.eval x - target.cosine 0) *
        nearIdentityOuterFeature 0 (nearIdentityTwoRowOuterFrequency k) epsilon x by
        funext x
        rw [initialOuterFeature_nearIdentityTwoRowWidthWitnessSample_one]
        simp [nearIdentityTwoRowModePhase, centeredTargetL2BasisRepresentative]
        ring]
  exact mul_ne_zero (by positivity) hcorrelation

private theorem det_nearIdentityTwoRowTargetBasisTestAnalysisMinor_ne_zero
    (target : RealTrigPolynomial) (m s : ℕ) (mode : NearIdentityTwoRowMode)
    (k : ℕ) (epsilon : ℝ)
    (h11 : nearIdentityTwoRowTargetBasisTestAnalysisMinor target m s mode k epsilon 1 1 ≠ 0) :
    (nearIdentityTwoRowTargetBasisTestAnalysisMinor target m s mode k epsilon).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  rw [nearIdentityTwoRowTargetBasisTestAnalysisMinor_zero_zero]
  rw [nearIdentityTwoRowTargetBasisTestAnalysisMinor_one_zero]
  simp only [mul_zero, sub_zero]
  exact mul_ne_zero (by positivity) h11

private theorem det_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_pos
    (target : RealTrigPolynomial) (m s : ℕ) (mode : NearIdentityTwoRowMode)
    (k : ℕ) (epsilon : ℝ)
    (h11 : nearIdentityTwoRowTargetBasisTestAnalysisMinor target m s mode k epsilon 1 1 ≠ 0) :
    0 < (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
      (2 + m) (1 + s) (nearIdentityTwoRowWidthWitnessSample m s mode k epsilon)).det := by
  rw [initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_nearIdentityTwoRow]
  rw [Matrix.det_mul, Matrix.det_transpose]
  simpa only [pow_two] using sq_pos_of_ne_zero
    (det_nearIdentityTwoRowTargetBasisTestAnalysisMinor_ne_zero target m s mode k epsilon h11)

/-- The cosine two-row witness has strictly positive literal target-Gram
determinant whenever its centered correlation is nonzero. -/
theorem det_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_cosine_pos
    (target : RealTrigPolynomial) (m s : ℕ) (k : ℕ) (epsilon : ℝ)
    (hcorrelation :
      (∫ x, (target.eval x - target.cosine 0) *
        nearIdentityOuterFeature (Real.pi / 2) (nearIdentityTwoRowOuterFrequency k) epsilon x
          ∂normalizedIntervalMeasure) ≠ 0) :
    0 < (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
      (2 + m) (1 + s) (nearIdentityTwoRowWidthWitnessSample m s .cosine k epsilon)).det := by
  apply det_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_pos
  exact nearIdentityTwoRowTargetBasisTestAnalysisMinor_cosine_one_one_ne_zero
    target m s k epsilon hcorrelation

/-- The sine two-row witness has strictly positive literal target-Gram
determinant whenever its centered correlation is nonzero. -/
theorem det_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_sine_pos
    (target : RealTrigPolynomial) (m s : ℕ) (k : ℕ) (epsilon : ℝ)
    (hcorrelation :
      (∫ x, (target.eval x - target.cosine 0) *
        nearIdentityOuterFeature 0 (nearIdentityTwoRowOuterFrequency k) epsilon x
          ∂normalizedIntervalMeasure) ≠ 0) :
    0 < (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
      (2 + m) (1 + s) (nearIdentityTwoRowWidthWitnessSample m s .sine k epsilon)).det := by
  apply det_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_pos
  exact nearIdentityTwoRowTargetBasisTestAnalysisMinor_sine_one_one_ne_zero
    target m s k epsilon hcorrelation

/-- A supported cosine two-row witness makes the deterministic bounded target
reference strictly positive. -/
theorem det_targetBasisTestPopulationReference_cosine_pos_of_witness
    {epsilon : ℝ} (target : RealTrigPolynomial) (m s : ℕ) (k : ℕ)
    (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (hcorrelation :
      (∫ x, (target.eval x - target.cosine 0) *
        nearIdentityOuterFeature (Real.pi / 2) (nearIdentityTwoRowOuterFrequency k) epsilon x
          ∂normalizedIntervalMeasure) ≠ 0) :
    0 < (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target
      (2 + m) (1 + s)).det := by
  apply det_targetBasisTestPopulationReference_pos_of_interior_rawTargetGram
    (n := 2 + m) (r := 1 + s) (target := target)
    (z := nearIdentityTwoRowWidthWitnessSample m s .cosine k epsilon)
  · omega
  · omega
  · exact nearIdentityTwoRowWidthWitnessSample_innerFrequency_mem_Ioo
      hepsilon hepsilon_one m s .cosine k
  · exact nearIdentityTwoRowWidthWitnessSample_innerPhase_mem_Ioo m s .cosine k epsilon
  · exact nearIdentityTwoRowWidthWitnessSample_outerBias_mem_Ioo m s .cosine k epsilon
  · exact det_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_cosine_pos
      target m s k epsilon hcorrelation

/-- A supported sine two-row witness makes the deterministic bounded target
reference strictly positive. -/
theorem det_targetBasisTestPopulationReference_sine_pos_of_witness
    {epsilon : ℝ} (target : RealTrigPolynomial) (m s : ℕ) (k : ℕ)
    (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (hcorrelation :
      (∫ x, (target.eval x - target.cosine 0) *
        nearIdentityOuterFeature 0 (nearIdentityTwoRowOuterFrequency k) epsilon x
          ∂normalizedIntervalMeasure) ≠ 0) :
    0 < (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target
      (2 + m) (1 + s)).det := by
  apply det_targetBasisTestPopulationReference_pos_of_interior_rawTargetGram
    (n := 2 + m) (r := 1 + s) (target := target)
    (z := nearIdentityTwoRowWidthWitnessSample m s .sine k epsilon)
  · omega
  · omega
  · exact nearIdentityTwoRowWidthWitnessSample_innerFrequency_mem_Ioo
      hepsilon hepsilon_one m s .sine k
  · exact nearIdentityTwoRowWidthWitnessSample_innerPhase_mem_Ioo m s .sine k epsilon
  · exact nearIdentityTwoRowWidthWitnessSample_outerBias_mem_Ioo m s .sine k epsilon
  · exact det_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_sine_pos
      target m s k epsilon hcorrelation

/-- An explicitly accurate selected cosine coefficient makes the deterministic
bounded target reference strictly positive. -/
theorem det_targetBasisTestPopulationReference_cosine_pos_of_small_witness
    {epsilon : ℝ} (target : RealTrigPolynomial) (m s : ℕ) (k : Fin target.degree)
    (hcos : target.cosine k.succ ≠ 0) (hepsilon : 0 < epsilon)
    (hepsilon_one : epsilon < 1)
    (hsmall : target.centeredTargetL2BasisRepresentativeEnvelope *
      (|Real.pi * ((k : ℝ) + 1)| * (epsilon ^ 2 / 6)) <
        |(1 / 2 : ℝ) * target.cosine k.succ|) :
    0 < (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target
      (2 + m) (1 + s)).det := by
  apply det_targetBasisTestPopulationReference_cosine_pos_of_witness
    target m s k hepsilon hepsilon_one
  simpa only [nearIdentityTwoRowOuterFrequency] using
    target.integral_centeredTarget_mul_nearIdentityOuterFeature_cos_ne_zero k hcos hepsilon hsmall

/-- An explicitly accurate selected sine coefficient makes the deterministic
bounded target reference strictly positive. -/
theorem det_targetBasisTestPopulationReference_sine_pos_of_small_witness
    {epsilon : ℝ} (target : RealTrigPolynomial) (m s : ℕ) (k : Fin target.degree)
    (hsin : target.sine k ≠ 0) (hepsilon : 0 < epsilon)
    (hepsilon_one : epsilon < 1)
    (hsmall : target.centeredTargetL2BasisRepresentativeEnvelope *
      (|Real.pi * ((k : ℝ) + 1)| * (epsilon ^ 2 / 6)) <
        |(1 / 2 : ℝ) * target.sine k|) :
    0 < (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target
      (2 + m) (1 + s)).det := by
  apply det_targetBasisTestPopulationReference_sine_pos_of_witness
    target m s k hepsilon hepsilon_one
  simpa only [nearIdentityTwoRowOuterFrequency] using
    target.integral_centeredTarget_mul_nearIdentityOuterFeature_sin_ne_zero k hsin hepsilon hsmall

/-- Positive centered target energy forces strict positivity of the literal
two-target population reference at every width at least two and positive rank. -/
theorem det_targetBasisTestPopulationReference_pos_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (m s : ℕ) (henergy : 0 < target.centeredTargetL2Energy) :
    0 < (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target
      (2 + m) (1 + s)).det := by
  rcases exists_nonzero_positiveCoefficient_of_centeredTargetL2Energy_pos target henergy with
    ⟨k, hcos | hsin⟩
  · obtain ⟨epsilon, hepsilon, hepsilon_one, hcorrelation⟩ :=
      target.exists_pos_lt_one_integral_centeredTarget_mul_nearIdentityOuterFeature_cos_ne_zero
        k hcos
    exact det_targetBasisTestPopulationReference_cosine_pos_of_witness
      target m s k (epsilon := epsilon) hepsilon hepsilon_one (by
        simpa only [nearIdentityTwoRowOuterFrequency] using hcorrelation)
  · obtain ⟨epsilon, hepsilon, hepsilon_one, hcorrelation⟩ :=
      target.exists_pos_lt_one_integral_centeredTarget_mul_nearIdentityOuterFeature_sin_ne_zero
        k hsin
    exact det_targetBasisTestPopulationReference_sine_pos_of_witness
      target m s k (epsilon := epsilon) hepsilon hepsilon_one (by
        simpa only [nearIdentityTwoRowOuterFrequency] using hcorrelation)

end RealTrigPolynomial

end

end MMNNTrain
