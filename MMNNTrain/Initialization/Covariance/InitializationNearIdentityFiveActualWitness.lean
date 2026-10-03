import MMNNTrain.Initialization.Covariance.InitializationNearIdentityFiveAnalysis

/-!
An actual five-output initialization sample for the near-identity witness.

At width five and hidden rank one, one compact inner frequency `epsilon` and
one Gaussian hidden weight `epsilon⁻¹` realize the deterministic curve used
by the five-mode analysis.  The remaining coordinates select the constant,
first, and second real Fourier modes through outer phases and weights.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The five outer frequencies in the bounded Fourier witness. -/
def nearIdentityFiveOuterFrequency (k : Fin 5) : ℝ :=
  ![0, Real.pi, Real.pi, 2 * Real.pi, 2 * Real.pi] k

/-- The outer phase changes sine into cosine in the even Fourier rows. -/
def nearIdentityFiveOuterPhase (k : Fin 5) : ℝ :=
  ![Real.pi / 2, Real.pi / 2, 0, Real.pi / 2, 0] k

/-- A raw initialization point whose first hidden coordinate is
`sin (epsilon * x) / epsilon`. -/
def nearIdentityFiveWitnessSample (epsilon : ℝ) :
    InitializationCoordinate 5 1 → ℝ
  | .innerFrequency _ => epsilon
  | .innerPhase _ => 0
  | .outerWeight k _ => nearIdentityFiveOuterFrequency k
  | .outerBias k => nearIdentityFiveOuterPhase k
  | .outputBias => 0
  | .outputAmplitude _ => 0
  | .hiddenBias _ => 0
  | .hiddenWeight _ j => if j = 0 then epsilon⁻¹ else 0

/-- The actual decoded outer feature of the witness is exactly the
near-identity feature selected by its row. -/
theorem initialOuterFeature_nearIdentityFiveWitnessSample (epsilon : ℝ)
    (k : Fin 5) (x : ℝ) :
    initialOuterFeatureFromEnvironment
        (nonAmplitudeEnvironmentTuple 5 1 (nearIdentityFiveWitnessSample epsilon)) k x =
      nearIdentityOuterFeature (nearIdentityFiveOuterPhase k)
        (nearIdentityFiveOuterFrequency k) epsilon x := by
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
  unfold outerFeature outerPhase hiddenCurve hiddenCoordinate innerFeature
  simp [decodeInitialization, nearIdentityFiveWitnessSample,
    nearIdentityOuterFeature, nearIdentityHidden,
    div_eq_mul_inv]
  ring

/-- The Fourier row approached by the `k`th near-identity feature. -/
def nearIdentityFiveIdealOuterFeature (k : Fin 5) (x : ℝ) : ℝ :=
  Real.sin (nearIdentityFiveOuterPhase k + nearIdentityFiveOuterFrequency k * x)

/-- The ideal row selected by the witness is the corresponding bounded
unscaled Fourier mode. -/
theorem nearIdentityFiveIdealOuterFeature_eq_trigonometricFiveUnscaledMode
    (k : Fin 5) (x : ℝ) :
    nearIdentityFiveIdealOuterFeature k x =
      trigonometricFiveUnscaledMode k x := by
  fin_cases k <;>
    simp [nearIdentityFiveOuterPhase, nearIdentityFiveOuterFrequency,
      nearIdentityFiveIdealOuterFeature, trigonometricFiveUnscaledMode,
      trigonometricFiveUnscaledScale, trigonometricFiveTest,
      Real.sin_pi_div_two]
  · rw [show Real.pi / 2 + Real.pi * x =
      Real.pi * x + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
  · rw [show Real.pi / 2 + 2 * Real.pi * x =
      Real.pi * x * 2 + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
    congr 1
    ring
  · congr 1
    ring

/-- Each source-analysis coefficient of the actual witness is its
near-identity feature coefficient, with the literal width-five normalization.
-/
theorem sourceTrigonometricFiveAnalysisCoefficient_nearIdentityFiveWitnessSample
    (epsilon : ℝ) (j k : Fin 5) :
    sourceTrigonometricFiveAnalysisCoefficient
        (nonAmplitudeEnvironmentTuple 5 1 (nearIdentityFiveWitnessSample epsilon)) j k =
      (Real.sqrt 5)⁻¹ *
        ∫ x, nearIdentityOuterFeature (nearIdentityFiveOuterPhase k)
          (nearIdentityFiveOuterFrequency k) epsilon x * trigonometricFiveTest j x
          ∂normalizedIntervalMeasure := by
  unfold sourceTrigonometricFiveAnalysisCoefficient
  rw [show (fun x ↦ sourceInitialAmplitudeCoordinateFunction
      (nonAmplitudeEnvironmentTuple 5 1 (nearIdentityFiveWitnessSample epsilon)) none k x *
        trigonometricFiveTest j x) =
      fun x ↦ (Real.sqrt 5)⁻¹ *
        (initialOuterFeatureFromEnvironment
          (nonAmplitudeEnvironmentTuple 5 1 (nearIdentityFiveWitnessSample epsilon)) k x *
          trigonometricFiveTest j x) by
        funext x
        unfold sourceInitialAmplitudeCoordinateFunction
        ring,
    integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [initialOuterFeature_nearIdentityFiveWitnessSample]

end

end MMNNTrain
