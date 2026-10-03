import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberReassembly
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveTestMeasurability

/-!
The actual five-mode source coefficient on a fixed outer-bias fiber.

This turns raw-coordinate reassembly into the row-local integral used by the
five-mode Gram.  It does not prove a conditional tail or population margin.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The non-amplitude environment of a reassembled outer-bias fiber is jointly
measurable in its environment and bias-vector inputs. -/
theorem measurable_outerBiasFiberReassembly_nonAmplitudeEnvironment (n r : ℕ) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterBiasCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ) ↦
        nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r p.1 p.2)) := by
  refine measurable_pi_lambda _ fun c ↦ ?_
  exact (measurable_pi_apply (c : InitializationCoordinate n r)).comp
    (measurable_outerBiasFiberReassembly n r)

/-- The actual five-mode coefficient has an explicit one-coordinate phase
formula on a fixed non-bias fiber. -/
theorem sourceTrigonometricFiveAnalysisCoefficient_outerBiasFiberReassembly
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (b : Fin n → ℝ) (j : Fin 5) (k : Fin n) :
    sourceTrigonometricFiveAnalysisCoefficient
      (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) j k =
      ∫ x, (Real.sqrt (n : ℝ))⁻¹ *
        Real.sin (b k + outerBiasFiberPhaseOffset e k x) * trigonometricFiveTest j x
        ∂normalizedIntervalMeasure := by
  unfold sourceTrigonometricFiveAnalysisCoefficient
  apply integral_congr_ae
  filter_upwards with x
  unfold sourceInitialAmplitudeCoordinateFunction
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple,
    outerFeature_outerBiasFiberReassembly]

/-- Changing phase coordinates away from row `k` leaves that row's actual
five-mode coefficient unchanged. -/
theorem sourceTrigonometricFiveAnalysisCoefficient_outerBiasFiberReassembly_eq_of_eq_at
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (b b' : Fin n → ℝ) (j : Fin 5) (k : Fin n) (h : b k = b' k) :
    sourceTrigonometricFiveAnalysisCoefficient
      (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) j k =
      sourceTrigonometricFiveAnalysisCoefficient
        (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b')) j k := by
  rw [sourceTrigonometricFiveAnalysisCoefficient_outerBiasFiberReassembly,
    sourceTrigonometricFiveAnalysisCoefficient_outerBiasFiberReassembly, h]

/-- Each actual five-mode coefficient is jointly measurable on the fixed
outer-bias fiber. -/
theorem measurable_outerBiasFiberReassembly_sourceTrigonometricFiveAnalysisCoefficient
    {n r : ℕ} (j : Fin 5) (k : Fin n) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterBiasCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ) ↦
        sourceTrigonometricFiveAnalysisCoefficient
          (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r p.1 p.2)) j k) :=
  (measurable_sourceTrigonometricFiveAnalysisCoefficient j k).comp
    (measurable_outerBiasFiberReassembly_nonAmplitudeEnvironment n r)

end

end MMNNTrain
