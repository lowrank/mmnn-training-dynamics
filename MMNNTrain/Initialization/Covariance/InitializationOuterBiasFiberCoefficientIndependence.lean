import MMNNTrain.Initialization.Covariance.InitializationOuterBiasFiberFiveCoefficient

/-!
Independent five-mode coefficient rows on a fixed outer-bias fiber.

For each frozen non-bias environment, a row coefficient is a measurable
function of only its own independent full-period phase coordinate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The `k`-th five-mode coefficient on a fixed outer-bias fiber, viewed as a
function of its one phase coordinate. -/
def outerBiasFiberTrigonometricFiveCoefficient {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (j : Fin 5) (k : Fin n) (phi : ℝ) : ℝ :=
  ∫ x, (Real.sqrt (n : ℝ))⁻¹ *
    Real.sin (phi + outerBiasFiberPhaseOffset e k x) * trigonometricFiveTest j x
      ∂normalizedIntervalMeasure

/-- The row-local fiber coefficient agrees with the actual reassembled
five-mode coefficient. -/
theorem sourceTrigonometricFiveAnalysisCoefficient_outerBiasFiber_eq_rowCoefficient
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (b : Fin n → ℝ) (j : Fin 5) (k : Fin n) :
    sourceTrigonometricFiveAnalysisCoefficient
      (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) j k =
      outerBiasFiberTrigonometricFiveCoefficient e j k (b k) := by
  rw [sourceTrigonometricFiveAnalysisCoefficient_outerBiasFiberReassembly]
  rfl

/-- Each row-local coefficient is measurable in its single phase coordinate. -/
theorem measurable_outerBiasFiberTrigonometricFiveCoefficient
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (j : Fin 5) (k : Fin n) :
    Measurable (outerBiasFiberTrigonometricFiveCoefficient e j k) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  unfold outerBiasFiberTrigonometricFiveCoefficient
  have hoffset : Measurable (outerBiasFiberPhaseOffset e k) := by
    unfold outerBiasFiberPhaseOffset
    fun_prop
  have hjoint : Measurable (fun px : ℝ × ℝ ↦
      (Real.sqrt (n : ℝ))⁻¹ *
        Real.sin (px.1 + outerBiasFiberPhaseOffset e k px.2) *
          trigonometricFiveTest j px.2) := by
    exact (measurable_const.mul
      (Real.continuous_sin.measurable.comp
        (measurable_fst.add (hoffset.comp measurable_snd)))).mul
      ((continuous_trigonometricFiveTest j).measurable.comp measurable_snd)
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

/-- On every fixed non-bias fiber, the actual five-mode row coefficients are
jointly independent under the exact product phase law. -/
theorem iIndepFun_sourceTrigonometricFiveAnalysisCoefficient_outerBiasFiber
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (j : Fin 5) :
    iIndepFun
      (fun k b ↦ sourceTrigonometricFiveAnalysisCoefficient
        (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) j k)
      (Measure.pi fun _ : Fin n => fullPeriodUniformMeasure) := by
  have h := iIndepFun_pi (μ := fun _ : Fin n => fullPeriodUniformMeasure)
    (X := fun k phi ↦ outerBiasFiberTrigonometricFiveCoefficient e j k phi)
    (fun k ↦ (measurable_outerBiasFiberTrigonometricFiveCoefficient e j k).aemeasurable)
  refine h.congr ?_
  intro k
  filter_upwards with b
  exact (sourceTrigonometricFiveAnalysisCoefficient_outerBiasFiber_eq_rowCoefficient e b j k).symm

/-- On every fixed non-bias fiber, the five-mode Gram summands are jointly
independent under the exact product phase law. -/
theorem iIndepFun_sourceTrigonometricFiveAnalysisCoefficient_mul_outerBiasFiber
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (j l : Fin 5) :
    iIndepFun
      (fun k b ↦ sourceTrigonometricFiveAnalysisCoefficient
          (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) j k *
        sourceTrigonometricFiveAnalysisCoefficient
          (nonAmplitudeEnvironmentTuple n r (outerBiasFiberReassembly n r e b)) l k)
      (Measure.pi fun _ : Fin n => fullPeriodUniformMeasure) := by
  have h := iIndepFun_pi (μ := fun _ : Fin n => fullPeriodUniformMeasure)
    (X := fun k phi ↦ outerBiasFiberTrigonometricFiveCoefficient e j k phi *
      outerBiasFiberTrigonometricFiveCoefficient e l k phi)
    (fun k ↦ (measurable_outerBiasFiberTrigonometricFiveCoefficient e j k).mul
      (measurable_outerBiasFiberTrigonometricFiveCoefficient e l k) |>.aemeasurable)
  refine h.congr ?_
  intro k
  filter_upwards with b
  rw [sourceTrigonometricFiveAnalysisCoefficient_outerBiasFiber_eq_rowCoefficient,
    sourceTrigonometricFiveAnalysisCoefficient_outerBiasFiber_eq_rowCoefficient]

end

end MMNNTrain
