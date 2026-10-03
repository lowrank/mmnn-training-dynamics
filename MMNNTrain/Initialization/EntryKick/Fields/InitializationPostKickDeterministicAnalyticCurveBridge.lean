import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCurveNet
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoffIntervalIntegrable
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickFiniteDerivativeShell

/-!
# Initialized post-kick curve as a deterministic analytic sine curve

This file exposes the literal center, columns, frequencies, and phases of the
post-first-kick hidden curve.  Full entry supplies the unit-frequency,
Frobenius, and coordinate-envelope bounds needed to insert this adaptive curve
into a deterministic finite net after the net has been fixed.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Center of the initialized post-first-kick analytic hidden curve. -/
def initializationPostFirstKickAnalyticCenter {n r : ℕ}
    (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval)
      (etaKick n r expansion)).hiddenBias i)

/-- The `j`th hidden-weight column after the first kick. -/
def initializationPostFirstKickAnalyticColumn {n r : ℕ}
    (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval)
      (etaKick n r expansion)).hiddenWeight i j)

/-- Frequencies of the initialized analytic representation. -/
def initializationPostFirstKickAnalyticFrequency {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) : Fin n → ℝ :=
  (decodeInitialization z).1.innerFrequency

/-- Phases of the initialized analytic representation. -/
def initializationPostFirstKickAnalyticPhase {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) : Fin n → ℝ :=
  (decodeInitialization z).1.innerPhase

/-- The literal initialized hidden curve is pointwise the analytic sine curve
with the decoded frequencies/phases and the post-kick bias/weight columns. -/
theorem initializationPostFirstKickHiddenCurveContinuousMap_eq_analyticSineCurve
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (x : ℝ) :
    initializationPostFirstKickHiddenCurveContinuousMap target expansion z x =
      fun i ↦ analyticSineCurve
        (initializationPostFirstKickAnalyticCenter target expansion z)
        (initializationPostFirstKickAnalyticColumn target expansion z)
        (initializationPostFirstKickAnalyticFrequency z)
        (initializationPostFirstKickAnalyticPhase z) x i := by
  funext i
  simp [initializationPostFirstKickHiddenCurveContinuousMap_apply,
    hiddenCurve, hiddenCoordinate, innerFeature, analyticSineCurve, affineSine,
    initializationPostFirstKickAnalyticCenter,
    initializationPostFirstKickAnalyticColumn,
    initializationPostFirstKickAnalyticFrequency,
    initializationPostFirstKickAnalyticPhase, mul_comm]

/-- Full entry transfers the probability-one unit-frequency support to the
analytic representation. -/
theorem fullEntryEvent_initializationPostFirstKickAnalyticFrequency_abs_le_one
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    ∀ j, |initializationPostFirstKickAnalyticFrequency z j| ≤ 1 := by
  intro j
  apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
  exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
    (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)

/-- Each post-kick analytic column has the coordinatewise full-entry cap. -/
theorem fullEntryEvent_initializationPostFirstKickAnalyticColumn_apply_abs_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ) (j : Fin n) (i : Fin r) :
    |initializationPostFirstKickAnalyticColumn target expansion z j i| ≤
      postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion := by
  exact fullEntryEvent_abs_populationGradientStep_hiddenWeight_le
    B A W H (etaKick n r expansion) hB hA hW z hz target i j

/-- The post-kick analytic center obeys the same coordinate cap. -/
theorem fullEntryEvent_initializationPostFirstKickAnalyticCenter_apply_abs_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ) (i : Fin r) :
    |initializationPostFirstKickAnalyticCenter target expansion z i| ≤
      postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion := by
  exact fullEntryEvent_abs_populationGradientStep_hiddenBias_le
    B A W H (etaKick n r expansion) hB hA hW z hz target i

/-- Full entry gives a literal Frobenius bound for the post-kick analytic
columns.  The unsimplified square-root form is convenient for entropy
certificates and avoids any positivity side conditions beyond the entry caps. -/
theorem fullEntryEvent_initializationPostFirstKickAnalyticColumn_frobenius_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ) :
    analyticSineColumnFrobeniusNorm
        (initializationPostFirstKickAnalyticColumn target expansion z) ≤
      Real.sqrt ((n : ℝ) * (r : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper
          n r B A W H target expansion ^ 2) := by
  let P := postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  have hP : 0 ≤ P :=
    postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  have hcolumn (j : Fin n) :
      ‖initializationPostFirstKickAnalyticColumn target expansion z j‖ ^ 2 ≤
        (r : ℝ) * P ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc
      ∑ i, ‖initializationPostFirstKickAnalyticColumn
          target expansion z j i‖ ^ 2 ≤ ∑ _i : Fin r, P ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hP).2
          (fullEntryEvent_initializationPostFirstKickAnalyticColumn_apply_abs_le
            B A W H hB hA hW z hz target expansion j i)
      _ = (r : ℝ) * P ^ 2 := by simp
  unfold analyticSineColumnFrobeniusNorm
  apply Real.sqrt_le_sqrt
  calc
    ∑ j, ‖initializationPostFirstKickAnalyticColumn target expansion z j‖ ^ 2 ≤
        ∑ _j : Fin n, (r : ℝ) * P ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact hcolumn j
    _ = (n : ℝ) * (r : ℝ) * P ^ 2 := by simp [mul_assoc]

/-- Full entry also supplies the coordinate envelope used by the uniform
kernel interpolation theorem. -/
theorem fullEntryEvent_initializationPostFirstKickHiddenCurve_apply_abs_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion x : ℝ) (i : Fin r) :
    |initializationPostFirstKickHiddenCurveContinuousMap target expansion z x i| ≤
      ((n : ℝ) + 1) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion := by
  let P := postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  have hP : 0 ≤ P :=
    postFirstKickHiddenWeightCoordinateUpper_nonneg
      n r B A W H target expansion hB hA hW hH
  simp only [initializationPostFirstKickHiddenCurveContinuousMap_apply,
    hiddenCurve, hiddenCoordinate, innerFeature]
  calc
    _ ≤ |(simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)).hiddenBias i| +
        ∑ j, |Real.sin
          ((decodeInitialization z).1.innerFrequency j * x +
            (decodeInitialization z).1.innerPhase j) *
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)).hiddenWeight i j| := by
      calc
        _ ≤ |(simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion)).hiddenBias i| +
            |∑ j, (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion)).hiddenWeight i j *
                Real.sin ((decodeInitialization z).1.innerFrequency j * x +
                  (decodeInitialization z).1.innerPhase j)| := abs_add_le _ _
        _ ≤ |(simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion)).hiddenBias i| +
            ∑ j, |(simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion)).hiddenWeight i j *
                Real.sin ((decodeInitialization z).1.innerFrequency j * x +
                  (decodeInitialization z).1.innerPhase j)| :=
          add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _)
        _ = _ := by
          congr 2
          funext j
          rw [mul_comm]
    _ ≤ P + ∑ _j : Fin n, P := by
      apply add_le_add
      · exact fullEntryEvent_abs_populationGradientStep_hiddenBias_le
          B A W H (etaKick n r expansion) hB hA hW z hz target i
      · apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one _)
          (fullEntryEvent_abs_populationGradientStep_hiddenWeight_le
            B A W H (etaKick n r expansion) hB hA hW z hz target i j)
          (abs_nonneg _) (by positivity)).trans_eq (one_mul P)
    _ = ((n : ℝ) + 1) * P := by simp; ring

end

end MMNNTrain
