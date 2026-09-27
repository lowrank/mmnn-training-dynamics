import MMNNTrain.InitializationPostKickStrictReferenceProjectedTraceGlobalTail
import MMNNTrain.InitializationFullEntryTailRate

/-!
The manuscript-scale Chernoff calibration for the strict-reference projected
trace.  The parameter is selected from the effective-dimension bound itself,
so the half-domain is saturated at `c = 3 / (4 d)`.  The final charge estimate
keeps the manuscript's stronger `mu * d` scale explicit for ledger callers.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure :=
  ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

private instance : SecondCountableTopology (Lp ℝ 2 normalizedIntervalMeasure) := by
  infer_instance

/-- The Chernoff parameter that saturates the trace half-domain for trace
bound `2 * dimensionBound`. -/
noncomputable def initializationPostKickStrictReferenceProjectedTraceChernoffParameter
    (dimensionBound : ℝ) : ℝ :=
  3 / (4 * dimensionBound)

/-- The threshold calibrated against the strict-reference projected trace
with trace bound `2 * dimensionBound`. -/
noncomputable def initializationPostKickStrictReferenceProjectedTraceLogThreshold
    (n : ℕ) (dimensionBound exponent : ℝ) : ℝ :=
  (8 * dimensionBound / 3) *
    (exponent * Real.log (Real.log (n : ℝ)) + 1 / 2)

/-- At this Chernoff parameter and threshold, the exponent is exactly the
inverse-logarithmic exponent `exponent`. -/
theorem initializationPostKickStrictReferenceProjectedTraceLogThreshold_exp
    {n : ℕ} {dimensionBound exponent : ℝ}
    (hdimension : 0 < dimensionBound) (hlog : 1 < Real.log (n : ℝ)) :
    Real.exp
        (-(initializationPostKickStrictReferenceProjectedTraceChernoffParameter
            dimensionBound *
          initializationPostKickStrictReferenceProjectedTraceLogThreshold
            n dimensionBound exponent / 2) +
          initializationPostKickStrictReferenceProjectedTraceChernoffParameter
            dimensionBound * (2 * dimensionBound) / 3) =
      logarithmicTailTolerance n exponent := by
  have hdimension_ne : dimensionBound ≠ 0 := ne_of_gt hdimension
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog
  have hcalibration :
      -(initializationPostKickStrictReferenceProjectedTraceChernoffParameter
          dimensionBound *
        initializationPostKickStrictReferenceProjectedTraceLogThreshold
          n dimensionBound exponent / 2) +
        initializationPostKickStrictReferenceProjectedTraceChernoffParameter
          dimensionBound * (2 * dimensionBound) / 3 =
        -(exponent * Real.log (Real.log (n : ℝ))) := by
    unfold initializationPostKickStrictReferenceProjectedTraceChernoffParameter
      initializationPostKickStrictReferenceProjectedTraceLogThreshold
    field_simp [hdimension_ne]
    ring
  rw [hcalibration]
  unfold logarithmicTailTolerance
  rw [Real.rpow_def_of_pos hlog_pos (-exponent)]
  congr 1
  ring

/-- The literal strict-complement energy event has inverse-logarithmic
probability at the effective-dimension-calibrated threshold.  Positivity of
the dimension bound is needed because the selected Chernoff parameter is
`3 / (4 * dimensionBound)`. -/
theorem
    InitializationPostFirstKickStrictReferenceCondition.measure_projectedTraceTail_le_logarithmic
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hdimension : 0 < dimensionBound) (exponent : ℝ)
    (hlog : 1 < Real.log (n : ℝ)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent (M := M)
        (fun e high ↦ condition.referenceFeatureMap e high) tau (mu / 2) (by linarith)
        (initializationPostKickStrictReferenceProjectedTraceLogThreshold
          n dimensionBound exponent)) ≤
      ENNReal.ofReal (logarithmicTailTolerance n exponent) := by
  have htraceHalf :
      initializationPostKickStrictReferenceProjectedTraceChernoffParameter
        dimensionBound * (2 * dimensionBound) / 3 ≤ 1 / 2 := by
    have htraceEq :
        initializationPostKickStrictReferenceProjectedTraceChernoffParameter
          dimensionBound * (2 * dimensionBound) / 3 = 1 / 2 := by
      unfold initializationPostKickStrictReferenceProjectedTraceChernoffParameter
      field_simp [ne_of_gt hdimension]
      ring
    exact htraceEq.le
  have hmain := condition.measure_strictComplement_energy_le_exp hn
    (initializationPostKickStrictReferenceProjectedTraceLogThreshold
      n dimensionBound exponent)
    (initializationPostKickStrictReferenceProjectedTraceChernoffParameter dimensionBound)
    (by unfold initializationPostKickStrictReferenceProjectedTraceChernoffParameter
        positivity)
    htraceHalf
  calc
    _ ≤ ENNReal.ofReal (Real.exp
        (-(initializationPostKickStrictReferenceProjectedTraceChernoffParameter
            dimensionBound *
          initializationPostKickStrictReferenceProjectedTraceLogThreshold
            n dimensionBound exponent / 2) +
          initializationPostKickStrictReferenceProjectedTraceChernoffParameter
            dimensionBound * (2 * dimensionBound) / 3)) := hmain
    _ = ENNReal.ofReal (logarithmicTailTolerance n exponent) := by
      rw [initializationPostKickStrictReferenceProjectedTraceLogThreshold_exp
        hdimension hlog]

/-- The ridge-scaled threshold charge is exactly the effective-dimension
product times the logarithmic confidence factor. -/
theorem initializationPostKickStrictReferenceProjectedTraceLogThreshold_ridgeCharge_eq
    (n : ℕ) (mu dimensionBound exponent : ℝ) :
    mu * initializationPostKickStrictReferenceProjectedTraceLogThreshold
        n dimensionBound exponent =
      (8 / 3) * (mu * dimensionBound) *
        (exponent * Real.log (Real.log (n : ℝ)) + 1 / 2) := by
  unfold initializationPostKickStrictReferenceProjectedTraceLogThreshold
  ring

/-- Under the manuscript product scale, the frozen ridge-energy charge is
bounded by the corresponding inverse-log scale times its explicit
`log log n` factor.  The extra factor can then be absorbed by a positive
power of `log n` using the standard logarithm-versus-power comparison. -/
theorem initializationPostKickStrictReferenceProjectedTrace_ridgeCharge_le_of_scale
    {n : ℕ} {mu dimensionBound exponent zeta delta : ℝ}
    (hexponent : 0 ≤ exponent) (hlog : 1 < Real.log (n : ℝ))
    (hscale : mu * dimensionBound ≤
      5 * (Real.log (n : ℝ)) ^ (-zeta - 2 * delta / 3)) :
    mu * initializationPostKickStrictReferenceProjectedTraceLogThreshold
        n dimensionBound exponent ≤
      (40 / 3) * (exponent * Real.log (Real.log (n : ℝ)) + 1 / 2) *
        (Real.log (n : ℝ)) ^ (-zeta - 2 * delta / 3) := by
  have hfactor :
      0 ≤ exponent * Real.log (Real.log (n : ℝ)) + 1 / 2 := by
    apply add_nonneg
    · exact mul_nonneg hexponent (Real.log_nonneg (by linarith))
    · norm_num
  rw [initializationPostKickStrictReferenceProjectedTraceLogThreshold_ridgeCharge_eq]
  calc
    (8 / 3 : ℝ) * (mu * dimensionBound) *
        (exponent * Real.log (Real.log (n : ℝ)) + 1 / 2) ≤
      (8 / 3 : ℝ) *
        (5 * (Real.log (n : ℝ)) ^ (-zeta - 2 * delta / 3)) *
        (exponent * Real.log (Real.log (n : ℝ)) + 1 / 2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hscale (by norm_num)) hfactor
    _ = (40 / 3 : ℝ) *
        (exponent * Real.log (Real.log (n : ℝ)) + 1 / 2) *
        (Real.log (n : ℝ)) ^ (-zeta - 2 * delta / 3) := by ring

/-- If the explicit `log log n` factor is absorbed by a further
`(log n)^(delta/3)`, the charge gains a strict inverse-log power.  For fixed
exponent and positive `delta`, the absorption hypothesis holds eventually;
thus this is a conditional little-o form of the manuscript-scale charge. -/
theorem initializationPostKickStrictReferenceProjectedTrace_ridgeCharge_le_of_logLogAbsorption
    {n : ℕ} {mu dimensionBound exponent zeta delta : ℝ}
    (hexponent : 0 ≤ exponent) (hlog : 1 < Real.log (n : ℝ))
    (hscale : mu * dimensionBound ≤
      5 * (Real.log (n : ℝ)) ^ (-zeta - 2 * delta / 3))
    (hlogLogAbsorption :
      exponent * Real.log (Real.log (n : ℝ)) + 1 / 2 ≤
        (Real.log (n : ℝ)) ^ (delta / 3)) :
    mu * initializationPostKickStrictReferenceProjectedTraceLogThreshold
        n dimensionBound exponent ≤
      (40 / 3) * (Real.log (n : ℝ)) ^ (-zeta - delta / 3) := by
  have hbase : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog
  have hcharge :=
    initializationPostKickStrictReferenceProjectedTrace_ridgeCharge_le_of_scale
      hexponent hlog hscale
  have hproduct :
      (exponent * Real.log (Real.log (n : ℝ)) + 1 / 2) *
          (Real.log (n : ℝ)) ^ (-zeta - 2 * delta / 3) ≤
        (Real.log (n : ℝ)) ^ (delta / 3) *
          (Real.log (n : ℝ)) ^ (-zeta - 2 * delta / 3) :=
    mul_le_mul_of_nonneg_right hlogLogAbsorption
      (Real.rpow_nonneg hbase.le _)
  calc
    mu * initializationPostKickStrictReferenceProjectedTraceLogThreshold
        n dimensionBound exponent ≤
      (40 / 3) * (exponent * Real.log (Real.log (n : ℝ)) + 1 / 2) *
        (Real.log (n : ℝ)) ^ (-zeta - 2 * delta / 3) := hcharge
    _ = (40 / 3 : ℝ) *
        ((exponent * Real.log (Real.log (n : ℝ)) + 1 / 2) *
          (Real.log (n : ℝ)) ^ (-zeta - 2 * delta / 3)) := by ring
    _ ≤ (40 / 3 : ℝ) *
        ((Real.log (n : ℝ)) ^ (delta / 3) *
          (Real.log (n : ℝ)) ^ (-zeta - 2 * delta / 3)) :=
      mul_le_mul_of_nonneg_left hproduct (by norm_num)
    _ = (40 / 3 : ℝ) *
        (Real.log (n : ℝ)) ^ (delta / 3 + (-zeta - 2 * delta / 3)) := by
      rw [← Real.rpow_add hbase]
    _ = (40 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (-zeta - delta / 3) := by
      rw [show delta / 3 + (-zeta - 2 * delta / 3) = -zeta - delta / 3 by ring]

end

end MMNNTrain
