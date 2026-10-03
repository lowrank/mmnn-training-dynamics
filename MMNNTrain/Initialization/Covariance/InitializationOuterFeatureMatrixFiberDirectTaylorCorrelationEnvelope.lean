import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorCoefficient
import MMNNTrain.Initialization.Fields.Uniform.InitializationOuterFeatureTaylor
import MMNNTrain.Model.Operators.OuterCovarianceUpperBound

/-!
Deterministic row-local envelopes for direct-Taylor correlations.

The estimate reuses the existing Taylor remainder bound and the unit `L²`
bound for an outer sine feature.  It is a pointwise envelope only: no
probability estimate for the envelope, and no covariance lower bound, is
asserted here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A direct-Taylor correlation is bounded by the norm of the source function
plus any available normalized-`L²` Taylor remainder bound. -/
theorem abs_sourceTaylorCorrelation_le_of_norm_sub
    {f : ℝ → ℝ} (hf : MemLp f 2 normalizedIntervalMeasure) (M : ℕ)
    (g : Lp ℝ 2 normalizedIntervalMeasure) {C : ℝ}
    (hC : ‖hf.toLp f - sourcePolynomialTestL2 (sourceTaylorPolynomial f M)‖ ≤ C) :
    |sourceTaylorCorrelation f M g| ≤ (‖hf.toLp f‖ + C) * ‖g‖ := by
  let F : Lp ℝ 2 normalizedIntervalMeasure := hf.toLp f
  let P : Lp ℝ 2 normalizedIntervalMeasure :=
    sourcePolynomialTestL2 (sourceTaylorPolynomial f M)
  have hFP : ‖F - P‖ ≤ C := by
    simpa only [F, P] using hC
  have hcorrelation : sourceTaylorCorrelation f M g = inner ℝ P g := by
    rfl
  rw [hcorrelation]
  calc
    |inner ℝ P g| = |inner ℝ (P - F) g + inner ℝ F g| := by
      rw [← inner_add_left]
      congr 2
      abel
    _ ≤ |inner ℝ (P - F) g| + |inner ℝ F g| := abs_add_le _ _
    _ ≤ ‖P - F‖ * ‖g‖ + ‖F‖ * ‖g‖ := by
      gcongr
      · exact abs_real_inner_le_norm _ _
      · exact abs_real_inner_le_norm _ _
    _ = (‖F‖ + ‖P - F‖) * ‖g‖ := by ring
    _ = (‖F‖ + ‖F - P‖) * ‖g‖ := by rw [norm_sub_rev]
    _ ≤ (‖F‖ + C) * ‖g‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [add_comm] using add_le_add_left hFP ‖F‖

/-- A normalized-`L²` Taylor remainder bounds the error made when replacing a
literal source correlation by the correlation of the actual source function. -/
theorem abs_sourceTaylorCorrelation_sub_inner_le_of_norm_sub
    {f : ℝ → ℝ} (hf : MemLp f 2 normalizedIntervalMeasure) (M : ℕ)
    (g : Lp ℝ 2 normalizedIntervalMeasure) {C : ℝ}
    (hC : ‖hf.toLp f - sourcePolynomialTestL2 (sourceTaylorPolynomial f M)‖ ≤ C) :
    |sourceTaylorCorrelation f M g - inner ℝ (hf.toLp f) g| ≤ C * ‖g‖ := by
  let F : Lp ℝ 2 normalizedIntervalMeasure := hf.toLp f
  let P : Lp ℝ 2 normalizedIntervalMeasure :=
    sourcePolynomialTestL2 (sourceTaylorPolynomial f M)
  have hFP : ‖F - P‖ ≤ C := by
    simpa only [F, P] using hC
  have hcorrelation : sourceTaylorCorrelation f M g = inner ℝ P g := by
    rfl
  rw [hcorrelation, ← inner_sub_left, ← Real.norm_eq_abs]
  calc
    ‖inner ℝ (P - F) g‖ ≤ ‖P - F‖ * ‖g‖ := norm_inner_le_norm _ _
    _ = ‖F - P‖ * ‖g‖ := by rw [norm_sub_rev]
    _ ≤ C * ‖g‖ := mul_le_mul_of_nonneg_right hFP (norm_nonneg _)

/-- The direct-Taylor correlation of an outer sine feature has the explicit
factorial derivative-envelope bound. -/
theorem abs_sourceTaylorCorrelation_outerFeature_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (M : ℕ) (g : Lp ℝ 2 normalizedIntervalMeasure) :
    |sourceTaylorCorrelation (outerFeature fixed trainable k) M g| ≤
      (1 + outerFeatureDerivativeEnvelope fixed trainable k (M + 1) / M.factorial) * ‖g‖ := by
  have hTaylor := norm_sub_outerFeature_sourceTaylorPolynomialTestL2_le
    fixed trainable k M
  have hnorm : ‖(outerFeature_memLpTwo fixed trainable k).toLp
      (outerFeature fixed trainable k)‖ ≤ 1 := by
    simpa only [outerFeatureL2] using norm_outerFeatureL2_le_one fixed trainable k
  calc
    |sourceTaylorCorrelation (outerFeature fixed trainable k) M g| ≤
        (‖(outerFeature_memLpTwo fixed trainable k).toLp
          (outerFeature fixed trainable k)‖ +
          outerFeatureDerivativeEnvelope fixed trainable k (M + 1) / M.factorial) * ‖g‖ :=
      abs_sourceTaylorCorrelation_le_of_norm_sub
        (outerFeature_memLpTwo fixed trainable k) M g hTaylor
    _ ≤ (1 + outerFeatureDerivativeEnvelope fixed trainable k (M + 1) / M.factorial) *
          ‖g‖ := by
      apply mul_le_mul_of_nonneg_right
      · exact add_le_add_left hnorm _
      · exact norm_nonneg _

/-- The direct-Taylor correlation of an outer feature differs from its actual
`L²` correlation by at most its explicit factorial Taylor-remainder bound. -/
theorem abs_sourceTaylorCorrelation_outerFeature_sub_inner_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (M : ℕ) (g : Lp ℝ 2 normalizedIntervalMeasure) :
    |sourceTaylorCorrelation (outerFeature fixed trainable k) M g -
        inner ℝ ((outerFeature_memLpTwo fixed trainable k).toLp
          (outerFeature fixed trainable k)) g| ≤
      (outerFeatureDerivativeEnvelope fixed trainable k (M + 1) / M.factorial) * ‖g‖ := by
  exact abs_sourceTaylorCorrelation_sub_inner_le_of_norm_sub
    (outerFeature_memLpTwo fixed trainable k) M g
    (norm_sub_outerFeature_sourceTaylorPolynomialTestL2_le fixed trainable k M)

namespace RealTrigPolynomial

/-- The deterministic local envelope for one literal direct-Taylor
correlation on a complete outer-row fiber. -/
def outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) : ℝ :=
  (1 + outerFeatureDerivativeEnvelope
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))))).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))))).2
      k (M + 1) / M.factorial) * ‖target.centeredTargetL2Basis i‖

/-- The literal row-local direct-Taylor correlation is bounded by its named
deterministic complete-row envelope. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorCorrelation_le_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    |target.outerFeatureMatrixFiberDirectTaylorCorrelation e M i k p| ≤
      target.outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope e M i k p := by
  unfold outerFeatureMatrixFiberDirectTaylorCorrelation
  unfold outerFeatureMatrixFiberDirectTaylorCorrelationEnvelope
  exact abs_sourceTaylorCorrelation_outerFeature_le _ _ k M _

end RealTrigPolynomial

end

end MMNNTrain
