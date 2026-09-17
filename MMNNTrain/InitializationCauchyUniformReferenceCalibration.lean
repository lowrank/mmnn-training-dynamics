import MMNNTrain.InitializationCauchyActualReferenceRawPLCalibration

/-!
Uniform deterministic preparation for the diagonal Cauchy calibration.

The diagonal relative-band tail can be made arbitrarily small once its two
tolerances are fixed.  The reference entries themselves have a width- and
rank-uniform envelope, and the raw determinant/PL scalars are monotone in the
determinant baseline.  These are the deterministic ingredients needed to
turn a future uniform lower bound for the target-reference determinant into
one tolerance chosen before the diagonal width.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- Every deterministic two-target reference entry is bounded by one half of
the squared representative envelope, uniformly in width and hidden rank. -/
theorem abs_targetBasisTestPopulationReference_apply_le_half_envelope_sq
    (target : RealTrigPolynomial) (n r : ℕ) (i j : Fin 2) :
    |initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
      (1 / 2 : ℝ) * target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let D : ℝ := (1 / 2 : ℝ) * C ^ 2
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  unfold initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ x, ∫ y,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          target.centeredTargetL2BasisRepresentative i x *
            target.centeredTargetL2BasisRepresentative j y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure‖ ≤
        ∫ _x, D ∂normalizedIntervalMeasure := by
          apply norm_integral_le_of_norm_le (integrable_const_normalizedIntervalMeasure D)
          filter_upwards with x
          calc
            ‖∫ y,
                initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
                  target.centeredTargetL2BasisRepresentative i x *
                    target.centeredTargetL2BasisRepresentative j y
                ∂normalizedIntervalMeasure‖ ≤
                ∫ _y, D ∂normalizedIntervalMeasure := by
                  apply norm_integral_le_of_norm_le
                    (integrable_const_normalizedIntervalMeasure D)
                  filter_upwards with y
                  rw [Real.norm_eq_abs, abs_mul, abs_mul]
                  rw [abs_of_nonneg
                    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
                      n r x y)]
                  have hleft :
                      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
                        |target.centeredTargetL2BasisRepresentative i x| ≤ (1 / 2 : ℝ) * C := by
                    exact mul_le_mul
                      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
                        n r x y)
                      (target.abs_centeredTargetL2BasisRepresentative_le_envelope i x)
                      (abs_nonneg _) (by norm_num)
                  calc
                    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
                        |target.centeredTargetL2BasisRepresentative i x| *
                          |target.centeredTargetL2BasisRepresentative j y| ≤
                        ((1 / 2 : ℝ) * C) * C := by
                          exact mul_le_mul hleft
                            (target.abs_centeredTargetL2BasisRepresentative_le_envelope j y)
                            (abs_nonneg _) (mul_nonneg (by norm_num) hC)
                    _ = D := by
                      dsimp only [D]
                      ring
            _ = D := by
              rw [integral_const]
              rw [show normalizedIntervalMeasure.real Set.univ = 1 by
                rw [Measure.real, normalizedIntervalMeasure_univ]
                norm_num]
              ring
    _ = D := by
      rw [integral_const]
      rw [show normalizedIntervalMeasure.real Set.univ = 1 by
        rw [Measure.real, normalizedIntervalMeasure_univ]
        norm_num]
      ring
    _ = (1 / 2 : ℝ) * target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 := by
      rfl

/-- Raising the supplied target-reference determinant baseline can only raise
the raw direct-Taylor determinant threshold. -/
theorem directTaylorActualReferenceDeterminantThreshold_mono_baseline
    (target : RealTrigPolynomial) (n r : ℕ) {d d' tolerance epsilon : ℝ}
    (hbaseline : d ≤ d') :
    target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon ≤
      target.directTaylorActualReferenceDeterminantThreshold n r d' tolerance epsilon := by
  unfold directTaylorActualReferenceDeterminantThreshold
  linarith

/-- At nonnegative Cauchy tolerance, raising the supplied target-reference
determinant baseline can only raise the raw initial PL coefficient. -/
theorem directTaylorActualReferenceRawPLCoefficient_mono_baseline
    (target : RealTrigPolynomial) (n r : ℕ) {d d' tolerance epsilon : ℝ}
    (htolerance : 0 ≤ tolerance) (hbaseline : d ≤ d') :
    target.directTaylorActualReferenceRawPLCoefficient n r d tolerance epsilon ≤
      target.directTaylorActualReferenceRawPLCoefficient n r d' tolerance epsilon := by
  let denominator := (1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
    max 1 target.centeredTargetL2Energy
  have hdenominator : 0 < denominator := by
    dsimp only [denominator]
    have henergy := target.centeredTargetL2Energy_nonneg
    have hsum : 0 < 1 + tolerance := by linarith
    positivity
  unfold directTaylorActualReferenceRawPLCoefficient
  apply sub_le_sub_right
  exact (div_le_div_iff_of_pos_right hdenominator).mpr
    (directTaylorActualReferenceDeterminantThreshold_mono_baseline target n r hbaseline)

end RealTrigPolynomial

end

end MMNNTrain
