import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceLimit
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureTargetDensityNonzero

/-!
The diagonal limiting two-target quadratic form in radial-feature variables.

This is the finite-dimensional bookkeeping bridge between the actual limiting
reference matrix and the exponential-inner-product form treated by the tensor
strictness argument.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

namespace RealTrigPolynomial

private theorem measurable_diagonalGaussianChordReferenceLimitKernel_pair :
    Measurable (fun p : ℝ × ℝ ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ diagonalGaussianChordReferenceLimitKernel p.1 p.2) =
      fun p ↦ uniformSineFeatureGaussianWeight p.1 * uniformSineFeatureGaussianWeight p.2 *
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) / 2 by
        funext p
        exact diagonalGaussianChordReferenceLimitKernel_eq_radial_inner p.1 p.2]
  exact (((continuous_uniformSineFeatureGaussianWeight.comp continuous_fst).mul
    (continuous_uniformSineFeatureGaussianWeight.comp continuous_snd)).mul
      (Real.continuous_exp.comp (continuous_uniformSineFeatureInner.div_const 9))).div_const 2
        |>.measurable

private theorem integrable_diagonalTargetBasisTestPopulationReferenceLimit_entry
    (target : RealTrigPolynomial) (i j : Fin 2) :
    Integrable (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        target.centeredTargetL2BasisRepresentative i p.1 *
          target.centeredTargetL2BasisRepresentative j p.2)
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let D : ℝ := (1 / 2 : ℝ) * C ^ 2
  let ν : Measure ℝ := normalizedIntervalMeasure
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        target.centeredTargetL2BasisRepresentative i p.1 *
          target.centeredTargetL2BasisRepresentative j p.2) :=
    ((measurable_diagonalGaussianChordReferenceLimitKernel_pair.mul
      ((target.measurable_centeredTargetL2BasisRepresentative i).comp measurable_fst)).mul
        ((target.measurable_centeredTargetL2BasisRepresentative j).comp measurable_snd))
  refine Integrable.of_bound hmeas.aestronglyMeasurable D ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hkernel : 0 ≤ diagonalGaussianChordReferenceLimitKernel p.1 p.2 := by
    unfold diagonalGaussianChordReferenceLimitKernel
    exact div_nonneg (Real.exp_pos _).le (by norm_num)
  rw [abs_of_nonneg hkernel]
  have hkernel_le : diagonalGaussianChordReferenceLimitKernel p.1 p.2 ≤ 1 / 2 := by
    have hq : 0 ≤ uniformSineChordSqMean p.1 p.2 :=
      uniformSineChordSqMean_nonneg p.1 p.2
    unfold diagonalGaussianChordReferenceLimitKernel
    apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hleft : diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      |target.centeredTargetL2BasisRepresentative i p.1| ≤ (1 / 2 : ℝ) * C := by
    exact mul_le_mul
      hkernel_le
      (target.abs_centeredTargetL2BasisRepresentative_le_envelope i p.1)
      (abs_nonneg _) (by norm_num)
  calc
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
        |target.centeredTargetL2BasisRepresentative i p.1| *
          |target.centeredTargetL2BasisRepresentative j p.2| ≤
        ((1 / 2 : ℝ) * C) * C := by
          exact mul_le_mul hleft
            (target.abs_centeredTargetL2BasisRepresentative_le_envelope j p.2)
            (abs_nonneg _) (mul_nonneg (by norm_num) hC)
    _ = D := by
      dsimp only [D]
      ring

/-- The quadratic form of the literal diagonal limiting two-target reference
is exactly one half of the radial-free exponential kernel form. -/
theorem dotProduct_mulVec_diagonalTargetBasisTestPopulationReferenceLimit_eq_expQuadratic
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ) :
    dotProduct a (Matrix.mulVec (diagonalTargetBasisTestPopulationReferenceLimit target) a) =
      (1 / 2 : ℝ) *
        ∫ p : ℝ × ℝ,
          Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
            uniformSineFeatureTargetDensity target a p.1 *
              uniformSineFeatureTargetDensity target a p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hintegrable (i j : Fin 2) :
      Integrable (fun p : ℝ × ℝ ↦
        diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          target.centeredTargetL2BasisRepresentative i p.1 *
            target.centeredTargetL2BasisRepresentative j p.2) (ν.prod ν) := by
    simpa only [ν] using
      integrable_diagonalTargetBasisTestPopulationReferenceLimit_entry target i j
  unfold diagonalTargetBasisTestPopulationReferenceLimit
  change (∑ i, a i * ∑ j,
      (∫ p : ℝ × ℝ,
        diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          target.centeredTargetL2BasisRepresentative i p.1 *
            target.centeredTargetL2BasisRepresentative j p.2 ∂ν.prod ν) * a j) = _
  calc
    ∑ i, a i * ∑ j,
        (∫ p : ℝ × ℝ,
          diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
            target.centeredTargetL2BasisRepresentative i p.1 *
              target.centeredTargetL2BasisRepresentative j p.2 ∂ν.prod ν) * a j =
        ∑ i, ∑ j, a i *
          ((∫ p : ℝ × ℝ,
            diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
              target.centeredTargetL2BasisRepresentative i p.1 *
                target.centeredTargetL2BasisRepresentative j p.2 ∂ν.prod ν) * a j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ p : ℝ × ℝ,
        a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          target.centeredTargetL2BasisRepresentative i p.1 *
            target.centeredTargetL2BasisRepresentative j p.2) * a j ∂ν.prod ν := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ p : ℝ × ℝ, ∑ i, ∑ j,
        a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
          target.centeredTargetL2BasisRepresentative i p.1 *
            target.centeredTargetL2BasisRepresentative j p.2) * a j ∂ν.prod ν := by
          symm
          calc
            ∫ p : ℝ × ℝ, ∑ i, ∑ j,
                a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
                  target.centeredTargetL2BasisRepresentative i p.1 *
                    target.centeredTargetL2BasisRepresentative j p.2) * a j ∂ν.prod ν =
                ∑ i, ∫ p : ℝ × ℝ, ∑ j,
                  a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
                    target.centeredTargetL2BasisRepresentative i p.1 *
                      target.centeredTargetL2BasisRepresentative j p.2) * a j ∂ν.prod ν :=
              integral_finsetSum Finset.univ fun i _ ↦
                integrable_finsetSum Finset.univ fun j _ ↦
                  ((hintegrable i j).const_mul (a i)).mul_const (a j)
            _ = ∑ i, ∑ j, ∫ p : ℝ × ℝ,
                a i * (diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
                  target.centeredTargetL2BasisRepresentative i p.1 *
                    target.centeredTargetL2BasisRepresentative j p.2) * a j ∂ν.prod ν := by
              apply Finset.sum_congr rfl
              intro i _
              exact integral_finsetSum Finset.univ fun j _ ↦
                ((hintegrable i j).const_mul (a i)).mul_const (a j)
    _ = (1 / 2 : ℝ) * ∫ p : ℝ × ℝ,
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
          uniformSineFeatureTargetDensity target a p.1 *
            uniformSineFeatureTargetDensity target a p.2 ∂ν.prod ν := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with p
          rw [diagonalGaussianChordReferenceLimitKernel_eq_radial_inner]
          unfold uniformSineFeatureTargetDensity
          simp only [Fin.sum_univ_two]
          ring
    _ = (1 / 2 : ℝ) * ∫ p : ℝ × ℝ,
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
          uniformSineFeatureTargetDensity target a p.1 *
            uniformSineFeatureTargetDensity target a p.2
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
          rfl

/-- Positive centered target energy makes the diagonal limiting two-target
population reference strictly positive definite. -/
theorem posDef_diagonalTargetBasisTestPopulationReferenceLimit_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (henergy : 0 < target.centeredTargetL2Energy) :
    Matrix.PosDef (diagonalTargetBasisTestPopulationReferenceLimit target) := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact (posSemidef_diagonalTargetBasisTestPopulationReferenceLimit target).isHermitian
  · intro a ha
    simp only [star_trivial]
    rw [dotProduct_mulVec_diagonalTargetBasisTestPopulationReferenceLimit_eq_expQuadratic]
    apply mul_pos (by norm_num)
    let Q : ℝ := ∫ p : ℝ × ℝ,
      Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
        uniformSineFeatureTargetDensity target a p.1 *
          uniformSineFeatureTargetDensity target a p.2
      ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)
    have hQnonneg : 0 ≤ Q := by
      have hmatrix_nonneg :=
        (posSemidef_diagonalTargetBasisTestPopulationReferenceLimit target).dotProduct_mulVec_nonneg
          a
      simp only [star_trivial] at hmatrix_nonneg
      rw [dotProduct_mulVec_diagonalTargetBasisTestPopulationReferenceLimit_eq_expQuadratic]
        at hmatrix_nonneg
      dsimp only [Q]
      nlinarith [hmatrix_nonneg]
    apply lt_of_le_of_ne hQnonneg
    intro hQzero
    have hdensity_zero : uniformSineFeatureCompactTargetDensity target a = 0 := by
      apply uniformSineFeatureCompactTargetDensity_eq_zero_of_expQuadratic_eq_zero
      simpa only [Q] using hQzero.symm
    exact uniformSineFeatureCompactTargetDensity_ne_zero_of_centeredTargetL2Energy_pos
      target a ha henergy hdensity_zero

/-- The strict diagonal limiting reference has a positive determinant under
positive centered target energy. -/
theorem det_diagonalTargetBasisTestPopulationReferenceLimit_pos_of_centeredTargetL2Energy_pos
    (target : RealTrigPolynomial) (henergy : 0 < target.centeredTargetL2Energy) :
    0 < (diagonalTargetBasisTestPopulationReferenceLimit target).det :=
  (posDef_diagonalTargetBasisTestPopulationReferenceLimit_of_centeredTargetL2Energy_pos
    target henergy).det_pos

end RealTrigPolynomial

end

end MMNNTrain
