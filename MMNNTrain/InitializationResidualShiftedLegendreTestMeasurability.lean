import MMNNTrain.InitializationCompressedSourceGramMeasurability
import MMNNTrain.InitializationResidualL2FiniteTestNormConditional

/-!
Joint measurability of the affine initialized residual against the concrete
shifted-Legendre test family.

The conditional residual small-ball theorem needs only a scalar finite-test
norm to be measurable.  The ambient `Lp` residual is not used as a measurable
random variable here.  Instead, the already measurable source-column analysis
coefficients give a finite coordinate formula for every shifted-Legendre
residual test.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The finite shifted-Legendre analysis of the affine standardized initial
residual.  The first two terms are the deterministic offset, while the finite
sum is the source-amplitude contribution. -/
noncomputable def sourceInitialResidualShiftedLegendreTestAnalysis
    (target : RealTrigPolynomial) {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) : EuclideanSpace ℝ (Fin (M + 1)) :=
  (EuclideanSpace.equiv (Fin (M + 1)) ℝ).symm fun j ↦
    initialOutputBiasFromEnvironment e * inner ℝ (shiftedLegendreTestL2 j) oneL2 -
      inner ℝ (shiftedLegendreTestL2 j) target.evalL2 +
        ∑ k, xi k * sourceShiftedLegendreAnalysisCoefficient e none j k

/-- A shifted-Legendre test of a single output source column is its already
defined measurable source-column analysis coefficient. -/
theorem inner_shiftedLegendreTestL2_sourceInitialAmplitudeOutput_basisFun_eq_analysisCoefficient
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (j : Fin (M + 1)) (k : Fin n) :
    inner ℝ (shiftedLegendreTestL2 j)
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
        (EuclideanSpace.basisFun (Fin n) ℝ k)) =
      sourceShiftedLegendreAnalysisCoefficient e none j k := by
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_basisFun,
    L2.inner_def, sourceShiftedLegendreAnalysisCoefficient]
  apply integral_congr_ae
  filter_upwards [shiftedLegendreTestL2_coeFn_ae j,
    Lp.coeFn_smul (Real.sqrt (n : ℝ))⁻¹
      (outerFeatureL2 (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k),
    outerFeatureL2_coeFn_ae
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k] with x htest hsmul hfeature
  rw [htest, hsmul, Real.inner_apply, Pi.smul_apply, hfeature,
    ← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  unfold sourceInitialAmplitudeCoordinateFunction
  ring

/-- Pairing any shifted-Legendre test against the source-amplitude output is
the finite coordinate synthesis of its measurable column coefficients. -/
theorem inner_shiftedLegendreTestL2_sourceInitialAmplitudeOutput_eq_analysis
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (j : Fin (M + 1)) :
    inner ℝ (shiftedLegendreTestL2 j)
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi) =
      ∑ k, xi k * sourceShiftedLegendreAnalysisCoefficient e none j k := by
  calc
    inner ℝ (shiftedLegendreTestL2 j)
        (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e xi) =
        ∑ k, xi k * inner ℝ (shiftedLegendreTestL2 j)
          (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
            (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
      nth_rw 1 [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr xi]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right,
        EuclideanSpace.basisFun_repr]
    _ = ∑ k, xi k * sourceShiftedLegendreAnalysisCoefficient e none j k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [inner_shiftedLegendreTestL2_sourceInitialAmplitudeOutput_basisFun_eq_analysisCoefficient]

/-- The finite residual-test field for shifted-Legendre tests is exactly the
finite measurable analysis defined above. -/
theorem sourceInitialResidualL2FiniteTestField_eq_shiftedLegendreTestAnalysis
    (target : RealTrigPolynomial) {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    target.sourceInitialResidualL2FiniteTestField e (shiftedLegendreTests M) xi =
      target.sourceInitialResidualShiftedLegendreTestAnalysis e xi := by
  ext j
  change inner ℝ (shiftedLegendreTestL2 j) (target.sourceInitialResidualL2Field e xi) =
    initialOutputBiasFromEnvironment e * inner ℝ (shiftedLegendreTestL2 j) oneL2 -
      inner ℝ (shiftedLegendreTestL2 j) target.evalL2 +
        ∑ k, xi k * sourceShiftedLegendreAnalysisCoefficient e none j k
  unfold sourceInitialResidualL2Field initialResidualL2Offset
  rw [inner_add_right, inner_sub_right, inner_smul_right]
  rw [inner_shiftedLegendreTestL2_sourceInitialAmplitudeOutput_eq_analysis]

/-- The finite shifted-Legendre residual analysis is jointly measurable in
the complete non-amplitude environment and the standardized amplitude vector. -/
theorem measurable_uncurry_sourceInitialResidualShiftedLegendreTestAnalysis
    (target : RealTrigPolynomial) {n r : ℕ} (M : ℕ) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      target.sourceInitialResidualShiftedLegendreTestAnalysis (M := M) ex.1 ex.2) := by
  have hcoordinate (k : Fin n) : Measurable (fun xi : InitialAmplitudeEuclideanSpace n ↦ xi k) := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).measurable
  apply (EuclideanSpace.equiv (Fin (M + 1)) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
  refine measurable_pi_lambda _ ?_
  intro j
  apply Measurable.add
  · apply Measurable.sub
    · exact ((measurable_initialOutputBiasFromEnvironment.comp measurable_fst).mul measurable_const)
    · exact measurable_const
  · apply Finset.measurable_sum
    intro k _
    exact ((hcoordinate k).comp measurable_snd).mul
      ((measurable_sourceShiftedLegendreAnalysisCoefficient none j k).comp measurable_fst)

/-- The scalar norm of the finite shifted-Legendre residual test vector is
jointly measurable, discharging the corresponding conditional-law premise. -/
theorem measurable_uncurry_sourceInitialResidualL2FiniteTestNorm_shiftedLegendreTests
    (target : RealTrigPolynomial) {n r M : ℕ} :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      target.sourceInitialResidualL2FiniteTestNorm ex.1 (shiftedLegendreTests M) ex.2) := by
  simp_rw [sourceInitialResidualL2FiniteTestNorm_eq,
    sourceInitialResidualL2FiniteTestField_eq_shiftedLegendreTestAnalysis]
  exact
    continuous_norm.measurable.comp
      (measurable_uncurry_sourceInitialResidualShiftedLegendreTestAnalysis target M)

end RealTrigPolynomial

end

end MMNNTrain
