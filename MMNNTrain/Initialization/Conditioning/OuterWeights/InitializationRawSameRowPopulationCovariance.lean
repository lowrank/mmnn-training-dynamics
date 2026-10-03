import MMNNTrain.Initialization.Fields.Uniform.InitializationOuterPhaseOffset
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowHiddenCoordinateDifferenceGaussianPhase

/-!
The exact raw same-row population covariance profile at initialization.

This file only integrates the initially sampled outer bias and then the
initially sampled outer-weight row.  The remaining integral is over that
row's literal complementary finite environment.  In particular, this is not
an empirical covariance, a shell estimate, or an adaptive conditional law.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The squared hidden-coordinate chord energy seen by one outer-weight row,
as a function of that row's complementary initialization environment. -/
def initializationOuterWeightRowHiddenCoordinateChordSq
    (n r : ℕ) (k : Fin n) (x y : ℝ)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) : ℝ :=
  ∑ i, (outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y e i) ^ 2

/-- Removing the selected outer-bias coordinate from each phase leaves the
literal initialized outer-phase difference. -/
theorem initializationOuterPhaseOffset_sub_eq_outerPhase_sub
    {n r : ℕ} (k : Fin n) (x y : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    initializationOuterPhaseOffset k x
        (initializationOtherCoordinateTuple (.outerBias k) z) -
      initializationOuterPhaseOffset k y
        (initializationOtherCoordinateTuple (.outerBias k) z) =
      outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x -
        outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k y := by
  unfold initializationOuterPhaseOffset initializationOtherCoordinateTuple
    outerPhase hiddenCurve hiddenCoordinate
  simp only [decodeInitialization_outerBias, decodeInitialization_outerWeight,
    decodeInitialization_hiddenBias, decodeInitialization_hiddenWeight,
    decodeInitialization_innerFrequency, decodeInitialization_innerPhase,
    innerFeature]
  ring

/-- Integrating the raw outer-phase difference through its explicit
complementary-row conditional law produces the Gaussian chord factor. -/
theorem initialization_outerPhase_sub_integral_cos_div_two_eq_hiddenChord
    {n r : ℕ} (k : Fin n) (x y : ℝ) :
    (∫ z, Real.cos
      (outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x -
        outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k y) / 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))) =
      ∫ e, Real.exp (-((outerWeightVariance r : ℝ) *
        initializationOuterWeightRowHiddenCoordinateChordSq n r k x y e / 2)) / 2
      ∂Measure.map (outerWeightRowEnvironmentTuple n r k)
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := outerWeightRowEnvironmentTuple n r k
  let κ := initializationOuterWeightRowParametricLinearConditionalKernel n r k
    (outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y)
  let Y : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x -
      outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k y
  have hcond : HasCondDistrib Y X κ μ := by
    exact initialization_outerPhase_sub_hasCondDistrib_outerWeightRow n r k x y
  have hrow : Measurable (initializationOuterWeightRowVector n r k) := by
    unfold initializationOuterWeightRowVector
    exact measurable_pi_lambda _ fun i => measurable_pi_apply _
  let _ : IsProbabilityMeasure (Measure.map (initializationOuterWeightRowVector n r k) μ) :=
    Measure.isProbabilityMeasure_map hrow.aemeasurable
  let _ : IsMarkovKernel κ := by
    dsimp [κ, initializationOuterWeightRowParametricLinearConditionalKernel]
    exact Kernel.IsMarkovKernel.map _
      (measurable_outerWeightRowParametricLinearFunctional r
        (outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y)
        (measurable_outerWeightRowHiddenCoordinateDifferenceCoefficient n r k x y))
  let _ : IsProbabilityMeasure (Measure.map X μ) :=
    Measure.isProbabilityMeasure_map hcond.aemeasurable_fst
  have hF_meas : Measurable (fun p :
      ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
        Finset (InitializationCoordinate n r)) → ℝ) × ℝ => Real.cos p.2 / 2) := by
    fun_prop
  have hF_int : Integrable (fun p :
      ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
        Finset (InitializationCoordinate n r)) → ℝ) × ℝ => Real.cos p.2 / 2)
      (Measure.map X μ ⊗ₘ κ) := by
    apply Integrable.of_mem_Icc (-(1 / 2)) (1 / 2) hF_meas.aemeasurable
    filter_upwards with p
    constructor <;> nlinarith [Real.neg_one_le_cos p.2, Real.cos_le_one p.2]
  calc
    (∫ z, Real.cos
        (outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x -
          outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k y) / 2 ∂μ) =
        ∫ p, Real.cos p.2 / 2 ∂(Measure.map X μ ⊗ₘ κ) := by
          simpa only [Function.comp_apply, Y] using hcond.integral_comp hF_meas.aestronglyMeasurable
    _ = ∫ e, ∫ u, Real.cos u / 2 ∂κ e ∂Measure.map X μ := by
      exact Measure.integral_compProd hF_int
    _ = ∫ e, Real.exp (-((outerWeightVariance r : ℝ) *
        initializationOuterWeightRowHiddenCoordinateChordSq n r k x y e / 2)) / 2
        ∂Measure.map X μ := by
      apply integral_congr_ae
      filter_upwards with e
      rw [integral_div]
      rw [initializationOuterWeightRowHiddenCoordinateDifferenceConditionalKernel_integral_cos]
      rfl

/-- Exact initialized same-row feature covariance: averaging the outer bias
and its independent Gaussian row leaves one complementary-environment
integral of the hidden-coordinate chord damping factor. -/
theorem initialization_outerFeature_sameRow_population_covariance_profile
    {n r : ℕ} (k : Fin n) (x y : ℝ) :
    (∫ z, outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x *
      outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))) =
      ∫ e, Real.exp (-((outerWeightVariance r : ℝ) *
        initializationOuterWeightRowHiddenCoordinateChordSq n r k x y e / 2)) / 2
      ∂Measure.map (outerWeightRowEnvironmentTuple n r k)
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) := by
  rw [initialization_outerFeature_sameRow_correlation]
  simp_rw [initializationOuterPhaseOffset_sub_eq_outerPhase_sub]
  exact initialization_outerPhase_sub_integral_cos_div_two_eq_hiddenChord k x y

end

end MMNNTrain
