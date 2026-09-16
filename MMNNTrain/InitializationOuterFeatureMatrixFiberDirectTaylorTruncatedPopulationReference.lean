import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorConditionalLaw
import MMNNTrain.InitializationOuterFeatureMatrixFiberOuterWeightTruncationTail
import Mathlib.MeasureTheory.Integral.Prod

/-!
The unconditional reference associated with the row-truncated direct-Taylor
fiber mean.

The reference below is the canonical Bochner integral of the actual
common-environment-dependent truncated fiber mean.  The Fubini statements
make it a genuine expectation when their joint-integrability premise holds.
Establishing that integrability, a positive determinant, or concentration of
the random fiber mean remains a separate analytic task.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The deterministic two-by-two canonical integral of the actual row-
truncated direct-Taylor fiber mean over the initialization law. -/
def initializationOuterFeatureMatrixFiberDirectTaylorTruncatedPopulationReference
    (target : RealTrigPolynomial) (n r M : ℕ) (W : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ∫ z,
    target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
      (outerFeatureMatrixEnvironmentTuple n r z) M
      (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))

/-- The reference entry is, by definition, the unconditional integral of the
random truncated fiber mean. -/
theorem initializationOuterFeatureMatrixFiberDirectTaylorTruncatedPopulationReference_apply
    (target : RealTrigPolynomial) (n r M : ℕ) (W : ℝ) (i j : Fin 2) :
    initializationOuterFeatureMatrixFiberDirectTaylorTruncatedPopulationReference
      target n r M W i j =
      ∫ z, target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
        (outerFeatureMatrixEnvironmentTuple n r z) M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  rfl

/-- The random truncated fiber mean is measurable under the initialization
law.  This does not assert that it is integrable. -/
theorem measurable_initializationOuterFeatureMatrixFiberDirectTaylorTruncatedMean_apply
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (W : ℝ) (i j : Fin 2) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
        (outerFeatureMatrixEnvironmentTuple n r z) M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j) := by
  apply (measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
    target M i j (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)
      (measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W)).comp
  unfold outerFeatureMatrixEnvironmentTuple
  exact measurable_pi_lambda _ fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)

/-- Joint integrability of the complete row sum transfers to integrability of
the random truncated fiber mean. -/
theorem integrable_initializationOuterFeatureMatrixFiberDirectTaylorTruncatedMean_apply_of_uncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (W : ℝ) (i j : Fin 2)
    (hintegrable : Integrable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
          p.1 M (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) p.2 i j)
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r)).prod (outerFeatureMatrixFiberRowMeasure n r))) :
    Integrable (fun z : InitializationCoordinate n r → ℝ ↦
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
        (outerFeatureMatrixEnvironmentTuple n r z) M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := outerFeatureMatrixEnvironmentTuple n r
  let ν := outerFeatureMatrixFiberRowMeasure n r
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure ν := by
    dsimp [ν]
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let f : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
    fun p ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
      p.1 M (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) p.2 i j
  have hE : Measurable E := by
    dsimp [E, outerFeatureMatrixEnvironmentTuple]
    exact measurable_pi_lambda _ fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)
  have hf : Integrable f ((μ.map E).prod ν) := by
    simpa only [f, μ, E, ν] using hintegrable
  have hleft : Integrable (fun e ↦ ∫ rows, f (e, rows) ∂ν) (μ.map E) :=
    hf.integral_prod_left
  simpa only [Function.comp_def, f, μ, E, ν,
    outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean] using hleft.comp_measurable hE

/-- Under the displayed joint-integrability hypothesis, the deterministic
reference is the expectation of the actual initialized truncated row sum. -/
theorem initializationDirectTaylorTruncatedPopulationReference_apply_eq_integral_rowSum_of_uncurry
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (W : ℝ) (i j : Fin 2)
    (hintegrable : Integrable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
          p.1 M (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) p.2 i j)
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r)).prod (outerFeatureMatrixFiberRowMeasure n r))) :
    initializationOuterFeatureMatrixFiberDirectTaylorTruncatedPopulationReference
      target n r M W i j =
      ∫ z, target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
        (outerFeatureMatrixEnvironmentTuple n r z) M
        (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)
        (initializationOuterFeatureMatrix n r z) i j
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := outerFeatureMatrixEnvironmentTuple n r
  let R := initializationOuterFeatureMatrix n r
  let ν := outerFeatureMatrixFiberRowMeasure n r
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure ν := by
    dsimp [ν]
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let f : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
    fun p ↦ target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedRowSum
      p.1 M (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) p.2 i j
  have hE : Measurable E := by
    dsimp [E, outerFeatureMatrixEnvironmentTuple]
    exact measurable_pi_lambda _ fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)
  have hR : Measurable R := by
    simpa only [R] using measurable_initializationOuterFeatureMatrix n r
  have hrowmap : μ.map R = ν := by
    simpa only [μ, R, ν, outerFeatureMatrixFiberRowMeasure] using
      initialization_outerFeatureMatrix_map_eq_pi_rowPair n r
  have hjoint : μ.map (fun z ↦ (E z, R z)) = (μ.map E).prod ν := by
    calc
      μ.map (fun z ↦ (E z, R z)) = (μ.map E).prod (μ.map R) :=
        (initialization_outerFeatureMatrix_indepFun_environment n r).symm.map_prod_eq_prod_map_map
          hE.aemeasurable hR.aemeasurable
      _ = (μ.map E).prod ν := by rw [hrowmap]
  have hf : Integrable f ((μ.map E).prod ν) := by
    simpa only [f, μ, E, ν] using hintegrable
  have hfmap : AEStronglyMeasurable f (μ.map (fun z ↦ (E z, R z))) := by
    rw [hjoint]
    exact hf.aestronglyMeasurable
  have hmean : Measurable (fun e : (Finset.univ \
      initializationOuterFeatureCoordinates n r : Finset (InitializationCoordinate n r)) → ℝ ↦
      target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
        e M (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j) :=
    measurable_outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
      target M i j (outerFeatureMatrixFiberOuterWeightRowGoodSet r W)
        (measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W)
  unfold initializationOuterFeatureMatrixFiberDirectTaylorTruncatedPopulationReference
  change (∫ z, target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
      (E z) M (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j ∂μ) =
    ∫ z, f (E z, R z) ∂μ
  calc
    ∫ z, target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
        (E z) M (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j ∂μ =
        ∫ e, target.outerFeatureMatrixFiberDirectTaylorGramEntryTruncatedMean
          e M (outerFeatureMatrixFiberOuterWeightRowGoodSet r W) i j ∂μ.map E :=
      (MeasureTheory.integral_map hE.aemeasurable hmean.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂(μ.map E).prod ν := by
      exact (MeasureTheory.integral_prod f hf).symm
    _ = ∫ p, f p ∂μ.map (fun z ↦ (E z, R z)) := by rw [hjoint]
    _ = ∫ z, f (E z, R z) ∂μ := by
      exact MeasureTheory.integral_map (hE.prodMk hR).aemeasurable hfmap

end RealTrigPolynomial

end

end MMNNTrain
