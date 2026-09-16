import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferencePositive
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestConditionalLaw

/-!
Strict positivity of the bounded two-target population reference from literal
initialized Gram witnesses.

The bridge identifies the Gaussian-chord reference as the initialization-law
mean of the actual bounded row Gram.  It leaves construction of a
positive-measure raw determinant event to the analytic part of the proof.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The literal bounded two-target Gram of one complete initialization. -/
def initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
    (target : RealTrigPolynomial) (n r : ℕ) (z : InitializationCoordinate n r → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  target.outerFeatureMatrixFiberTargetBasisTestGramRowSumMatrix
    (outerFeatureMatrixEnvironmentTuple n r z) (initializationOuterFeatureMatrix n r z)

/-- The raw initialized bounded target-test Gram is positive semidefinite. -/
theorem posSemidef_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
    (target : RealTrigPolynomial) (n r : ℕ) (z : InitializationCoordinate n r → ℝ) :
    (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
      n r z).PosSemidef := by
  exact posSemidef_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
    (outerFeatureMatrixEnvironmentTuple n r z) target (initializationOuterFeatureMatrix n r z)

private theorem integrable_uncurry_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) :
    Integrable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum p.1 p.2 i j)
      (((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r)).prod
        (outerFeatureMatrixFiberRowMeasure n r)) := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let B : ℝ := ∑ _k : Fin n,
    (|(Real.sqrt (n : ℝ))⁻¹| * C) * (|(Real.sqrt (n : ℝ))⁻¹| * C)
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hmeas : Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum p.1 p.2 i j) :=
    measurable_uncurry_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum target i j
  refine Integrable.of_bound hmeas.aestronglyMeasurable B ?_
  filter_upwards with p
  rw [Real.norm_eq_abs]
  exact target.abs_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum_le_envelope p.1 p.2 i j

/-- Every entry of the literal bounded target-test Gram is integrable under
the initialization law. -/
theorem integrable_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_apply
    {n r : ℕ} (target : RealTrigPolynomial) (i j : Fin 2) :
    Integrable
      (fun z ↦
        target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let E := outerFeatureMatrixEnvironmentTuple n r
  let R := initializationOuterFeatureMatrix n r
  let f : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
    fun p ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum p.1 p.2 i j
  have hE : Measurable E := by
    dsimp [E, outerFeatureMatrixEnvironmentTuple]
    exact measurable_pi_lambda _ fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)
  have hR : Measurable R := by
    simpa only [R] using measurable_initializationOuterFeatureMatrix n r
  have hf : Measurable f := by
    simpa only [f] using
      measurable_uncurry_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum target i j
  have hER : Measurable (fun z : InitializationCoordinate n r → ℝ ↦ (E z, R z)) := hE.prodMk hR
  have hmeas : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j) := by
    change Measurable (fun z ↦ f (E z, R z))
    exact hf.comp hER
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let B : ℝ := ∑ _k : Fin n,
    (|(Real.sqrt (n : ℝ))⁻¹| * C) * (|(Real.sqrt (n : ℝ))⁻¹| * C)
  refine Integrable.of_bound hmeas.aestronglyMeasurable B ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  change |target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum (E z) (R z) i j| ≤ B
  exact target.abs_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum_le_envelope (E z) (R z) i j

/-- The deterministic target reference is the initialization-law mean of the
literal bounded target-test Gram. -/
theorem populationReference_apply_eq_integral_actualGram
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (i j : Fin 2) :
    initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j =
      ∫ z, target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := outerFeatureMatrixEnvironmentTuple n r
  let R := initializationOuterFeatureMatrix n r
  let ν := outerFeatureMatrixFiberRowMeasure n r
  let f : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) → ℝ :=
    fun p ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum p.1 p.2 i j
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
    simpa only [f, μ, E, ν] using
      integrable_uncurry_outerFeatureMatrixFiberTargetBasisTestGramEntryRowSum target i j
  have hfmap : AEStronglyMeasurable f (μ.map (fun z ↦ (E z, R z))) := by
    rw [hjoint]
    exact hf.aestronglyMeasurable
  have hmean : Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j) :=
    measurable_outerFeatureMatrixFiberTargetBasisTestGramEntryMean target i j
  rw [populationReference_apply_eq_integral_mean hn target i j]
  change (∫ z, target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean (E z) i j ∂μ) =
    ∫ z, f (E z, R z) ∂μ
  calc
    ∫ z, target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean (E z) i j ∂μ =
        ∫ e, target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j ∂μ.map E :=
      (MeasureTheory.integral_map hE.aemeasurable hmean.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂(μ.map E).prod ν := by
      exact (MeasureTheory.integral_prod f hf).symm
    _ = ∫ p, f p ∂μ.map (fun z ↦ (E z, R z)) := by rw [hjoint]
    _ = ∫ z, f (E z, R z) ∂μ := by
      exact MeasureTheory.integral_map (hE.prodMk hR).aemeasurable hfmap

/-- The target-reference quadratic form is the initialization-law integral of
the literal bounded target-test Gram quadratic form. -/
theorem dotProduct_mulVec_targetBasisTestPopulationReference_eq_integral_actualGram
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x : Fin 2 → ℝ) :
    dotProduct x (Matrix.mulVec
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) x) =
      ∫ z, dotProduct x (Matrix.mulVec
        (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z) x)
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hintegrable (i j : Fin 2) :
      Integrable
        (fun z ↦
          target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j)
        μ := by
    simpa only [μ] using
      integrable_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_apply
        target i j
  change
    (∑ i, x i * ∑ j,
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target n r i j) * x j) = _
  simp_rw [populationReference_apply_eq_integral_actualGram hn target]
  calc
    ∑ i, x i * ∑ j,
        (∫ z, target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j
          ∂μ) * x j =
        ∑ i, ∑ j, x i *
          ((∫ z,
            target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j
            ∂μ) * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ z,
        x i * target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
          n r z i j * x j
          ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ z, ∑ i, ∑ j,
        x i * target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
          n r z i j * x j
          ∂μ := by
      symm
      calc
        ∫ z, ∑ i, ∑ j,
            x i * target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
              n r z i j * x j
              ∂μ =
            ∑ i, ∫ z, ∑ j,
              x i * target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
                n r z i j * x j
                ∂μ :=
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              ((hintegrable i j).const_mul (x i)).mul_const (x j)
        _ = ∑ i, ∑ j, ∫ z,
            x i * target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
              n r z i j * x j
              ∂μ := by
          apply Finset.sum_congr rfl
          intro i _
          exact integral_finsetSum Finset.univ fun j _ ↦
            ((hintegrable i j).const_mul (x i)).mul_const (x j)
    _ = ∫ z, dotProduct x (Matrix.mulVec
        (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z) x)
          ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- A positive-measure family of nonsingular literal target-test Grams makes
the deterministic target reference positive definite. -/
theorem posDef_targetBasisTestPopulationReference_of_actual_det_pos
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (E : Set (InitializationCoordinate n r → ℝ))
    (hE : 0 < (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)) E)
    (hdet : ∀ z ∈ E,
      0 < (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z).det) :
    (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
      target n r).PosDef := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hintegrable_entry (i j : Fin 2) :
      Integrable
        (fun z ↦
          target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z i j)
        μ := by
    simpa only [μ] using
      integrable_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix_apply
        target i j
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact (posSemidef_targetBasisTestPopulationReference hn target).isHermitian
  · intro x hx
    simp only [star_trivial]
    have hintegrable : Integrable (fun z ↦ dotProduct x (Matrix.mulVec
        (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
          n r z) x)) μ := by
      change Integrable (fun z ↦ ∑ i, x i * ∑ j,
        target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
          n r z i j * x j) μ
      apply integrable_finsetSum Finset.univ
      intro i _
      exact (integrable_finsetSum Finset.univ fun j _ ↦
        (hintegrable_entry i j).mul_const (x j)).const_mul (x i)
    have hnonneg (z : InitializationCoordinate n r → ℝ) :
      0 ≤ dotProduct x (Matrix.mulVec
          (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
            n r z) x) := by
      exact (posSemidef_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
        target n r z).dotProduct_mulVec_nonneg x
    rw [dotProduct_mulVec_targetBasisTestPopulationReference_eq_integral_actualGram hn target x]
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hintegrable).mpr
      (by
        apply lt_of_lt_of_le hE
        apply measure_mono
        intro z hz
        rw [Function.mem_support]
        have hpos := posSemidef_initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
          target n r z
        have hgram :
            (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix
              n r z).PosDef :=
          hpos.posDef_iff_det_ne_zero.mpr (ne_of_gt (hdet z hz))
        exact ne_of_gt (by simpa only [star_trivial] using hgram.dotProduct_mulVec_pos hx))

/-- A positive-measure raw determinant event gives a positive deterministic
target-reference determinant. -/
theorem det_targetBasisTestPopulationReference_pos_of_actual_det_pos
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (E : Set (InitializationCoordinate n r → ℝ))
    (hE : 0 < (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)) E)
    (hdet : ∀ z ∈ E,
      0 < (target.initializationOuterFeatureMatrixFiberTargetBasisTestActualGramMatrix n r z).det) :
    0 < (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det :=
  (posDef_targetBasisTestPopulationReference_of_actual_det_pos hn target E hE hdet).det_pos

end RealTrigPolynomial

end

end MMNNTrain
