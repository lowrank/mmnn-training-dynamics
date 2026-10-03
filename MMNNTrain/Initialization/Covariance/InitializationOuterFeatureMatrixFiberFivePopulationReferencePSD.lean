import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveMeanPSD
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFivePopulationReferenceHermitian
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveMeanDeterminantMargin

/-!
Positive semidefiniteness of the unconditional complete-row population
reference.

This transfers the pointwise positive-semidefinite fiber means through their
unconditional expectation.  It does not establish a strictly positive
eigenvalue or a finite-covariance convergence tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Every entry of the common-environment-dependent complete-row population
mean is integrable under the initialization law. -/
theorem integrable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply
    {n r : ℕ} (hn : n ≠ 0) (i j : Fin 5) :
    Integrable (fun z ↦ initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := outerFeatureMatrixEnvironmentTuple n r
  let ν := outerFeatureMatrixFiberRowMeasure n r
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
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
    fun p ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowSum p.1 p.2 i j
  have hE : Measurable E := by
    dsimp [E, outerFeatureMatrixEnvironmentTuple]
    exact measurable_pi_lambda _
      (fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r))
  have hf : Integrable f ((μ.map E).prod ν) := by
    simpa only [f, μ, E, ν] using
      integrable_uncurry_outerFeatureMatrixFiberFiveNormalizedRowSum (n := n) (r := r) hn i j
  have hleft : Integrable (fun e ↦ ∫ rows, f (e, rows) ∂ν) (μ.map E) :=
    hf.integral_prod_left
  simpa only [Function.comp_def, f, μ, E, ν,
    initializationOuterFeatureMatrixFiberFiveMeanMatrix,
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowMean] using hleft.comp_measurable hE

private theorem dotProduct_mulVec_populationReference_eq_integral
    {n r : ℕ} (hn : n ≠ 0) (x : Fin 5 → ℝ) :
    dotProduct x (Matrix.mulVec
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r) x) =
      ∫ z, dotProduct x (Matrix.mulVec
        (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x)
          ∂(initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hintegrable (i j : Fin 5) :
      Integrable (fun z ↦ initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j)
        μ := by
    simpa only [μ] using
      integrable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply hn i j
  change (∑ i, x i * ∑ j,
      (∫ z, initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j
        ∂μ) * x j) = _
  calc
    ∑ i, x i * ∑ j,
        (∫ z, initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j
          ∂μ) * x j =
        ∑ i, ∑ j, x i *
          ((∫ z, initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j
            ∂μ) * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∫ z,
        x i * initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j * x j
          ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
    _ = ∫ z, ∑ i, ∑ j,
        x i * initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j * x j
          ∂μ := by
      symm
      calc
        ∫ z, ∑ i, ∑ j,
            x i * initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j * x j
              ∂μ =
            ∑ i, ∫ z, ∑ j,
              x i * initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j * x j
                ∂μ :=
          integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              ((hintegrable i j).const_mul (x i)).mul_const (x j)
        _ = ∑ i, ∑ j, ∫ z,
            x i * initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j * x j
              ∂μ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_finsetSum Finset.univ fun j _ ↦
            ((hintegrable i j).const_mul (x i)).mul_const (x j)]
    _ = ∫ z, dotProduct x (Matrix.mulVec
        (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x)
          ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The canonical unconditional complete-row population reference is positive
semidefinite. -/
theorem posSemidef_initializationOuterFeatureMatrixFiberFivePopulationReference
    {n r : ℕ} (hn : n ≠ 0) :
    (initializationOuterFeatureMatrixFiberFivePopulationReference n r).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact initializationOuterFeatureMatrixFiberFivePopulationReference_isHermitian hn
  · intro x
    simp only [star_trivial]
    rw [dotProduct_mulVec_populationReference_eq_integral hn x]
    apply integral_nonneg
    intro z
    have hmean := posSemidef_initializationOuterFeatureMatrixFiberFiveMeanMatrix hn z
    exact hmean.dotProduct_mulVec_nonneg x

/-- The canonical reference is positive definite when every nonzero
five-mode direction has positive-measure fiber population energy.  This is
the finite measure-theoretic form of the analytic injectivity input. -/
theorem posDef_initializationOuterFeatureMatrixFiberFivePopulationReference_of_quadratic_support_pos
    {n r : ℕ} (hn : n ≠ 0)
    (hsupport : ∀ x : Fin 5 → ℝ, x ≠ 0 →
      0 < (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (Function.support fun z ↦ dotProduct x
          (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x))) :
    (initializationOuterFeatureMatrixFiberFivePopulationReference n r).PosDef := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hintegrable_entry (i j : Fin 5) :
      Integrable (fun z ↦ initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j) μ := by
    simpa only [μ] using
      integrable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply hn i j
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact initializationOuterFeatureMatrixFiberFivePopulationReference_isHermitian hn
  · intro x hx
    simp only [star_trivial]
    have hintegrable : Integrable (fun z ↦ dotProduct x
        (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x)) μ := by
      change Integrable (fun z ↦ ∑ i, x i * ∑ j,
        initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j * x j) μ
      apply integrable_finsetSum Finset.univ
      intro i _
      exact (integrable_finsetSum Finset.univ fun j _ ↦
        (hintegrable_entry i j).mul_const (x j)).const_mul (x i)
    have hnonneg (z : InitializationCoordinate n r → ℝ) :
        0 ≤ dotProduct x
          (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x) :=
      have hmean := posSemidef_initializationOuterFeatureMatrixFiberFiveMeanMatrix hn z
      hmean.dotProduct_mulVec_nonneg x
    rw [dotProduct_mulVec_populationReference_eq_integral hn x]
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hintegrable).mpr
      (by simpa only [μ] using hsupport x hx)

/-- A positive-measure family of strictly nonsingular fiber means supplies the
analytic injectivity required by the unconditional population reference. -/
theorem posDef_initializationOuterFeatureMatrixFiberFivePopulationReference_of_measure_pos_det
    {n r : ℕ} (hn : n ≠ 0) (E : Set (InitializationCoordinate n r → ℝ))
    (hE : 0 < (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) E)
    (hdet : ∀ z ∈ E,
      0 < (initializationOuterFeatureMatrixFiberFiveMeanMatrix z).det) :
    (initializationOuterFeatureMatrixFiberFivePopulationReference n r).PosDef := by
  apply posDef_initializationOuterFeatureMatrixFiberFivePopulationReference_of_quadratic_support_pos
    hn
  intro x hx
  apply lt_of_lt_of_le hE
  apply measure_mono
  intro z hz
  rw [Function.mem_support]
  have hmean : (initializationOuterFeatureMatrixFiberFiveMeanMatrix z).PosDef :=
    (posSemidef_initializationOuterFeatureMatrixFiberFiveMeanMatrix hn z).posDef_iff_det_ne_zero.mpr
      (ne_of_gt (hdet z hz))
  exact ne_of_gt (by
    simpa only [star_trivial] using hmean.dotProduct_mulVec_pos hx)

/-- A single positive-measure fiber determinant event supplies the positive
unconditional determinant needed by the initialized Gram-margin ledger. -/
theorem det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_measure_pos_det
    {n r : ℕ} (hn : n ≠ 0) (E : Set (InitializationCoordinate n r → ℝ))
    (hE : 0 < (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) E)
    (hdet : ∀ z ∈ E,
      0 < (initializationOuterFeatureMatrixFiberFiveMeanMatrix z).det) :
    0 < (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det :=
  (posDef_initializationOuterFeatureMatrixFiberFivePopulationReference_of_measure_pos_det
    hn E hE hdet).det_pos

/-- A positive-probability positive threshold for the named fiber determinant
event already forces strict positivity of the unconditional reference. -/
theorem
    det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_measure_pos_detEvent
    {n r : ℕ} (hn : n ≠ 0) {delta : ℝ} (hdelta : 0 < delta)
    (hmeasure : 0 < (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent delta)) :
    0 < (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det := by
  apply det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_measure_pos_det
    hn (initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent delta) hmeasure
  intro z hz
  exact lt_of_lt_of_le hdelta hz

/-- A subunit real tail for a positive fiber determinant threshold forces
strict positivity of the unconditional reference determinant. -/
theorem
    det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_subunit_detEventTail
    {n r : ℕ} (hn : n ≠ 0) {delta : ℝ} (hdelta : 0 < delta)
    (htail : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
          (n := n) (r := r) delta)ᶜ < 1) :
    0 < (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent
    (n := n) (r := r) delta
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hcomplement : μ.real E + μ.real Eᶜ = 1 := by
    dsimp only [E]
    exact probReal_add_probReal_compl
      (measurableSet_initializationOuterFeatureMatrixFiberFiveMeanDeterminantEvent delta)
  have htail' : μ.real Eᶜ < 1 := by
    simpa only [μ, E] using htail
  have hmeasureReal : 0 < μ.real E := by
    linarith
  apply det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_measure_pos_detEvent
    hn hdelta
  change 0 < μ E
  rw [← MeasureTheory.ofReal_measureReal]
  exact ENNReal.ofReal_pos.mpr hmeasureReal

/-- The positive-measure quadratic-energy criterion supplies the positive
determinant required by the complete-row margin ledger. -/
theorem
    det_initializationOuterFeatureMatrixFiberFivePopulationReference_pos_of_quadratic_support_pos
    {n r : ℕ} (hn : n ≠ 0)
    (hsupport : ∀ x : Fin 5 → ℝ, x ≠ 0 →
      0 < (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (Function.support fun z ↦ dotProduct x
          (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x))) :
    0 < (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det :=
  (posDef_initializationOuterFeatureMatrixFiberFivePopulationReference_of_quadratic_support_pos
    hn hsupport).det_pos

/-- The canonical unconditional complete-row population reference has trace at
most five times the width. -/
theorem trace_initializationOuterFeatureMatrixFiberFivePopulationReference_le_five_mul_width
    {n r : ℕ} (hn : n ≠ 0) :
    Matrix.trace (initializationOuterFeatureMatrixFiberFivePopulationReference n r) ≤
      5 * (n : ℝ) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hdiagonal (i : Fin 5) :
      Integrable (fun z ↦ initializationOuterFeatureMatrixFiberFiveMeanMatrix z i i) μ := by
    simpa only [μ] using
      integrable_initializationOuterFeatureMatrixFiberFiveMeanMatrix_apply hn i i
  have htrace :
      Integrable (fun z ↦ Matrix.trace (initializationOuterFeatureMatrixFiberFiveMeanMatrix z))
        μ := by
    change Integrable (fun z ↦ ∑ i, initializationOuterFeatureMatrixFiberFiveMeanMatrix z i i) μ
    exact integrable_finsetSum Finset.univ fun i _ ↦ hdiagonal i
  change (∑ i : Fin 5, ∫ z, initializationOuterFeatureMatrixFiberFiveMeanMatrix z i i ∂μ) ≤
    5 * (n : ℝ)
  calc
    ∑ i : Fin 5, ∫ z, initializationOuterFeatureMatrixFiberFiveMeanMatrix z i i ∂μ =
        ∫ z, Matrix.trace (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) ∂μ := by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hdiagonal i]
      rfl
    _ ≤ ∫ _z, 5 * (n : ℝ) ∂μ := by
      apply integral_mono_ae htrace (integrable_const _)
      filter_upwards with z
      exact trace_initializationOuterFeatureMatrixFiberFiveMeanMatrix_le_five_mul_width hn z
    _ = 5 * (n : ℝ) := by simp

end

end MMNNTrain
