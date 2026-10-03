import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestPopulationReferencePositive

/-!
Continuity of the bounded two-target fixed-fiber mean in its common
environment.  This is the topological input for lifting a concrete positive
mean determinant to a positive-measure witness.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The two pointwise representatives of the constant/centered target basis
are continuous. -/
theorem continuous_centeredTargetL2BasisRepresentative
    (target : RealTrigPolynomial) (i : Fin 2) :
    Continuous (target.centeredTargetL2BasisRepresentative i) := by
  fin_cases i
  · change Continuous (fun _ : ℝ ↦ (1 : ℝ))
    fun_prop
  · change Continuous (fun x ↦ target.eval x - target.cosine 0)
    exact target.continuous_eval.sub continuous_const

end RealTrigPolynomial

/-- A fixed hidden coordinate is continuous jointly in the common environment
and source point. -/
theorem continuous_uncurry_outerFeatureMatrixFiberHiddenCoordinate
    {n r : ℕ} (i : Fin r) :
    Continuous (fun ex :
      ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × ℝ ↦
      outerFeatureMatrixFiberHiddenCoordinate ex.1 i ex.2) := by
  unfold outerFeatureMatrixFiberHiddenCoordinate
  fun_prop

/-- The fixed-fiber Gaussian chord kernel is jointly continuous in the common
environment and its two source points. -/
theorem continuous_uncurry_outerFeatureMatrixFiberGaussianChordKernel
    {n r : ℕ} :
    Continuous (fun exy :
      (((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × ℝ) × ℝ ↦
      outerFeatureMatrixFiberGaussianChordKernel exy.1.1 exy.1.2 exy.2) := by
  unfold outerFeatureMatrixFiberGaussianChordKernel
    outerFeatureMatrixFiberHiddenCoordinateChord
  apply (Real.continuous_exp.comp ?_).div_const
  exact (continuous_const.mul (continuous_finsetSum (Finset.univ : Finset (Fin r)) fun a _ ↦
    (((continuous_uncurry_outerFeatureMatrixFiberHiddenCoordinate a).comp
      continuous_fst).sub
        ((continuous_uncurry_outerFeatureMatrixFiberHiddenCoordinate a).comp
          (continuous_fst.fst.prodMk continuous_snd))).pow 2 |>.div_const 2)).neg

namespace RealTrigPolynomial

private theorem ae_mem_unitInterval_normalizedIntervalMeasure_targetMean :
    ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)

/-- Every bounded target-test fixed-fiber mean entry is continuous in the
common environment at nonzero width. -/
theorem continuous_outerFeatureMatrixFiberTargetBasisTestGramEntryMean
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (i j : Fin 2) :
    Continuous (fun e :
      (Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j) := by
  let E := (Finset.univ \ initializationOuterFeatureCoordinates n r :
    Finset (InitializationCoordinate n r)) → ℝ
  let F : (E × ℝ) × ℝ → ℝ := fun exy ↦
    outerFeatureMatrixFiberGaussianChordKernel exy.1.1 exy.1.2 exy.2 *
      target.centeredTargetL2BasisRepresentative i exy.1.2 *
        target.centeredTargetL2BasisRepresentative j exy.2
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hF : Continuous F := by
    dsimp only [F]
    exact ((continuous_uncurry_outerFeatureMatrixFiberGaussianChordKernel).mul
      ((target.continuous_centeredTargetL2BasisRepresentative i).comp
        (continuous_snd.comp continuous_fst))).mul
      ((target.continuous_centeredTargetL2BasisRepresentative j).comp continuous_snd)
  have hinner : Continuous (fun ex : E × ℝ ↦
      ∫ y in Set.Icc (-1 : ℝ) 1, F (ex, y) ∂normalizedIntervalMeasure) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  have houter : Continuous (fun e : E ↦
      ∫ x in Set.Icc (-1 : ℝ) 1,
        ∫ y in Set.Icc (-1 : ℝ) 1, F ((e, x), y) ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure) :=
    continuous_parametric_integral_of_continuous hinner isCompact_Icc
  have hrestrict (e : E) :
      (∫ x in Set.Icc (-1 : ℝ) 1,
        ∫ y in Set.Icc (-1 : ℝ) 1, F ((e, x), y) ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure) =
        ∫ x, ∫ y, F ((e, x), y) ∂normalizedIntervalMeasure
          ∂normalizedIntervalMeasure := by
    have hinner_eq (x : ℝ) :
        (∫ y in Set.Icc (-1 : ℝ) 1, F ((e, x), y) ∂normalizedIntervalMeasure) =
          ∫ y, F ((e, x), y) ∂normalizedIntervalMeasure := by
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure_targetMean] with y hy
      simp [hy]
    calc
      (∫ x in Set.Icc (-1 : ℝ) 1,
        ∫ y in Set.Icc (-1 : ℝ) 1, F ((e, x), y) ∂normalizedIntervalMeasure
      ∂normalizedIntervalMeasure) =
        ∫ x in Set.Icc (-1 : ℝ) 1,
          ∫ y, F ((e, x), y) ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
          apply integral_congr_ae
          filter_upwards with x
          exact hinner_eq x
      _ = ∫ x, ∫ y, F ((e, x), y) ∂normalizedIntervalMeasure
          ∂normalizedIntervalMeasure := by
          rw [← integral_indicator measurableSet_Icc]
          apply integral_congr_ae
          filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure_targetMean] with x hx
          simp [hx]
  change Continuous (fun e : E ↦
    target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j)
  have hmean : (fun e : E ↦
      target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j) =
      fun e ↦ ∫ x in Set.Icc (-1 : ℝ) 1,
        ∫ y in Set.Icc (-1 : ℝ) 1, F ((e, x), y) ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
    funext e
    rw [outerFeatureMatrixFiberTargetBasisTestGramEntryMean_eq_gaussianChord hn e target i j]
    rw [← hrestrict e]
  rw [hmean]
  exact houter

/-- The full two-by-two fixed-fiber target-test mean matrix is continuous in
the common environment. -/
theorem continuous_outerFeatureMatrixFiberTargetBasisTestMeanMatrix
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) :
    Continuous (fun e :
      (Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ ↦
      (fun i j ↦ target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j)) := by
  exact continuous_matrix fun i j ↦
    target.continuous_outerFeatureMatrixFiberTargetBasisTestGramEntryMean hn i j

/-- The determinant of the two-by-two fixed-fiber target-test mean matrix is
continuous in the common environment. -/
theorem continuous_det_outerFeatureMatrixFiberTargetBasisTestMeanMatrix
    {n r : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) :
    Continuous (fun e :
      (Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ ↦
      Matrix.det (fun i j ↦
        target.outerFeatureMatrixFiberTargetBasisTestGramEntryMean e i j)) :=
  (target.continuous_outerFeatureMatrixFiberTargetBasisTestMeanMatrix hn).matrix_det

end RealTrigPolynomial

end

end MMNNTrain
