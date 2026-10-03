import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixReassembly
import MMNNTrain.Initialization.SourceOutput.InitializationSourceNormalizationCancellation
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveCoefficientBounds

/-!
Row-local five-mode coefficients on the common-environment fiber.

The common environment excludes both the outer phase and weight coordinates.
Each coefficient is therefore a function of one complete independent outer
row, rather than of an artificial fiber with frozen outer weights.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Replace every complete outer row by one prescribed phase/weight pair. -/
def outerFeatureMatrixConstantRows {n r : ℕ} (p : ℝ × (Fin r → ℝ)) :
    Fin n → ℝ × (Fin r → ℝ) :=
  fun _ ↦ p

/-- The five-mode coefficient of one complete outer row on a fixed common
environment fiber. -/
def outerFeatureMatrixFiberTrigonometricFiveCoefficient {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (j : Fin 5) (k : Fin n) (p : ℝ × (Fin r → ℝ)) : ℝ :=
  sourceTrigonometricFiveAnalysisCoefficient
    (nonAmplitudeEnvironmentTuple n r
      (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) j k

/-- On a fixed common environment fiber, the actual coefficient in row `k`
depends only on that row's complete phase/weight pair. -/
theorem sourceTrigonometricFiveAnalysisCoefficient_outerFeatureMatrixReassembly_eq_rowCoefficient
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (j : Fin 5) (k : Fin n) :
    sourceTrigonometricFiveAnalysisCoefficient
      (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) j k =
      outerFeatureMatrixFiberTrigonometricFiveCoefficient e j k (rows k) := by
  unfold outerFeatureMatrixFiberTrigonometricFiveCoefficient
  unfold sourceTrigonometricFiveAnalysisCoefficient
  apply integral_congr_ae
  filter_upwards with x
  unfold sourceInitialAmplitudeCoordinateFunction
  rw [initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple,
    initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple,
    outerFeature_outerFeatureMatrixReassembly_eq_of_eq_at e rows
      (outerFeatureMatrixConstantRows (rows k)) k x (by simp [outerFeatureMatrixConstantRows])]

/-- The literal initialized coefficient is the complete-row fiber coefficient
at the raw sample's common environment and its `k`th outer row. -/
theorem sourceTrigonometricFiveAnalysisCoefficient_eq_outerFeatureMatrixFiber_rowCoefficient
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (j : Fin 5) (k : Fin n) :
    sourceTrigonometricFiveAnalysisCoefficient (nonAmplitudeEnvironmentTuple n r z) j k =
      outerFeatureMatrixFiberTrigonometricFiveCoefficient
        (outerFeatureMatrixEnvironmentTuple n r z) j k
        (initializationOuterFeatureMatrix n r z k) := by
  calc
    sourceTrigonometricFiveAnalysisCoefficient (nonAmplitudeEnvironmentTuple n r z) j k =
        sourceTrigonometricFiveAnalysisCoefficient
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r (outerFeatureMatrixEnvironmentTuple n r z)
              (initializationOuterFeatureMatrix n r z))) j k := by
      rw [outerFeatureMatrixReassembly_environment_rows_eq z]
    _ = outerFeatureMatrixFiberTrigonometricFiveCoefficient
        (outerFeatureMatrixEnvironmentTuple n r z) j k
        (initializationOuterFeatureMatrix n r z k) :=
      sourceTrigonometricFiveAnalysisCoefficient_outerFeatureMatrixReassembly_eq_rowCoefficient
        (outerFeatureMatrixEnvironmentTuple n r z)
        (initializationOuterFeatureMatrix n r z) j k

/-- The row-local coefficient is measurable in its complete phase/weight
row. -/
theorem measurable_outerFeatureMatrixFiberTrigonometricFiveCoefficient
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (j : Fin 5) (k : Fin n) :
    Measurable (outerFeatureMatrixFiberTrigonometricFiveCoefficient e j k) := by
  apply (measurable_sourceTrigonometricFiveAnalysisCoefficient j k).comp
  refine measurable_pi_lambda _ fun c ↦ ?_
  exact (measurable_pi_apply (c : InitializationCoordinate n r)).comp
    ((measurable_outerFeatureMatrixReassembly n r).comp
      (measurable_const.prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_id)))

/-- The row-local coefficient is jointly measurable in the common environment
and one complete phase/weight row. -/
theorem measurable_uncurry_outerFeatureMatrixFiberTrigonometricFiveCoefficient
    {n r : ℕ} (j : Fin 5) (k : Fin n) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberTrigonometricFiveCoefficient p.1 j k p.2) := by
  apply (measurable_sourceTrigonometricFiveAnalysisCoefficient j k).comp
  refine measurable_pi_lambda _ fun c ↦ ?_
  exact (measurable_pi_apply (c : InitializationCoordinate n r)).comp
    ((measurable_outerFeatureMatrixReassembly n r).comp
      (measurable_fst.prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_snd)))

/-- The width-rescaled contribution of one complete outer row to a five-mode
Gram entry on a fixed common-environment fiber. -/
def outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) (k : Fin n) (p : ℝ × (Fin r → ℝ)) : ℝ :=
  (n : ℝ) * outerFeatureMatrixFiberTrigonometricFiveCoefficient e i k p *
    outerFeatureMatrixFiberTrigonometricFiveCoefficient e j k p

/-- Every complete-row normalized five-mode product lies in the Hoeffding
interval `[-1, 1]`. -/
theorem abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_le_one
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) (k : Fin n) (p : ℝ × (Fin r → ℝ)) :
    |outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k p| ≤ 1 := by
  let E := nonAmplitudeEnvironmentTuple n r
    (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))
  let q : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hleft : |outerFeatureMatrixFiberTrigonometricFiveCoefficient e i k p| ≤ q := by
    exact RealTrigPolynomial.abs_sourceTrigonometricFiveAnalysisCoefficient_le_inv_sqrt E i k
  have hright : |outerFeatureMatrixFiberTrigonometricFiveCoefficient e j k p| ≤ q := by
    exact RealTrigPolynomial.abs_sourceTrigonometricFiveAnalysisCoefficient_le_inv_sqrt E j k
  have hproduct :
      |outerFeatureMatrixFiberTrigonometricFiveCoefficient e i k p| *
        |outerFeatureMatrixFiberTrigonometricFiveCoefficient e j k p| ≤ q * q :=
    mul_le_mul hleft hright (abs_nonneg _) hq
  unfold outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
  change |(n : ℝ) *
      sourceTrigonometricFiveAnalysisCoefficient E i k *
        sourceTrigonometricFiveAnalysisCoefficient E j k| ≤ 1
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  calc
    (n : ℝ) * |sourceTrigonometricFiveAnalysisCoefficient E i k| *
        |sourceTrigonometricFiveAnalysisCoefficient E j k| ≤
        (n : ℝ) * (q * q) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hproduct (Nat.cast_nonneg n)
    _ = (n : ℝ) * |(Real.sqrt (n : ℝ))⁻¹| ^ 2 := by
      dsimp [q]
      rw [abs_of_nonneg hq]
      ring
    _ = 1 := sourceNormalization_sq_eq_one n hn

/-- The complete-row normalized product is in the exact interval used by
Hoeffding concentration. -/
theorem outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_mem_Icc_neg_one_one
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) (k : Fin n) (p : ℝ × (Fin r → ℝ)) :
    outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k p ∈
      Set.Icc (-1) 1 :=
  abs_le.mp
    (abs_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct_le_one hn e i j k p)

/-- On every fixed common-environment fiber, the complete-row normalized
five-mode Gram summands are jointly independent under their exact product
row law. -/
theorem iIndepFun_outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 5) :
    iIndepFun
      (fun k rows ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct
        e i j k (rows k))
      (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  exact iIndepFun_pi
    (X := fun k p ↦ outerFeatureMatrixFiberTrigonometricFiveNormalizedRowProduct e i j k p)
    (fun k ↦ ((measurable_const.mul
      (measurable_outerFeatureMatrixFiberTrigonometricFiveCoefficient e i k)).mul
        (measurable_outerFeatureMatrixFiberTrigonometricFiveCoefficient e j k)).aemeasurable)

end

end MMNNTrain
