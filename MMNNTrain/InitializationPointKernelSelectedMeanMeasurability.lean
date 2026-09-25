import MMNNTrain.InitializationPointKernelSelectedMeanEntryBound

/-!
# Measurability of the selected point-kernel truncated fiber mean

Reassembly of one complete outer row lets the existing literal selected-score
measurability theorem handle the environment-dependent point kernel. The
retained row product and its exact fiber mean are then measurable.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The point-score coefficient is jointly measurable in the exposed common
environment and one complete outer phase/weight row. -/
theorem measurable_uncurry_selectedPointScoreFiberCoefficient
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Measurable target)
    (x : ℝ) (i : Fin r) (k : Fin n) :
    Measurable (fun q : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        q.1 target (pointKernelExposedFixed q.1) x i k q.2) := by
  have hraw : Measurable (fun q : ((Finset.univ \
      initializationOuterFeatureCoordinates n r : Finset (InitializationCoordinate n r)) → ℝ) ×
      (ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixReassembly n r q.1 (outerFeatureMatrixConstantRows q.2)) :=
    (measurable_outerFeatureMatrixReassembly n r).comp
      (measurable_fst.prodMk (measurable_pi_lambda _ fun _ ↦ measurable_snd))
  have h :=
    (measurable_initializationSelectedPointScoreLinearCoefficient
      target htarget x i k).comp hraw
  convert h using 1
  funext q
  unfold outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
  change initialHiddenKickScoreLinearCoefficient _ target
    (innerKernel (pointKernelExposedFixed q.1) x) i k =
      initialHiddenKickScoreLinearCoefficient _ target
        (innerKernel (decodeInitialization
          (outerFeatureMatrixReassembly n r q.1 (outerFeatureMatrixConstantRows q.2))).1 x) i k
  congr 1

/-- One retained selected-kernel row product is jointly measurable in the
exposed environment and its complete outer row. -/
theorem measurable_uncurry_selectedPointScoreTruncatedSummand
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (W : ℝ)
    (i j : Fin 5) (k : Fin n) :
    Measurable (fun q : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
        q.1 target (pointKernelExposedFixed q.1) x a W i j k q.2) := by
  have hleft : Measurable (fun q : ((Finset.univ \
      initializationOuterFeatureCoordinates n r : Finset (InitializationCoordinate n r)) → ℝ) ×
      (ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
        q.1 target (pointKernelExposedFixed q.1) x a
        (outerFeatureMatrixConstantRows q.2) i k) :=
    measurable_const.mul
      (measurable_uncurry_selectedPointScoreFiberCoefficient
        target htarget (x i) (a i) k)
  have hright : Measurable (fun q : ((Finset.univ \
      initializationOuterFeatureCoordinates n r : Finset (InitializationCoordinate n r)) → ℝ) ×
      (ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
        q.1 target (pointKernelExposedFixed q.1) x a
        (outerFeatureMatrixConstantRows q.2) j k) :=
    measurable_const.mul
      (measurable_uncurry_selectedPointScoreFiberCoefficient
        target htarget (x j) (a j) k)
  let good : Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ))) :=
    Prod.snd ⁻¹' outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  have hgood : MeasurableSet good :=
    (measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W).preimage measurable_snd
  change Measurable (good.indicator (fun q ↦
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
      q.1 target (pointKernelExposedFixed q.1) x a
        (outerFeatureMatrixConstantRows q.2) i k *
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
      q.1 target (pointKernelExposedFixed q.1) x a
        (outerFeatureMatrixConstantRows q.2) j k))
  exact (hleft.mul hright).indicator hgood

/-- The complete retained selected-kernel row sum is jointly measurable. -/
theorem measurable_uncurry_selectedPointScoreTruncatedRowSum
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) :
    Measurable (fun q : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
      outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
        q.1 target (pointKernelExposedFixed q.1) x a W q.2 i j) := by
  unfold outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
  apply Finset.measurable_sum
  intro k _
  exact (measurable_uncurry_selectedPointScoreTruncatedSummand
    target htarget x a W i j k).comp
      (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))

/-- Each entry of the exact selected-kernel truncated fiber mean is
measurable in the common environment. -/
theorem measurable_selectedPointScoreTruncatedMeanMatrix_apply
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) :
    Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
        (pointKernelExposedFixed e) x a W i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  change Measurable (fun e ↦ ∫ rows,
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
      e target (pointKernelExposedFixed e) x a W rows i j
        ∂outerFeatureMatrixFiberRowMeasure n r)
  exact (measurable_uncurry_selectedPointScoreTruncatedRowSum
    target htarget x a W i j).stronglyMeasurable.integral_prod_right'.measurable

/-- The selected truncated mean is a measurable five-by-five matrix-valued
function of the common environment. -/
theorem measurable_selectedPointScoreTruncatedMeanMatrix
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (W : ℝ) :
    Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
        (pointKernelExposedFixed e) x a W) := by
  exact measurable_pi_lambda _ fun i ↦ measurable_pi_lambda _ fun j ↦
    measurable_selectedPointScoreTruncatedMeanMatrix_apply target htarget x a W i j

/-- The selected truncated-mean determinant threshold is an actual measurable
common-environment event. Its probability is not asserted here. -/
def selectedPointScoreTruncatedMeanDeterminantEvent
    {n r : ℕ} (target : ℝ → ℝ) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W delta : ℝ) :
    Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :=
  {e | delta ≤ (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
    (pointKernelExposedFixed e) x a W).det}

/-- The numerical determinant-floor event for the selected truncated mean
is measurable. -/
theorem measurableSet_selectedPointScoreTruncatedMeanDeterminantEvent
    {n r : ℕ} (target : ℝ → ℝ) (htarget : Measurable target)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) (W delta : ℝ) :
    MeasurableSet (selectedPointScoreTruncatedMeanDeterminantEvent
      (n := n) (r := r) target x a W delta) := by
  have hdet : Measurable (fun e : (Finset.univ \
      initializationOuterFeatureCoordinates n r : Finset (InitializationCoordinate n r)) → ℝ ↦
      (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target
        (pointKernelExposedFixed e) x a W).det) := by
    simp_rw [Matrix.det_apply']
    apply Finset.measurable_sum
    intro sigma _
    exact measurable_const.mul <|
      Finset.measurable_prod _ fun i _ ↦
        measurable_selectedPointScoreTruncatedMeanMatrix_apply
          target htarget x a W (sigma i) i
  exact measurableSet_le measurable_const hdet

#print axioms measurable_selectedPointScoreTruncatedMeanMatrix_apply
#print axioms measurableSet_selectedPointScoreTruncatedMeanDeterminantEvent

end

end MMNNTrain
