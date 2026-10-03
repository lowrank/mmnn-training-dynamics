import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightMatrixEnvironmentLift
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorConditionalTail
import Mathlib.Analysis.Matrix.MeasurableSpace

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

abbrev OuterWeightMatrixEnvironment (n r : ℕ) :=
  (Finset.univ \ initializationOuterWeightCoordinates n r :
    Finset (InitializationCoordinate n r)) → ℝ

def uniformFixedBlockFromOuterWeightMatrixEnvironment (n r : ℕ)
    (e : OuterWeightMatrixEnvironment n r) : UniformFixedBlock n :=
  (fun j => e ⟨.innerFrequency j, by
      simp [initializationOuterWeightCoordinates]⟩,
    fun j => e ⟨.innerPhase j, by
      simp [initializationOuterWeightCoordinates]⟩,
    fun k => e ⟨.outerBias k, by
      simp [initializationOuterWeightCoordinates]⟩)

def outerWeightMatrixEnvironmentHiddenWeightRow (n r : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (i : Fin r) : Fin n → ℝ :=
  fun j => e ⟨.hiddenWeight i j, by
    simp [initializationOuterWeightCoordinates]⟩

def outerWeightMatrixEnvironmentHiddenBias (n r : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (i : Fin r) : ℝ :=
  e ⟨.hiddenBias i, by
    simp [initializationOuterWeightCoordinates]⟩

theorem measurable_uniformFixedBlockFromOuterWeightMatrixEnvironment (n r : ℕ) :
    Measurable (uniformFixedBlockFromOuterWeightMatrixEnvironment n r) := by
  unfold uniformFixedBlockFromOuterWeightMatrixEnvironment
  exact (measurable_pi_lambda _ fun j => measurable_pi_apply _).prodMk
    ((measurable_pi_lambda _ fun j => measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun k => measurable_pi_apply _))

theorem measurable_outerWeightMatrixEnvironmentHiddenWeightRow (n r : ℕ) (i : Fin r) :
    Measurable (fun e : OuterWeightMatrixEnvironment n r =>
      outerWeightMatrixEnvironmentHiddenWeightRow n r e i) := by
  unfold outerWeightMatrixEnvironmentHiddenWeightRow
  exact measurable_pi_lambda _ fun j => measurable_pi_apply _

theorem measurable_outerWeightMatrixEnvironmentHiddenBias (n r : ℕ) (i : Fin r) :
    Measurable (fun e : OuterWeightMatrixEnvironment n r =>
      outerWeightMatrixEnvironmentHiddenBias n r e i) := by
  unfold outerWeightMatrixEnvironmentHiddenBias
  exact measurable_pi_apply _

def outerWeightMatrixEnvironmentHiddenTaylorMatrix (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) : Matrix (Fin r) (Fin (M + 1)) ℝ :=
  fun i m =>
    (if m.1 = 0 then outerWeightMatrixEnvironmentHiddenBias n r e i else 0) +
      uniformFixedBlockHiddenTaylorLinearFunctional n r
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)
        (outerWeightMatrixEnvironmentHiddenWeightRow n r e i) m.1

theorem measurable_outerWeightMatrixEnvironmentHiddenTaylorMatrix (n r M : ℕ) :
    Measurable (outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M) := by
  unfold outerWeightMatrixEnvironmentHiddenTaylorMatrix
  apply measurable_pi_lambda _
  intro i
  apply measurable_pi_lambda _
  intro m
  have hlinear : Measurable (fun e : OuterWeightMatrixEnvironment n r =>
      uniformFixedBlockHiddenTaylorLinearFunctional n r
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)
        (outerWeightMatrixEnvironmentHiddenWeightRow n r e i) m.1) :=
    (measurable_uniformFixedBlockHiddenTaylorLinearFunctional n r m.1).comp
      ((measurable_uniformFixedBlockFromOuterWeightMatrixEnvironment n r).prodMk
        (measurable_outerWeightMatrixEnvironmentHiddenWeightRow n r i))
  by_cases hm : m.1 = 0
  · simp only [hm, ↓reduceIte]
    have hlinearZero : Measurable (fun e : OuterWeightMatrixEnvironment n r =>
        uniformFixedBlockHiddenTaylorLinearFunctional n r
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)
          (outerWeightMatrixEnvironmentHiddenWeightRow n r e i) 0) := by
      simpa only [hm] using hlinear
    change Measurable
      ((fun e : OuterWeightMatrixEnvironment n r =>
        outerWeightMatrixEnvironmentHiddenBias n r e i) + fun e =>
        uniformFixedBlockHiddenTaylorLinearFunctional n r
          (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)
          (outerWeightMatrixEnvironmentHiddenWeightRow n r e i) 0)
    exact (measurable_outerWeightMatrixEnvironmentHiddenBias n r i).add hlinearZero
  · simp only [hm, ↓reduceIte, zero_add]
    exact hlinear

theorem uniformFixedBlockFromOuterWeightMatrixEnvironment_apply
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    uniformFixedBlockFromOuterWeightMatrixEnvironment n r
      (outerWeightMatrixEnvironmentTuple n r z) = initializationUniformFixedBlock n r z := by
  rfl

theorem outerWeightMatrixEnvironmentHiddenWeightRow_apply
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (i : Fin r) :
    outerWeightMatrixEnvironmentHiddenWeightRow n r
      (outerWeightMatrixEnvironmentTuple n r z) i =
        initializationHiddenWeightRowVector n r i z := by
  rfl

theorem outerWeightMatrixEnvironmentHiddenBias_apply
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (i : Fin r) :
    outerWeightMatrixEnvironmentHiddenBias n r
      (outerWeightMatrixEnvironmentTuple n r z) i = z (.hiddenBias i) := by
  rfl

theorem outerWeightMatrixEnvironmentHiddenTaylorMatrix_apply
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (i : Fin r) (m : Fin (M + 1)) :
    outerWeightMatrixEnvironmentHiddenTaylorMatrix n r M
      (outerWeightMatrixEnvironmentTuple n r z) i m =
      iteratedDerivWithin m.1
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) (Icc 0 1) 0 := by
  by_cases hm : m.1 = 0
  · have hm' : m = 0 := Fin.ext hm
    subst m
    simp only [Fin.val_zero]
    rw [iteratedDerivWithin_zero, sourceTaylorRescaled_hiddenCoordinate]
    simp only [outerWeightMatrixEnvironmentHiddenTaylorMatrix,
      uniformFixedBlockHiddenTaylorLinearFunctional,
      uniformFixedBlockFromOuterWeightMatrixEnvironment_apply,
      outerWeightMatrixEnvironmentHiddenWeightRow_apply,
      outerWeightMatrixEnvironmentHiddenBias_apply,
      initializationHiddenWeightRowVector, initializationUniformFixedBlock,
      fixedParametersOfUniformFixedBlock, sourceRescaledInnerTaylorLinearCoefficient]
    unfold affineSineSum affineSine
    norm_num [decodeInitialization]
  · rw [iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_eq_linearPart
      (decodeInitialization z).1 (decodeInitialization z).2 i m.1 (Nat.pos_of_ne_zero hm)]
    simp only [outerWeightMatrixEnvironmentHiddenTaylorMatrix, ite_eq_right hm,
      uniformFixedBlockHiddenTaylorLinearFunctional,
      uniformFixedBlockFromOuterWeightMatrixEnvironment_apply,
      outerWeightMatrixEnvironmentHiddenWeightRow_apply,
      initializationHiddenWeightRowVector, initializationUniformFixedBlock,
      fixedParametersOfUniformFixedBlock, sourceRescaledHiddenTaylorLinearPart,
      sourceRescaledInnerTaylorLinearCoefficient, decodeInitialization_hiddenWeight,
      decodeInitialization_innerFrequency, decodeInitialization_innerPhase]
    simp

end

end MMNNTrain
