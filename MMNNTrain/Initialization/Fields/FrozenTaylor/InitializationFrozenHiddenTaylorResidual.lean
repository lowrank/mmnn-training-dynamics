import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorPhase
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponse

/-!
Frozen sine, cosine, residual, and row-coefficient algebra for the
source-rescaled hidden-Taylor phase.  The definitions are conditional-fiber
objects only; they do not identify the frozen residual with the actual score.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The output bias retained by the all-outer-weight-free environment. -/
def outerWeightMatrixEnvironmentOutputBias (n r : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    ℝ :=
  e ⟨.outputBias, by simp [initializationOuterWeightCoordinates]⟩

/-- The output-amplitude vector retained by the all-outer-weight-free environment. -/
def outerWeightMatrixEnvironmentOutputAmplitude (n r : ℕ)
    (e : OuterWeightMatrixEnvironment n r) : Fin n → ℝ :=
  fun k => e ⟨.outputAmplitude k, by simp [initializationOuterWeightCoordinates]⟩

/-- The frozen sine feature, written in the original source coordinate. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) (x : ℝ) : ℝ :=
  Real.sin (outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M e A k ((x + 1) / 2))

/-- The frozen cosine response feature, written in the original source coordinate. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) (x : ℝ) : ℝ :=
  Real.cos (outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M e A k ((x + 1) / 2))

/-- The frozen residual with the output coordinates held in the outer-free environment. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (x : ℝ) : ℝ :=
  outerWeightMatrixEnvironmentOutputBias n r e - target x +
    ∑ k, outerWeightMatrixEnvironmentOutputAmplitude n r e k *
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x

/-- The TeX-style row coefficient of the frozen normal response. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (k : Fin n) : ℝ :=
  outerWeightMatrixEnvironmentOutputAmplitude n r e k *
    ∫ x, outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x * v x *
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x ∂
        normalizedIntervalMeasure

/-- The scalar normal response associated with one test function and one hidden-row covector. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A N : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (u : Fin r → ℝ) : ℝ :=
  ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k *
    ∑ i, u i * N k i

/-- At a raw sample, the frozen sine feature is the existing hidden-Taylor sine candidate. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (k : Fin n) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
      (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z) k x =
      Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
        (decodeInitialization z).2 k M x) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_apply]
  congr 1
  ring

/-- At a raw sample, the frozen cosine feature is the existing hidden-Taylor cosine candidate. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (k : Fin n) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
      (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z) k x =
      Real.cos (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
        (decodeInitialization z).2 k M x) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_apply]
  congr 1
  ring

/-- At a raw sample, the frozen residual is the residual formed from the hidden-Taylor sine
candidate. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual_apply
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (target : ℝ → ℝ) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M
      (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z) target x =
      (decodeInitialization z).2.outputBias - target x +
        ∑ k, (decodeInitialization z).2.outputAmplitude k *
          Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k M x) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
    outerWeightMatrixEnvironmentOutputBias outerWeightMatrixEnvironmentOutputAmplitude
  change z (.outputBias) - target x +
      ∑ k, z (.outputAmplitude k) *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
          (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z) k x =
    (decodeInitialization z).2.outputBias - target x +
      ∑ k, (decodeInitialization z).2.outputAmplitude k *
        Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
          (decodeInitialization z).2 k M x)
  rw [decodeInitialization_outputBias]
  apply congrArg (fun y : ℝ => z (.outputBias) - target x + y)
  apply Finset.sum_congr rfl
  intro k _
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply]
  rw [decodeInitialization_outputAmplitude]

/-- At a raw sample, the frozen row coefficient uses the retained initialized
amplitude and the named frozen residual and cosine features.  Their preceding
raw identities identify the integrand with the hidden-Taylor candidate. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient_apply
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (target v : ℝ → ℝ) (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M
      (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
      target v k =
      (decodeInitialization z).2.outputAmplitude k *
        (∫ x,
          outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M
              (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
              target x * v x *
            outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
              (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
              k x ∂normalizedIntervalMeasure) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
    outerWeightMatrixEnvironmentOutputAmplitude
  change z (.outputAmplitude k) * _ = (decodeInitialization z).2.outputAmplitude k * _
  rw [decodeInitialization_outputAmplitude]

/-- The frozen scalar response is the singleton finite normal-response action with precisely
the frozen coefficient vector. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse_eq_action_apply
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A N : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (u : Fin r → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse n r M e A N target v u =
      outerWeightMatrixNormalResponseAction n r 1
        (fun _ => outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v)
        (fun _ => u) N 0 := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorNormalResponse
  rw [outerWeightMatrixNormalResponseAction_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end

end MMNNTrain
