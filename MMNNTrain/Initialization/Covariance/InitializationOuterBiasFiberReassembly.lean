import MMNNTrain.Initialization.Covariance.InitializationOuterBiasVectorEnvironmentLift
import MMNNTrain.Initialization.Fields.Uniform.InitializationOuterPhaseOffset

/-!
Raw-coordinate reassembly of an outer-bias fiber.  A complete non-bias
environment together with a vector of outer biases determines one initialized
sample, and each outer feature uses only its own entry of that vector.
-/

namespace MMNNTrain

noncomputable section

/-- Reassemble a raw initialization sample from its complete non-bias
environment and its full outer-bias vector. -/
def outerBiasFiberReassembly (n r : ℕ)
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (b : Fin n → ℝ) :
    InitializationCoordinate n r → ℝ
  | .innerFrequency j =>
      e ⟨.innerFrequency j, by simp [initializationOuterBiasCoordinates]⟩
  | .innerPhase j =>
      e ⟨.innerPhase j, by simp [initializationOuterBiasCoordinates]⟩
  | .outerWeight k i =>
      e ⟨.outerWeight k i, by simp [initializationOuterBiasCoordinates]⟩
  | .outerBias k => b k
  | .outputBias =>
      e ⟨.outputBias, by simp [initializationOuterBiasCoordinates]⟩
  | .outputAmplitude k =>
      e ⟨.outputAmplitude k, by simp [initializationOuterBiasCoordinates]⟩
  | .hiddenBias i =>
      e ⟨.hiddenBias i, by simp [initializationOuterBiasCoordinates]⟩
  | .hiddenWeight i j =>
      e ⟨.hiddenWeight i j, by simp [initializationOuterBiasCoordinates]⟩

/-- The reassembled sample has exactly the prescribed non-bias environment. -/
theorem outerBiasVectorEnvironmentTuple_outerBiasFiberReassembly
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (b : Fin n → ℝ) :
    outerBiasVectorEnvironmentTuple n r (outerBiasFiberReassembly n r e b) = e := by
  funext c
  rcases c with ⟨c, hc⟩
  cases c <;>
    simp [outerBiasVectorEnvironmentTuple, outerBiasFiberReassembly,
      initializationOuterBiasCoordinates] at hc ⊢

/-- The reassembled sample has exactly the prescribed outer-bias vector. -/
theorem initializationOuterBiasVector_outerBiasFiberReassembly
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (b : Fin n → ℝ) :
    initializationOuterBiasVector n r (outerBiasFiberReassembly n r e b) = b := by
  funext k
  rfl

/-- Setting every outer bias to zero recovers the canonical non-bias lift. -/
theorem outerBiasFiberReassembly_zero_eq_outerBiasVectorEnvironmentLift
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    outerBiasFiberReassembly n r e (fun _ ↦ 0) = outerBiasVectorEnvironmentLift n r e := by
  funext c
  cases c <;>
    simp [outerBiasFiberReassembly, outerBiasVectorEnvironmentLift,
      initializationOuterBiasCoordinates]

/-- Reassembly is measurable jointly in the non-bias environment and the
outer-bias vector. -/
theorem measurable_outerBiasFiberReassembly (n r : ℕ) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterBiasCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ) ↦
        outerBiasFiberReassembly n r p.1 p.2) := by
  refine measurable_pi_lambda _ fun c ↦ ?_
  cases c <;> dsimp [outerBiasFiberReassembly] <;> fun_prop

/-- Splitting a raw sample into its complete non-bias environment and its
outer-bias vector, then reassembling, is exact. -/
theorem outerBiasFiberReassembly_environment_bias_eq
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    outerBiasFiberReassembly n r (outerBiasVectorEnvironmentTuple n r z)
      (initializationOuterBiasVector n r z) = z := by
  funext c
  cases c <;> rfl

/-- The portion of an initialized outer phase which is fixed across an
outer-bias fiber. -/
def outerBiasFiberPhaseOffset {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (k : Fin n) (x : ℝ) : ℝ :=
  ∑ i, e ⟨.outerWeight k i, by simp [initializationOuterBiasCoordinates]⟩ *
      (e ⟨.hiddenBias i, by simp [initializationOuterBiasCoordinates]⟩ +
        ∑ j, e ⟨.hiddenWeight i j, by simp [initializationOuterBiasCoordinates]⟩ *
          Real.sin
            (e ⟨.innerFrequency j, by simp [initializationOuterBiasCoordinates]⟩ * x +
              e ⟨.innerPhase j, by simp [initializationOuterBiasCoordinates]⟩))

/-- On a fixed non-bias fiber, the `k`-th outer phase depends on the outer-bias
vector only through its `k`-th coordinate. -/
theorem outerPhase_outerBiasFiberReassembly
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (b : Fin n → ℝ) (k : Fin n) (x : ℝ) :
    outerPhase (decodeInitialization (outerBiasFiberReassembly n r e b)).1
      (decodeInitialization (outerBiasFiberReassembly n r e b)).2 k x =
      b k + outerBiasFiberPhaseOffset e k x := by
  rfl

/-- On a fixed non-bias fiber, the `k`-th initialized feature depends on the
outer-bias vector only through its `k`-th coordinate. -/
theorem outerFeature_outerBiasFiberReassembly
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (b : Fin n → ℝ) (k : Fin n) (x : ℝ) :
    outerFeature (decodeInitialization (outerBiasFiberReassembly n r e b)).1
      (decodeInitialization (outerBiasFiberReassembly n r e b)).2 k x =
      Real.sin (b k + outerBiasFiberPhaseOffset e k x) := by
  rfl

/-- Changing outer biases away from row `k` does not affect that row's
initialized outer feature. -/
theorem outerFeature_outerBiasFiberReassembly_eq_of_eq_at
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterBiasCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) (b b' : Fin n → ℝ) (k : Fin n)
    (x : ℝ) (h : b k = b' k) :
    outerFeature (decodeInitialization (outerBiasFiberReassembly n r e b)).1
      (decodeInitialization (outerBiasFiberReassembly n r e b)).2 k x =
      outerFeature (decodeInitialization (outerBiasFiberReassembly n r e b')).1
        (decodeInitialization (outerBiasFiberReassembly n r e b')).2 k x := by
  rw [outerFeature_outerBiasFiberReassembly, outerFeature_outerBiasFiberReassembly, h]

end

end MMNNTrain
