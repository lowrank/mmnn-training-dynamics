import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixConditionalLaw

/-!
Raw-coordinate reassembly from the common non-outer-feature environment and
the complete array of outer phase/weight row pairs.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Reassemble an initialization sample from its common non-outer-feature
environment and its complete outer phase/weight row array. -/
def outerFeatureMatrixReassembly (n r : ℕ)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) : InitializationCoordinate n r → ℝ
  | .innerFrequency j =>
      e ⟨.innerFrequency j, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩
  | .innerPhase j =>
      e ⟨.innerPhase j, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩
  | .outerWeight k i => (rows k).2 i
  | .outerBias k => (rows k).1
  | .outputBias =>
      e ⟨.outputBias, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩
  | .outputAmplitude k =>
      e ⟨.outputAmplitude k, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩
  | .hiddenBias i =>
      e ⟨.hiddenBias i, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩
  | .hiddenWeight i j =>
      e ⟨.hiddenWeight i j, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩

/-- The reassembled sample recovers its prescribed common non-outer-feature
environment. -/
theorem outerFeatureMatrixEnvironmentTuple_outerFeatureMatrixReassembly
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    outerFeatureMatrixEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows) = e := by
  funext c
  rcases c with ⟨c, hc⟩
  cases c <;>
    simp [outerFeatureMatrixEnvironmentTuple, outerFeatureMatrixReassembly,
      initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
      initializationOuterWeightCoordinates] at hc ⊢

/-- The reassembled sample recovers its prescribed complete outer row array. -/
theorem initializationOuterFeatureMatrix_outerFeatureMatrixReassembly
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) :
    initializationOuterFeatureMatrix n r (outerFeatureMatrixReassembly n r e rows) = rows := by
  funext k
  rfl

/-- Splitting an initialization sample into its common environment and
complete outer rows, then reassembling, is exact. -/
theorem outerFeatureMatrixReassembly_environment_rows_eq
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    outerFeatureMatrixReassembly n r (outerFeatureMatrixEnvironmentTuple n r z)
      (initializationOuterFeatureMatrix n r z) = z := by
  funext c
  cases c <;> rfl

/-- Reassembly is measurable jointly in the common environment and complete
outer row array. -/
theorem measurable_outerFeatureMatrixReassembly (n r : ℕ) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixReassembly n r p.1 p.2) := by
  refine measurable_pi_lambda _ fun c ↦ ?_
  cases c <;> dsimp [outerFeatureMatrixReassembly] <;> fun_prop

/-- The row-local non-bias phase offset determined by the common environment
and one outer-weight vector. -/
def outerFeatureMatrixRowPhaseOffset {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (_k : Fin n) (w : Fin r → ℝ) (x : ℝ) : ℝ :=
  ∑ i, w i *
    (e ⟨.hiddenBias i, by
      simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
        initializationOuterWeightCoordinates]⟩ +
      ∑ j, e ⟨.hiddenWeight i j, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩ *
        Real.sin
          (e ⟨.innerFrequency j, by
            simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
              initializationOuterWeightCoordinates]⟩ * x +
            e ⟨.innerPhase j, by
              simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
                initializationOuterWeightCoordinates]⟩))

/-- On the common environment fiber, the initialized feature in row `k`
depends on the outer rows only through its own phase/weight pair. -/
theorem outerFeature_outerFeatureMatrixReassembly
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) (k : Fin n) (x : ℝ) :
    outerFeature (decodeInitialization (outerFeatureMatrixReassembly n r e rows)).1
      (decodeInitialization (outerFeatureMatrixReassembly n r e rows)).2 k x =
      Real.sin ((rows k).1 + outerFeatureMatrixRowPhaseOffset e k (rows k).2 x) := by
  rfl

/-- Changing complete outer rows away from `k` leaves row `k`'s initialized
feature unchanged on a fixed common environment fiber. -/
theorem outerFeature_outerFeatureMatrixReassembly_eq_of_eq_at
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (rows rows' : Fin n → ℝ × (Fin r → ℝ)) (k : Fin n) (x : ℝ)
    (h : rows k = rows' k) :
    outerFeature (decodeInitialization (outerFeatureMatrixReassembly n r e rows)).1
      (decodeInitialization (outerFeatureMatrixReassembly n r e rows)).2 k x =
      outerFeature (decodeInitialization (outerFeatureMatrixReassembly n r e rows')).1
        (decodeInitialization (outerFeatureMatrixReassembly n r e rows')).2 k x := by
  rw [outerFeature_outerFeatureMatrixReassembly,
    outerFeature_outerFeatureMatrixReassembly, h]

end

end MMNNTrain
