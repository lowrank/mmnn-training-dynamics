import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorResidual
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCovariance
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeAmplitudeReconstruction
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeLift

/-!
The frozen hidden-Taylor phase and its sine/cosine features factor through the
non-amplitude initialization environment.  The frozen residual and coefficient
energy are deliberately excluded: they retain the output-amplitude block.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The hidden-Taylor outer phase is unchanged when the fixed block and the
hidden bias and weight blocks agree. -/
theorem outerPhaseHiddenTaylorCandidate_eq_of_fixed_hidden_eq
    {n r : ℕ} (fixed fixed' : FixedParameters n r)
    (trainable trainable' : TrainableParameters n r)
    (hfixed : fixed = fixed')
    (hhiddenBias : ∀ i, trainable.hiddenBias i = trainable'.hiddenBias i)
    (hhiddenWeight : ∀ i j, trainable.hiddenWeight i j = trainable'.hiddenWeight i j)
    (k : Fin n) (M : ℕ) (x : ℝ) :
    outerPhaseHiddenTaylorCandidate fixed trainable k M x =
      outerPhaseHiddenTaylorCandidate fixed' trainable' k M x := by
  subst fixed'
  have hhiddenCoordinate (i : Fin r) :
      hiddenCoordinate fixed trainable i = hiddenCoordinate fixed trainable' i := by
    funext y
    unfold hiddenCoordinate
    rw [hhiddenBias i]
    apply congrArg (fun q ↦ trainable'.hiddenBias i + q)
    apply Finset.sum_congr rfl
    intro j _
    rw [hhiddenWeight i j]
  unfold outerPhaseHiddenTaylorCandidate
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hhiddenCoordinate i]

/-- The hidden-Taylor phase ignores precisely the output-amplitude coordinates
of a raw initialization sample. -/
theorem outerPhaseHiddenTaylorCandidate_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} (z z' : InitializationCoordinate n r → ℝ)
    (h : initializationAgreesOnNonAmplitudeCoordinates z z')
    (k : Fin n) (M : ℕ) (x : ℝ) :
    outerPhaseHiddenTaylorCandidate
        (decodeInitialization z).1 (decodeInitialization z).2 k M x =
      outerPhaseHiddenTaylorCandidate
        (decodeInitialization z').1 (decodeInitialization z').2 k M x := by
  apply outerPhaseHiddenTaylorCandidate_eq_of_fixed_hidden_eq
  · exact decodeInitialization_fixed_eq_of_agreeOnNonAmplitudeCoordinates z z' h
  · exact (decodeInitialization_nonAmplitudeTrainable_eq_of_agreeOnNonAmplitudeCoordinates
      z z' h).2.1
  · exact (decodeInitialization_nonAmplitudeTrainable_eq_of_agreeOnNonAmplitudeCoordinates
      z z' h).2.2

/-- The raw hidden-Taylor phase equals the phase at the canonical representative
of its complete non-amplitude environment. -/
theorem outerPhaseHiddenTaylorCandidate_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (k : Fin n) (M : ℕ) (x : ℝ) :
    outerPhaseHiddenTaylorCandidate
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 k M x =
      outerPhaseHiddenTaylorCandidate
        (decodeInitialization z).1 (decodeInitialization z).2 k M x := by
  apply outerPhaseHiddenTaylorCandidate_eq_of_fixed_hidden_eq
  · exact decodeInitialization_fixed_eq_nonAmplitudeEnvironmentLift
      (nonAmplitudeEnvironmentTuple n r z) z rfl
  · exact (decodeInitialization_nonAmplitudeTrainable_eq_nonAmplitudeEnvironmentLift
      (nonAmplitudeEnvironmentTuple n r z) z rfl).2.1
  · exact (decodeInitialization_nonAmplitudeTrainable_eq_nonAmplitudeEnvironmentLift
      (nonAmplitudeEnvironmentTuple n r z) z rfl).2.2

/-- Reinserting arbitrary output amplitudes leaves the hidden-Taylor phase at
the canonical non-amplitude representative unchanged. -/
theorem outerPhaseHiddenTaylorCandidate_amplitudeLift_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (k : Fin n) (M : ℕ) (x : ℝ) :
    outerPhaseHiddenTaylorCandidate
        (decodeInitialization (nonAmplitudeEnvironmentAmplitudeLift n r e a)).1
        (decodeInitialization (nonAmplitudeEnvironmentAmplitudeLift n r e a)).2 k M x =
      outerPhaseHiddenTaylorCandidate
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k M x := by
  apply outerPhaseHiddenTaylorCandidate_eq_of_agreeOnNonAmplitudeCoordinates
  intro c hc
  let q : (Finset.univ \ initializationOutputAmplitudeCoordinates n r :
      Finset (InitializationCoordinate n r)) :=
    ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      intro houtput
      rcases Finset.mem_image.mp houtput with ⟨k, -, rfl⟩
      exact hc k rfl⟩⟩
  have htuple : nonAmplitudeEnvironmentTuple n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e a) =
      nonAmplitudeEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e) := by
    rw [nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentAmplitudeLift,
      nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  exact congrFun htuple q

/-- The raw frozen hidden-Taylor phase factors through the canonical
non-amplitude representative. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_apply_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (k : Fin n) (t : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))) k t =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z) k t := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_apply,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase_apply]
  exact outerPhaseHiddenTaylorCandidate_eq_nonAmplitudeEnvironmentLift z k M (2 * t - 1)

/-- The raw frozen sine feature factors through the canonical non-amplitude
representative. -/
theorem
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (k : Fin n) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))) k x =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z) k x := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply]
  exact congrArg Real.sin
    (outerPhaseHiddenTaylorCandidate_eq_nonAmplitudeEnvironmentLift z k M x)

/-- The raw frozen cosine feature factors through the canonical non-amplitude
representative. -/
theorem
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ)
    (k : Fin n) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))) k x =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z) k x := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply]
  exact congrArg Real.cos
    (outerPhaseHiddenTaylorCandidate_eq_nonAmplitudeEnvironmentLift z k M x)

/-- The frozen cosine row is fixed by the non-amplitude environment before the
output-amplitude vector is reinserted. -/
theorem
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_amplitudeLift_eq_nonAmplitudeLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (M : ℕ) (k : Fin n) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) k x =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_apply]
  exact congrArg Real.cos
    (outerPhaseHiddenTaylorCandidate_amplitudeLift_eq_nonAmplitudeEnvironmentLift e a k M x)

/-- The normalized `L²` frozen cosine row is already determined before the
output-amplitude vector is sampled. -/
theorem
    frozenCosineFeatureL2_amplitudeLift_eq_nonAmplitudeLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (M : ℕ) (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) k =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k := by
  apply Lp.ext
  filter_upwards [
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae
      n r M
      (outerWeightMatrixEnvironmentTuple n r
        (nonAmplitudeEnvironmentAmplitudeLift n r e a))
      (initializationOuterWeightMatrix n r
        (nonAmplitudeEnvironmentAmplitudeLift n r e a)) k,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae
      n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k] with
      x hlift hcanonical
  rw [hlift, hcanonical]
  exact
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_amplitudeLift_eq_nonAmplitudeLift
      e a M k x

/-- The standardized cosine covariance itself is fixed after conditioning on
the complete non-amplitude environment; the standardized coefficients remain
explicit inputs. -/
theorem
    frozenStandardizedCosineCovariance_amplitudeLift_eq_nonAmplitudeLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a ξ : Fin n → ℝ) (M : ℕ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) ξ =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) ξ := by
  have hrows :
      (fun k ↦ ξ k • outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) k) =
        (fun k ↦ ξ k • outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k) := by
    funext k
    rw [frozenCosineFeatureL2_amplitudeLift_eq_nonAmplitudeLift]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance
  rw [hrows]

/-- At a raw initialization sample, the standardized cosine covariance can be
written using the canonical representative of its non-amplitude environment. -/
theorem
    frozenStandardizedCosineCovariance_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (M : ℕ) (ξ : Fin n → ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z) ξ =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))) ξ := by
  simpa only [nonAmplitudeEnvironmentAmplitudeLift_reconstruct] using
    (frozenStandardizedCosineCovariance_amplitudeLift_eq_nonAmplitudeLift
      (nonAmplitudeEnvironmentTuple n r z) (initializationOutputAmplitudeVector n r z) ξ M)

end

end MMNNTrain
