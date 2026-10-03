import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeEnvironment
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeInvariance

/-!
A canonical raw-coordinate representative of the complementary initialization
environment.  Output amplitudes are set to zero; all remaining coordinates
are recovered exactly.  This is deterministic factorization data only.
-/

namespace MMNNTrain

noncomputable section

/-- Lift a complementary initialization environment to a raw sample by
setting every output-amplitude coordinate to zero. -/
def nonAmplitudeEnvironmentLift (n r : ℕ)
    (e : (Finset.univ \ initializationOutputAmplitudeCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    InitializationCoordinate n r → ℝ :=
  fun c => if hc : c ∈ initializationOutputAmplitudeCoordinates n r then 0 else
    e ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩⟩

/-- Taking the complementary tuple after the canonical lift recovers the
environment exactly. -/
theorem nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift
    {n r : ℕ} (e : (Finset.univ \ initializationOutputAmplitudeCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    nonAmplitudeEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e) = e := by
  funext c
  have hc : (c : InitializationCoordinate n r) ∉ initializationOutputAmplitudeCoordinates n r :=
    (Finset.mem_sdiff.mp c.2).2
  simp [nonAmplitudeEnvironmentTuple, nonAmplitudeEnvironmentLift, hc]

/-- The canonical lift agrees with a raw sample on every non-amplitude
coordinate whenever it was built from that sample's environment tuple. -/
theorem nonAmplitudeEnvironmentLift_agreesOnNonAmplitudeCoordinates
    {n r : ℕ} (e : (Finset.univ \ initializationOutputAmplitudeCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (he : e = nonAmplitudeEnvironmentTuple n r z) :
    initializationAgreesOnNonAmplitudeCoordinates
      (nonAmplitudeEnvironmentLift n r e) z := by
  subst e
  intro c hc
  unfold nonAmplitudeEnvironmentLift
  split_ifs with hAmplitude
  · rcases Finset.mem_image.mp hAmplitude with ⟨k, -, hk⟩
    exact False.elim (hc k hk.symm)
  · rfl

/-- Decoding the canonical lift preserves the fixed parameter block of every
raw sample with the same complementary environment. -/
theorem decodeInitialization_fixed_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (e : (Finset.univ \ initializationOutputAmplitudeCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (he : e = nonAmplitudeEnvironmentTuple n r z) :
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1 =
      (decodeInitialization z).1 :=
  decodeInitialization_fixed_eq_of_agreeOnNonAmplitudeCoordinates _ _
    (nonAmplitudeEnvironmentLift_agreesOnNonAmplitudeCoordinates e z he)

/-- Decoding the canonical lift preserves the output bias and both hidden
trainable blocks of every raw sample with the same complementary environment. -/
theorem decodeInitialization_nonAmplitudeTrainable_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (e : (Finset.univ \ initializationOutputAmplitudeCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (he : e = nonAmplitudeEnvironmentTuple n r z) :
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2.outputBias =
        (decodeInitialization z).2.outputBias ∧
      (∀ i, (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2.hiddenBias i =
        (decodeInitialization z).2.hiddenBias i) ∧
      ∀ i j, (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2.hiddenWeight i j =
        (decodeInitialization z).2.hiddenWeight i j :=
  decodeInitialization_nonAmplitudeTrainable_eq_of_agreeOnNonAmplitudeCoordinates _ _
    (nonAmplitudeEnvironmentLift_agreesOnNonAmplitudeCoordinates e z he)

end

end MMNNTrain
