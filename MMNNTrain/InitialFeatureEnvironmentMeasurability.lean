import MMNNTrain.InitializationAmplitudeEnvironment
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
Measurability of the initial hidden and outer features as functions of the
finite complementary initialization environment.  The definitions here use
the scalar coordinates directly, rather than equipping the named parameter
records with measurable-space instances.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The finite tuple of all initialization coordinates except output
amplitudes. -/
abbrev NonAmplitudeEnvironment (n r : ℕ) :=
  (Finset.univ \ initializationOutputAmplitudeCoordinates n r :
    Finset (InitializationCoordinate n r)) → ℝ

private def nonAmplitudeCoordinate {n r : ℕ}
    (c : InitializationCoordinate n r)
    (hc : ∀ k : Fin n, c ≠ .outputAmplitude k) :
    (Finset.univ \ initializationOutputAmplitudeCoordinates n r :
      Finset (InitializationCoordinate n r)) :=
  ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    intro h
    rcases Finset.mem_image.mp h with ⟨k, -, rfl⟩
    exact hc k rfl⟩⟩

private def environmentInnerFrequency {n r : ℕ} (j : Fin n) :
    NonAmplitudeEnvironment n r → ℝ :=
  fun e => e (nonAmplitudeCoordinate (.innerFrequency j) (by simp))

private def environmentInnerPhase {n r : ℕ} (j : Fin n) :
    NonAmplitudeEnvironment n r → ℝ :=
  fun e => e (nonAmplitudeCoordinate (.innerPhase j) (by simp))

private def environmentOuterWeight {n r : ℕ} (k : Fin n) (i : Fin r) :
    NonAmplitudeEnvironment n r → ℝ :=
  fun e => e (nonAmplitudeCoordinate (.outerWeight k i) (by simp))

private def environmentOuterBias {n r : ℕ} (k : Fin n) :
    NonAmplitudeEnvironment n r → ℝ :=
  fun e => e (nonAmplitudeCoordinate (.outerBias k) (by simp))

private def environmentHiddenBias {n r : ℕ} (i : Fin r) :
    NonAmplitudeEnvironment n r → ℝ :=
  fun e => e (nonAmplitudeCoordinate (.hiddenBias i) (by simp))

private def environmentHiddenWeight {n r : ℕ} (i : Fin r) (j : Fin n) :
    NonAmplitudeEnvironment n r → ℝ :=
  fun e => e (nonAmplitudeCoordinate (.hiddenWeight i j) (by simp))

/-- The initial hidden-coordinate expression, evaluated directly from the
complementary finite environment. -/
def initialHiddenCoordinateFromEnvironment {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (i : Fin r) (x : ℝ) : ℝ :=
  environmentHiddenBias i e +
    ∑ j, environmentHiddenWeight i j e *
      Real.sin (environmentInnerFrequency j e * x + environmentInnerPhase j e)

/-- The initial outer feature, evaluated directly from the complementary
finite environment. -/
def initialOuterFeatureFromEnvironment {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) (x : ℝ) : ℝ :=
  Real.sin (environmentOuterBias k e +
    ∑ i, environmentOuterWeight k i e * initialHiddenCoordinateFromEnvironment e i x)

private theorem measurable_environmentInnerFrequency {n r : ℕ} (j : Fin n) :
    Measurable (environmentInnerFrequency (r := r) j) :=
  measurable_pi_apply _

private theorem measurable_environmentInnerPhase {n r : ℕ} (j : Fin n) :
    Measurable (environmentInnerPhase (r := r) j) :=
  measurable_pi_apply _

private theorem measurable_environmentOuterWeight {n r : ℕ} (k : Fin n) (i : Fin r) :
    Measurable (environmentOuterWeight k i) :=
  measurable_pi_apply _

private theorem measurable_environmentOuterBias {n r : ℕ} (k : Fin n) :
    Measurable (environmentOuterBias (r := r) k) :=
  measurable_pi_apply _

private theorem measurable_environmentHiddenBias {n r : ℕ} (i : Fin r) :
    Measurable (environmentHiddenBias (n := n) i) :=
  measurable_pi_apply _

private theorem measurable_environmentHiddenWeight {n r : ℕ} (i : Fin r) (j : Fin n) :
    Measurable (environmentHiddenWeight i j) :=
  measurable_pi_apply _

/-- The direct initial hidden-coordinate scalar is measurable in the finite
complementary initialization environment. -/
theorem measurable_initialHiddenCoordinateFromEnvironment {n r : ℕ}
    (i : Fin r) (x : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      initialHiddenCoordinateFromEnvironment e i x) := by
  unfold initialHiddenCoordinateFromEnvironment
  apply (measurable_environmentHiddenBias i).add
  apply Finset.measurable_sum _
  intro j hj
  exact (measurable_environmentHiddenWeight i j).mul
    (((measurable_environmentInnerFrequency j).mul_const x).add
      (measurable_environmentInnerPhase j)).sin

/-- The direct initial outer-feature scalar is measurable in the finite
complementary initialization environment. -/
theorem measurable_initialOuterFeatureFromEnvironment {n r : ℕ}
    (k : Fin n) (x : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      initialOuterFeatureFromEnvironment e k x) := by
  unfold initialOuterFeatureFromEnvironment
  apply ((measurable_environmentOuterBias k).add ?_).sin
  apply Finset.measurable_sum _
  intro i hi
  exact (measurable_environmentOuterWeight k i).mul
    (measurable_initialHiddenCoordinateFromEnvironment i x)

/-- The direct hidden-coordinate expression realizes the decoded initial
hidden coordinate on the complementary tuple of a raw sample. -/
theorem initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (i : Fin r) (x : ℝ) :
    initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x =
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x := by
  change z (.hiddenBias i) +
      ∑ j, z (.hiddenWeight i j) * Real.sin (z (.innerFrequency j) * x + z (.innerPhase j)) =
    (decodeInitialization z).2.hiddenBias i +
      ∑ j, (decodeInitialization z).2.hiddenWeight i j *
        Real.sin ((decodeInitialization z).1.innerFrequency j * x +
          (decodeInitialization z).1.innerPhase j)
  rfl

/-- The direct outer-feature expression realizes the decoded initial outer
feature on the complementary tuple of a raw sample. -/
theorem initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (k : Fin n) (x : ℝ) :
    initialOuterFeatureFromEnvironment (nonAmplitudeEnvironmentTuple n r z) k x =
      outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x := by
  change Real.sin (z (.outerBias k) +
      ∑ i, z (.outerWeight k i) *
        initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x) =
    Real.sin ((decodeInitialization z).1.outerBias k +
      ∑ i, (decodeInitialization z).1.outerWeight k i *
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x)
  simp only [initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple]
  rfl

end

end MMNNTrain
