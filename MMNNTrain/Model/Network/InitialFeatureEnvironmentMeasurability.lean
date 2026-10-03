import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeEnvironment
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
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
def initialInnerFeatureFromEnvironment {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (j : Fin n) (x : ℝ) : ℝ :=
  Real.sin (environmentInnerFrequency j e * x + environmentInnerPhase j e)

/-- The fixed outer weight, evaluated directly from the complementary finite
environment. -/
def initialOuterWeightFromEnvironment {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r) : ℝ :=
  environmentOuterWeight k i e

/-- The initial output bias, evaluated directly from the complementary finite
environment. -/
def initialOutputBiasFromEnvironment {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) : ℝ :=
  e (nonAmplitudeCoordinate .outputBias (by simp))

/-- The initial hidden-coordinate expression, evaluated directly from the
complementary finite environment. -/
def initialHiddenCoordinateFromEnvironment {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (i : Fin r) (x : ℝ) : ℝ :=
  environmentHiddenBias i e +
    ∑ j, environmentHiddenWeight i j e *
      initialInnerFeatureFromEnvironment e j x

/-- The initial outer phase, evaluated directly from the complementary finite
environment. -/
def initialOuterPhaseFromEnvironment {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) (x : ℝ) : ℝ :=
  environmentOuterBias k e +
    ∑ i, initialOuterWeightFromEnvironment e k i *
      initialHiddenCoordinateFromEnvironment e i x

/-- The initial outer feature, evaluated directly from the complementary
finite environment. -/
def initialOuterFeatureFromEnvironment {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) (x : ℝ) : ℝ :=
  Real.sin (initialOuterPhaseFromEnvironment e k x)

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

/-- The direct initial inner-feature scalar is measurable in the finite
complementary initialization environment. -/
theorem measurable_initialInnerFeatureFromEnvironment {n r : ℕ}
    (j : Fin n) (x : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      initialInnerFeatureFromEnvironment e j x) := by
  unfold initialInnerFeatureFromEnvironment
  exact (((measurable_environmentInnerFrequency j).mul_const x).add
    (measurable_environmentInnerPhase j)).sin

/-- The direct initial outer-weight scalar is measurable in the finite
complementary initialization environment. -/
theorem measurable_initialOuterWeightFromEnvironment {n r : ℕ}
    (k : Fin n) (i : Fin r) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      initialOuterWeightFromEnvironment e k i) :=
  measurable_environmentOuterWeight k i

/-- The direct initial output-bias scalar is measurable in the finite
complementary initialization environment. -/
theorem measurable_initialOutputBiasFromEnvironment {n r : ℕ} :
    Measurable (initialOutputBiasFromEnvironment (n := n) (r := r)) :=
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
    (measurable_initialInnerFeatureFromEnvironment j x)

/-- The direct initial outer-phase scalar is measurable in the finite
complementary initialization environment. -/
theorem measurable_initialOuterPhaseFromEnvironment {n r : ℕ}
    (k : Fin n) (x : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      initialOuterPhaseFromEnvironment e k x) := by
  unfold initialOuterPhaseFromEnvironment
  apply (measurable_environmentOuterBias k).add
  apply Finset.measurable_sum _
  intro i hi
  exact (measurable_initialOuterWeightFromEnvironment k i).mul
    (measurable_initialHiddenCoordinateFromEnvironment i x)

/-- The direct initial outer-feature scalar is measurable in the finite
complementary initialization environment. -/
theorem measurable_initialOuterFeatureFromEnvironment {n r : ℕ}
    (k : Fin n) (x : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      initialOuterFeatureFromEnvironment e k x) := by
  unfold initialOuterFeatureFromEnvironment
  exact (measurable_initialOuterPhaseFromEnvironment k x).sin

/-- The initial inner feature is jointly continuous in the complementary
environment and the source coordinate. -/
theorem continuous_uncurry_initialInnerFeatureFromEnvironment {n r : ℕ}
    (j : Fin n) :
    Continuous (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialInnerFeatureFromEnvironment ex.1 j ex.2) := by
  unfold initialInnerFeatureFromEnvironment environmentInnerFrequency environmentInnerPhase
  exact Real.continuous_sin.comp
    (((continuous_apply _).comp continuous_fst).mul continuous_snd |>.add
      ((continuous_apply _).comp continuous_fst))

/-- The initial outer weight is jointly continuous in the complementary
environment and the source coordinate. -/
theorem continuous_uncurry_initialOuterWeightFromEnvironment {n r : ℕ}
    (k : Fin n) (i : Fin r) :
    Continuous (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialOuterWeightFromEnvironment ex.1 k i) := by
  unfold initialOuterWeightFromEnvironment environmentOuterWeight
  exact (continuous_apply _).comp continuous_fst

/-- The initial hidden coordinate is jointly continuous in the complementary
environment and the source coordinate. -/
theorem continuous_uncurry_initialHiddenCoordinateFromEnvironment {n r : ℕ}
    (i : Fin r) :
    Continuous (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialHiddenCoordinateFromEnvironment ex.1 i ex.2) := by
  unfold initialHiddenCoordinateFromEnvironment environmentHiddenBias environmentHiddenWeight
  apply ((continuous_apply _).comp continuous_fst).add
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply _).comp continuous_fst).mul
    (continuous_uncurry_initialInnerFeatureFromEnvironment j)

/-- The initial outer phase is jointly continuous in the complementary
environment and the source coordinate. -/
theorem continuous_uncurry_initialOuterPhaseFromEnvironment {n r : ℕ}
    (k : Fin n) :
    Continuous (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialOuterPhaseFromEnvironment ex.1 k ex.2) := by
  unfold initialOuterPhaseFromEnvironment environmentOuterBias
  apply ((continuous_apply _).comp continuous_fst).add
  apply continuous_finsetSum
  intro i _
  exact (continuous_uncurry_initialOuterWeightFromEnvironment k i).mul
    (continuous_uncurry_initialHiddenCoordinateFromEnvironment i)

/-- The initial outer feature is jointly continuous in the complementary
environment and the source coordinate. -/
theorem continuous_uncurry_initialOuterFeatureFromEnvironment {n r : ℕ}
    (k : Fin n) :
    Continuous (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialOuterFeatureFromEnvironment ex.1 k ex.2) := by
  unfold initialOuterFeatureFromEnvironment
  exact Real.continuous_sin.comp
    (continuous_uncurry_initialOuterPhaseFromEnvironment k)

/-- The initial inner feature is jointly smooth in the complementary
environment and the source coordinate. -/
theorem contDiff_uncurry_initialInnerFeatureFromEnvironment {n r : ℕ}
    (j : Fin n) :
    ContDiff ℝ ⊤ (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialInnerFeatureFromEnvironment ex.1 j ex.2) := by
  unfold initialInnerFeatureFromEnvironment environmentInnerFrequency environmentInnerPhase
  exact Real.contDiff_sin.comp
    (((contDiff_apply ℝ ℝ _).comp contDiff_fst).mul contDiff_snd |>.add
      ((contDiff_apply ℝ ℝ _).comp contDiff_fst))

/-- The initial outer weight is jointly smooth in the complementary
environment and the source coordinate. -/
theorem contDiff_uncurry_initialOuterWeightFromEnvironment {n r : ℕ}
    (k : Fin n) (i : Fin r) :
    ContDiff ℝ ⊤ (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialOuterWeightFromEnvironment ex.1 k i) := by
  unfold initialOuterWeightFromEnvironment environmentOuterWeight
  exact (contDiff_apply ℝ ℝ _).comp contDiff_fst

/-- The initial hidden coordinate is jointly smooth in the complementary
environment and the source coordinate. -/
theorem contDiff_uncurry_initialHiddenCoordinateFromEnvironment {n r : ℕ}
    (i : Fin r) :
    ContDiff ℝ ⊤ (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialHiddenCoordinateFromEnvironment ex.1 i ex.2) := by
  unfold initialHiddenCoordinateFromEnvironment environmentHiddenBias environmentHiddenWeight
  apply ((contDiff_apply ℝ ℝ _).comp contDiff_fst).add
  apply ContDiff.sum
  intro j _
  exact ((contDiff_apply ℝ ℝ _).comp contDiff_fst).mul
    (contDiff_uncurry_initialInnerFeatureFromEnvironment j)

/-- The initial outer phase is jointly smooth in the complementary environment
and the source coordinate. -/
theorem contDiff_uncurry_initialOuterPhaseFromEnvironment {n r : ℕ}
    (k : Fin n) :
    ContDiff ℝ ⊤ (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialOuterPhaseFromEnvironment ex.1 k ex.2) := by
  unfold initialOuterPhaseFromEnvironment environmentOuterBias
  apply ((contDiff_apply ℝ ℝ _).comp contDiff_fst).add
  apply ContDiff.sum
  intro i _
  exact (contDiff_uncurry_initialOuterWeightFromEnvironment k i).mul
    (contDiff_uncurry_initialHiddenCoordinateFromEnvironment i)

/-- The initial outer feature is jointly smooth in the complementary
environment and the source coordinate. -/
theorem contDiff_uncurry_initialOuterFeatureFromEnvironment {n r : ℕ}
    (k : Fin n) :
    ContDiff ℝ ⊤ (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialOuterFeatureFromEnvironment ex.1 k ex.2) := by
  unfold initialOuterFeatureFromEnvironment
  exact Real.contDiff_sin.comp (contDiff_uncurry_initialOuterPhaseFromEnvironment k)

/-- The initial outer feature is jointly measurable in the complementary
environment and the source coordinate. -/
theorem measurable_uncurry_initialOuterFeatureFromEnvironment {n r : ℕ}
    (k : Fin n) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      initialOuterFeatureFromEnvironment ex.1 k ex.2) :=
  (continuous_uncurry_initialOuterFeatureFromEnvironment k).measurable

/-- The direct inner feature realizes the decoded initial fixed feature. -/
theorem initialInnerFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (j : Fin n) (x : ℝ) :
    initialInnerFeatureFromEnvironment (nonAmplitudeEnvironmentTuple n r z) j x =
      innerFeature (decodeInitialization z).1 j x := by
  rfl

/-- The direct outer weight realizes the decoded initial fixed outer weight. -/
theorem initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (k : Fin n) (i : Fin r) :
    initialOuterWeightFromEnvironment (nonAmplitudeEnvironmentTuple n r z) k i =
      (decodeInitialization z).1.outerWeight k i := by
  rfl

/-- The direct output bias realizes the decoded initial output bias. -/
theorem initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) :
    initialOutputBiasFromEnvironment (nonAmplitudeEnvironmentTuple n r z) =
      (decodeInitialization z).2.outputBias := by
  rfl

/-- The direct hidden-coordinate expression realizes the decoded initial
hidden coordinate on the complementary tuple of a raw sample. -/
theorem initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (i : Fin r) (x : ℝ) :
    initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x =
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x := by
  change z (.hiddenBias i) +
      ∑ j, z (.hiddenWeight i j) * initialInnerFeatureFromEnvironment
        (nonAmplitudeEnvironmentTuple n r z) j x =
    (decodeInitialization z).2.hiddenBias i +
      ∑ j, (decodeInitialization z).2.hiddenWeight i j *
        Real.sin ((decodeInitialization z).1.innerFrequency j * x +
          (decodeInitialization z).1.innerPhase j)
  rfl

/-- The direct outer phase realizes the decoded initial outer phase. -/
theorem initialOuterPhaseFromEnvironment_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (k : Fin n) (x : ℝ) :
    initialOuterPhaseFromEnvironment (nonAmplitudeEnvironmentTuple n r z) k x =
      outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x := by
  change z (.outerBias k) +
      ∑ i, z (.outerWeight k i) *
        initialHiddenCoordinateFromEnvironment (nonAmplitudeEnvironmentTuple n r z) i x =
    (decodeInitialization z).1.outerBias k +
      ∑ i, (decodeInitialization z).1.outerWeight k i *
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x
  simp only [initialHiddenCoordinateFromEnvironment_nonAmplitudeEnvironmentTuple]
  rfl

/-- The direct outer-feature expression realizes the decoded initial outer
feature on the complementary tuple of a raw sample. -/
theorem initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (k : Fin n) (x : ℝ) :
    initialOuterFeatureFromEnvironment (nonAmplitudeEnvironmentTuple n r z) k x =
      outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x := by
  unfold initialOuterFeatureFromEnvironment
  rw [initialOuterPhaseFromEnvironment_nonAmplitudeEnvironmentTuple]
  rfl

end

end MMNNTrain
