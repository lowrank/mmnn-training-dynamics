import MMNNTrain.Model.Initialization.Initialization

/-!
Decoder-level invariance under changing one raw output-amplitude coordinate.
This is an initialization-only statement: it records exactly which decoded
blocks ignore that coordinate, without making any claim about trained curves.
-/

namespace MMNNTrain

noncomputable section

/-- Two raw initialization samples agree away from the designated
output-amplitude coordinate. -/
def initializationAgreesOffOutputAmplitude {n r : ℕ} (k : Fin n)
    (z z' : InitializationCoordinate n r → ℝ) : Prop :=
  ∀ c, c ≠ .outputAmplitude k → z c = z' c

/-- Two raw samples agree on every coordinate outside the complete
output-amplitude block. -/
def initializationAgreesOnNonAmplitudeCoordinates {n r : ℕ}
    (z z' : InitializationCoordinate n r → ℝ) : Prop :=
  ∀ c, (∀ k : Fin n, c ≠ .outputAmplitude k) → z c = z' c

private theorem fixedParameters_eq {n r : ℕ} (p q : FixedParameters n r)
    (hfrequency : p.innerFrequency = q.innerFrequency)
    (hphase : p.innerPhase = q.innerPhase)
    (hweight : p.outerWeight = q.outerWeight)
    (hbias : p.outerBias = q.outerBias) : p = q := by
  cases p
  cases q
  simp_all

/-- Agreement off one amplitude coordinate implies agreement on every
non-amplitude coordinate. -/
theorem initializationAgreesOnNonAmplitudeCoordinates_of_agreeOffOutputAmplitude
    {n r : ℕ} (k : Fin n) (z z' : InitializationCoordinate n r → ℝ)
    (h : initializationAgreesOffOutputAmplitude k z z') :
    initializationAgreesOnNonAmplitudeCoordinates z z' := by
  intro c hc
  exact h c (hc k)

/-- Agreement on the entire non-amplitude environment leaves every decoded
fixed parameter unchanged. -/
theorem decodeInitialization_fixed_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} (z z' : InitializationCoordinate n r → ℝ)
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') :
    (decodeInitialization z).1 = (decodeInitialization z').1 := by
  apply fixedParameters_eq <;> funext
  · rename_i j
    rw [decodeInitialization_innerFrequency, decodeInitialization_innerFrequency]
    apply h
    intro k hEq
    simp at hEq
  · rename_i j
    rw [decodeInitialization_innerPhase, decodeInitialization_innerPhase]
    apply h
    intro k hEq
    simp at hEq
  · rename_i i j
    rw [decodeInitialization_outerWeight, decodeInitialization_outerWeight]
    apply h
    intro k hEq
    simp at hEq
  · rename_i j
    rw [decodeInitialization_outerBias, decodeInitialization_outerBias]
    apply h
    intro k hEq
    simp at hEq

/-- Agreement on the entire non-amplitude environment leaves the other three
decoded trainable blocks unchanged. -/
theorem decodeInitialization_nonAmplitudeTrainable_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} (z z' : InitializationCoordinate n r → ℝ)
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') :
    (decodeInitialization z).2.outputBias = (decodeInitialization z').2.outputBias ∧
      (∀ i, (decodeInitialization z).2.hiddenBias i = (decodeInitialization z').2.hiddenBias i) ∧
      ∀ i j, (decodeInitialization z).2.hiddenWeight i j =
        (decodeInitialization z').2.hiddenWeight i j := by
  constructor
  · rw [decodeInitialization_outputBias, decodeInitialization_outputBias]
    apply h
    intro k hEq
    simp at hEq
  constructor
  · intro i
    rw [decodeInitialization_hiddenBias, decodeInitialization_hiddenBias]
    apply h
    intro k hEq
    simp at hEq
  · intro i j
    rw [decodeInitialization_hiddenWeight, decodeInitialization_hiddenWeight]
    apply h
    intro k hEq
    simp at hEq

/-- Changing only one raw output-amplitude coordinate leaves every decoded
fixed parameter unchanged. -/
theorem decodeInitialization_fixed_eq_of_agreeOffOutputAmplitude
    {n r : ℕ} (k : Fin n) (z z' : InitializationCoordinate n r → ℝ)
    (h : initializationAgreesOffOutputAmplitude k z z') :
    (decodeInitialization z).1 = (decodeInitialization z').1 :=
  decodeInitialization_fixed_eq_of_agreeOnNonAmplitudeCoordinates z z'
    (initializationAgreesOnNonAmplitudeCoordinates_of_agreeOffOutputAmplitude k z z' h)

/-- Changing only one raw output-amplitude coordinate leaves the other three
decoded trainable blocks unchanged. -/
theorem decodeInitialization_nonAmplitudeTrainable_eq_of_agreeOffOutputAmplitude
    {n r : ℕ} (k : Fin n) (z z' : InitializationCoordinate n r → ℝ)
    (h : initializationAgreesOffOutputAmplitude k z z') :
    (decodeInitialization z).2.outputBias = (decodeInitialization z').2.outputBias ∧
      (∀ i, (decodeInitialization z).2.hiddenBias i = (decodeInitialization z').2.hiddenBias i) ∧
      ∀ i j, (decodeInitialization z).2.hiddenWeight i j =
        (decodeInitialization z').2.hiddenWeight i j :=
  decodeInitialization_nonAmplitudeTrainable_eq_of_agreeOnNonAmplitudeCoordinates z z'
    (initializationAgreesOnNonAmplitudeCoordinates_of_agreeOffOutputAmplitude k z z' h)

end

end MMNNTrain
