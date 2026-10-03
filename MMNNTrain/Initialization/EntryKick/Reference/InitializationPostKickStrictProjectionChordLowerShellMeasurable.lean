import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictProjectionChordLowerShell

/-!
# Measurability of the projected lower-chord shell

For each fixed compactified endpoint, the post-kick hidden chord energy is
continuous in the exposed environment/high pair.  The uniform lower event is
an arbitrary intersection of these closed endpoint conditions, hence is
closed and Borel measurable.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- One coordinate of the post-kick compactified chord of the frozen-high
sample, as a function of the exposed environment/high pair. -/
noncomputable def strictProjectionFrozenHighChordCoordinate
    (target : RealTrigPolynomial) {n r : ℕ} (expansion : ℝ)
    (eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n)
    (k : CompactifiedChordEndpoint) (i : Fin r) : ℝ :=
  hiddenCoordinateCompactifiedDividedDifference
    (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1
    (initializationPostFirstKickStrictFrozenHighParameters target (etaKick n r expansion)
      eh.1 eh.2) i k.1.1 k.1.2

private theorem continuous_strictProjectionFrozenHighInitialFrequency
    {n r : ℕ} (j : Fin n) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1.innerFrequency j) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2 (.innerFrequency j))
  exact continuous_initializationPostFirstKickStrictFrozenHighSample_coordinate _

private theorem continuous_strictProjectionFrozenHighInitialPhase
    {n r : ℕ} (j : Fin n) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1.innerPhase j) := by
  change Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    initializationPostFirstKickStrictFrozenHighSample eh.1 eh.2 (.innerPhase j))
  exact continuous_initializationPostFirstKickStrictFrozenHighSample_coordinate _

private theorem continuous_strictProjectionFrozenHighPostKickHiddenCoordinate
    (target : RealTrigPolynomial) {n r : ℕ} (expansion : ℝ) (i : Fin r) (x : ℝ) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      hiddenCoordinate
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1
        (initializationPostFirstKickStrictFrozenHighParameters target
          (etaKick n r expansion) eh.1 eh.2) i x) := by
  unfold hiddenCoordinate innerFeature
  apply (continuous_initializationPostFirstKickStrictFrozenHighParameters_hiddenBias
    target (etaKick n r expansion) i).add
  apply continuous_finsetSum
  intro j _
  have hphase :=
    (continuous_strictProjectionFrozenHighInitialFrequency (n := n) (r := r) j).mul
      (continuous_const : Continuous (fun _ : NonAmplitudeEnvironment n r ×
        InitialAmplitudeEuclideanSpace n ↦ x)) |>.add
        (continuous_strictProjectionFrozenHighInitialPhase (n := n) (r := r) j)
  exact
    (continuous_initializationPostFirstKickStrictFrozenHighParameters_hiddenWeight
      target (etaKick n r expansion) i j).mul (Real.continuous_sin.comp hphase)

private theorem continuous_strictProjectionFrozenHighPostKickHiddenDerivative
    (target : RealTrigPolynomial) {n r : ℕ} (expansion : ℝ) (i : Fin r) (x : ℝ) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      deriv (hiddenCoordinate
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1
        (initializationPostFirstKickStrictFrozenHighParameters target
          (etaKick n r expansion) eh.1 eh.2) i) x) := by
  have hformula :
      (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        deriv (hiddenCoordinate
          (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1
          (initializationPostFirstKickStrictFrozenHighParameters target
            (etaKick n r expansion) eh.1 eh.2) i) x) =
      fun eh ↦ ∑ j,
        (initializationPostFirstKickStrictFrozenHighParameters target
          (etaKick n r expansion) eh.1 eh.2).hiddenWeight i j *
          (((decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1).innerFrequency j *
            Real.cos (((decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1).innerFrequency j * x +
              ((decodeInitialization
                (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1).innerPhase j)) := by
    funext eh
    exact (hasDerivAt_hiddenCoordinate
      (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1
      (initializationPostFirstKickStrictFrozenHighParameters target
        (etaKick n r expansion) eh.1 eh.2) i x).deriv
  rw [hformula]
  apply continuous_finsetSum
  intro j _
  have hfrequency :=
    continuous_strictProjectionFrozenHighInitialFrequency (n := n) (r := r) j
  have hphase :=
    continuous_strictProjectionFrozenHighInitialPhase (n := n) (r := r) j
  have hargument := (hfrequency.mul (continuous_const : Continuous
      (fun _ : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦ x))).add
        hphase
  have hcosine := Real.continuous_cos.comp hargument
  exact
    (continuous_initializationPostFirstKickStrictFrozenHighParameters_hiddenWeight
      target (etaKick n r expansion) i j).mul (hfrequency.mul hcosine)

/-- A fixed compactified chord coordinate is continuous even on the diagonal:
there the explicit analytic derivative is used, while off the diagonal the
denominator is a fixed nonzero scalar. -/
theorem continuous_strictProjectionFrozenHighChordCoordinate
    (target : RealTrigPolynomial) {n r : ℕ} (expansion : ℝ)
    (k : CompactifiedChordEndpoint) (i : Fin r) :
    Continuous (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      strictProjectionFrozenHighChordCoordinate target expansion eh k i) := by
  by_cases hxy : k.1.1 = k.1.2
  · simp only [strictProjectionFrozenHighChordCoordinate,
      hiddenCoordinateCompactifiedDividedDifference, hxy, ↓reduceIte]
    exact continuous_strictProjectionFrozenHighPostKickHiddenDerivative
      (n := n) (r := r) target expansion i k.1.2
  · simp only [strictProjectionFrozenHighChordCoordinate,
      hiddenCoordinateCompactifiedDividedDifference, hxy, ↓reduceIte]
    have hden : k.1.1 - k.1.2 ≠ 0 := sub_ne_zero.mpr hxy
    change Continuous (fun eh ↦
      (hiddenCoordinate
          (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1
          (initializationPostFirstKickStrictFrozenHighParameters target
            (etaKick n r expansion) eh.1 eh.2) i k.1.1 -
        hiddenCoordinate
          (decodeInitialization (initializationPostFirstKickStrictFrozenHighSampleMap eh)).1
          (initializationPostFirstKickStrictFrozenHighParameters target
            (etaKick n r expansion) eh.1 eh.2) i k.1.2) *
        (k.1.1 - k.1.2)⁻¹)
    exact (continuous_strictProjectionFrozenHighPostKickHiddenCoordinate
      (n := n) (r := r) target expansion i k.1.1).sub
        (continuous_strictProjectionFrozenHighPostKickHiddenCoordinate
          (n := n) (r := r) target expansion i k.1.2) |>.mul continuous_const

/-- The projected lower-chord environment shell is closed, as an arbitrary
intersection of the closed conditions at fixed compactified endpoints. -/
theorem isClosed_initializationPostKickStrictProjectionChordLowerEnvironmentShell
    {n r : ℕ} (target : RealTrigPolynomial) (expansion lower : ℝ) :
    IsClosed (initializationPostKickStrictProjectionChordLowerEnvironmentShell
      (n := n) (r := r) target expansion lower) := by
  have heq :
      initializationPostKickStrictProjectionChordLowerEnvironmentShell
          (n := n) (r := r) target expansion lower =
        ⋂ k : CompactifiedChordEndpoint,
          {eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n |
            lower ≤ ∑ i, (strictProjectionFrozenHighChordCoordinate
              target expansion eh k i) ^ 2} := by
    ext eh
    simp only [initializationPostKickStrictProjectionChordLowerEnvironmentShell,
      Set.mem_ofPred_eq, Set.mem_iInter,
      initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent,
      Set.mem_ofPred_eq, hiddenCurveCompactifiedDividedDifference,
      strictProjectionFrozenHighChordCoordinate,
      initializationPostFirstKickStrictFrozenHighSampleMap,
      initializationPostFirstKickStrictFrozenHighParameters]
  rw [heq]
  apply isClosed_iInter
  intro k
  apply isClosed_le continuous_const
  apply continuous_finsetSum
  intro i _
  exact (continuous_strictProjectionFrozenHighChordCoordinate target expansion k i).pow 2

/-- The uncountable compactified-chord lower shell is Borel measurable. -/
theorem measurableSet_initializationPostKickStrictProjectionChordLowerEnvironmentShell
    {n r : ℕ} (target : RealTrigPolynomial) (expansion lower : ℝ) :
    MeasurableSet (initializationPostKickStrictProjectionChordLowerEnvironmentShell
      (n := n) (r := r) target expansion lower) :=
  (isClosed_initializationPostKickStrictProjectionChordLowerEnvironmentShell
    target expansion lower).measurableSet

/-- The analytic covariance shell intersected with the projected lower-chord
shell is measurable, so it can be used inside the conditional kernel. -/
theorem measurableSet_initializationPostKickStrictProjectionLocalizedCovarianceEnvironmentShell
    {n r d L N : ℕ} (target : RealTrigPolynomial)
    (B A W H step epsilon expansion lower : ℝ) :
    MeasurableSet
      (initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
        d L N target B A W H step epsilon expansion
        (initializationPostKickStrictProjectionChordLowerEnvironmentShell
          (n := n) (r := r) target expansion lower)) := by
  apply measurableSet_initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
  exact measurableSet_initializationPostKickStrictProjectionChordLowerEnvironmentShell
    target expansion lower

/-- The initialization preimage of the projected localized covariance shell
is measurable under the exposed-pair map. -/
theorem measurableSet_initializationActualStrictEnvironmentHigh_preimage_strictProjectionLocalizedCovarianceEnvironmentShell
    {n r d L N M : ℕ} (target : RealTrigPolynomial)
    (B A W H step epsilon expansion tau lower : ℝ) :
    MeasurableSet
      ((initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau) ⁻¹'
        initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
          d L N target B A W H step epsilon expansion
          (initializationPostKickStrictProjectionChordLowerEnvironmentShell
            (n := n) (r := r) target expansion lower)) := by
  apply MeasurableSet.preimage
  · exact measurableSet_initializationPostKickStrictProjectionLocalizedCovarianceEnvironmentShell
      target B A W H step epsilon expansion lower
  · exact measurable_initializationActualStrictEnvironmentHigh n r M tau

end

end MMNNTrain
