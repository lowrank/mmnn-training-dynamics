import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceDirectTaylorBridge

/-!
Direct-Taylor source columns depend only on the fixed block and the hidden
bias/weight blocks.  This exact invariance removes initialized output
amplitudes from the column remainder before any full-entry or rate argument.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A direct-Taylor remainder column is unchanged when the fixed block and
all hidden biases and hidden weights agree. -/
theorem initialAmplitudeDirectTaylorRemainderFunction_eq_of_fixed_hidden_eq
    {n r : ℕ} (fixed fixed' : FixedParameters n r)
    (trainable trainable' : TrainableParameters n r)
    (hfixed : fixed = fixed')
    (hhiddenBias : ∀ i, trainable.hiddenBias i = trainable'.hiddenBias i)
    (hhiddenWeight : ∀ i j, trainable.hiddenWeight i j = trainable'.hiddenWeight i j)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) :
    initialAmplitudeDirectTaylorRemainderFunction fixed trainable q k M =
      initialAmplitudeDirectTaylorRemainderFunction fixed' trainable' q k M := by
  subst fixed'
  have hhiddenCoordinate (i : Fin r) :
      hiddenCoordinate fixed trainable i = hiddenCoordinate fixed trainable' i := by
    funext x
    unfold hiddenCoordinate
    rw [hhiddenBias i]
    apply congrArg (fun y => trainable'.hiddenBias i + y)
    apply Finset.sum_congr rfl
    intro j _
    rw [hhiddenWeight i j]
  have houterPhase (l : Fin n) :
      outerPhase fixed trainable l = outerPhase fixed trainable' l := by
    funext x
    unfold outerPhase hiddenCurve
    apply congrArg (fun y => fixed.outerBias l + y)
    apply Finset.sum_congr rfl
    intro i _
    rw [hhiddenCoordinate i]
  have houterFeature (l : Fin n) :
      outerFeature fixed trainable l = outerFeature fixed trainable' l := by
    funext x
    unfold outerFeature
    rw [houterPhase l]
  have houterWeightCosineFeature (l : Fin n) (i : Fin r) :
      outerWeightCosineFeature fixed trainable l i =
        outerWeightCosineFeature fixed trainable' l i := by
    funext x
    unfold outerWeightCosineFeature
    rw [houterPhase l]
  cases q with
  | none =>
      change outerFeature fixed trainable k -
          sourcePolynomialTest (sourceTaylorPolynomial (outerFeature fixed trainable k) M) =
        outerFeature fixed trainable' k -
          sourcePolynomialTest (sourceTaylorPolynomial (outerFeature fixed trainable' k) M)
      rw [houterFeature k]
  | some i =>
      change outerWeightCosineFeature fixed trainable k i -
          sourcePolynomialTest
            (sourceTaylorPolynomial (outerWeightCosineFeature fixed trainable k i) M) =
        outerWeightCosineFeature fixed trainable' k i -
          sourcePolynomialTest
            (sourceTaylorPolynomial (outerWeightCosineFeature fixed trainable' k i) M)
      rw [houterWeightCosineFeature k i]

/-- The direct-Taylor remainder of a raw initialization sample agrees with
that of the canonical lift of its non-amplitude environment. -/
theorem initialAmplitudeDirectTaylorRemainderFunction_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) :
    initialAmplitudeDirectTaylorRemainderFunction
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r z))).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r z))).2 q k M =
      initialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization z).1 (decodeInitialization z).2 q k M := by
  apply initialAmplitudeDirectTaylorRemainderFunction_eq_of_fixed_hidden_eq
  · exact decodeInitialization_fixed_eq_nonAmplitudeEnvironmentLift
      (nonAmplitudeEnvironmentTuple n r z) z rfl
  · exact (decodeInitialization_nonAmplitudeTrainable_eq_nonAmplitudeEnvironmentLift
      (nonAmplitudeEnvironmentTuple n r z) z rfl).2.1
  · exact (decodeInitialization_nonAmplitudeTrainable_eq_nonAmplitudeEnvironmentLift
      (nonAmplitudeEnvironmentTuple n r z) z rfl).2.2

/-- The standardized smooth-core `H^10` direct-Taylor remainder jet is also
unchanged by passing to the canonical non-amplitude environment lift. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderH10Jet_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (q : Option (Fin r)) (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    sourceInitialAmplitudeDirectTaylorRemainderH10Jet
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r z))).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r z))).2 q k M hM =
      sourceInitialAmplitudeDirectTaylorRemainderH10Jet
        (decodeInitialization z).1 (decodeInitialization z).2 q k M hM := by
  have hrem := initialAmplitudeDirectTaylorRemainderFunction_eq_nonAmplitudeEnvironmentLift
    z q k M
  have hsource : sourceInitialAmplitudeDirectTaylorRemainderFunction
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r z))).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r z))).2 q k M =
      sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization z).1 (decodeInitialization z).2 q k M := by
    funext x
    unfold sourceInitialAmplitudeDirectTaylorRemainderFunction
    rw [hrem]
  change normalizedIntervalH10JetOfContDiff
      (sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 q k M)
      (sourceInitialAmplitudeDirectTaylorRemainderContDiff
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 q k M hM) =
    normalizedIntervalH10JetOfContDiff
      (sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization z).1 (decodeInitialization z).2 q k M)
      (sourceInitialAmplitudeDirectTaylorRemainderContDiff
        (decodeInitialization z).1 (decodeInitialization z).2 q k M hM)
  have hderiv (m : Fin 11) :
      iteratedDeriv m.1
        (sourceInitialAmplitudeDirectTaylorRemainderFunction
          (decodeInitialization (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r z))).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r z))).2 q k M) =
      iteratedDeriv m.1
        (sourceInitialAmplitudeDirectTaylorRemainderFunction
          (decodeInitialization z).1 (decodeInitialization z).2 q k M) :=
    congrArg (iteratedDeriv m.1) hsource
  apply PiLp.ext
  intro m
  change normalizedIntervalIteratedDerivL2
      (sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 q k M)
      (sourceInitialAmplitudeDirectTaylorRemainderContDiff
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 q k M hM) m =
    normalizedIntervalIteratedDerivL2
      (sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization z).1 (decodeInitialization z).2 q k M)
      (sourceInitialAmplitudeDirectTaylorRemainderContDiff
        (decodeInitialization z).1 (decodeInitialization z).2 q k M hM) m
  apply Lp.ext
  unfold normalizedIntervalIteratedDerivL2
  filter_upwards [
    (normalizedInterval_iteratedDeriv_memLpTwo
      (sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 q k M)
      (sourceInitialAmplitudeDirectTaylorRemainderContDiff
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 q k M hM) m).coeFn_toLp,
    (normalizedInterval_iteratedDeriv_memLpTwo
      (sourceInitialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization z).1 (decodeInitialization z).2 q k M)
      (sourceInitialAmplitudeDirectTaylorRemainderContDiff
        (decodeInitialization z).1 (decodeInitialization z).2 q k M hM) m).coeFn_toLp]
    with x hlift hz
  rw [hlift, hz]
  exact congrFun (hderiv m) x

/-- The complete finite source-column `H^10` Hilbert--Schmidt norm is
unchanged by replacing a raw sample with its canonical non-amplitude lift. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_eq_nonAmplitudeEnvironmentLift
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (M : ℕ) (hM : 10 ≤ M) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r z))).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r z))).2 M hM =
      sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
        (decodeInitialization z).1 (decodeInitialization z).2 M hM := by
  unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
  congr 1
  apply Finset.sum_congr rfl
  intro qk _
  rw [sourceInitialAmplitudeDirectTaylorRemainderH10Jet_eq_nonAmplitudeEnvironmentLift
    z qk.1 qk.2 M hM]

end

end MMNNTrain
