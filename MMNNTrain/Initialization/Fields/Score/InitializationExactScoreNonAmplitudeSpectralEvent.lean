import MMNNTrain.Initialization.Fields.Score.InitializationExactScoreSignedSpectralPair
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeLiftMeasurable
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeFrequencySupport

/-!
# The exact-score spectral event lives on the non-amplitude environment

The direction-uniform projected-row bad event is an open union, even though
its witness ranges over an uncountable sphere. It is invariant under replacing
the output-amplitude coordinates by zero, so its complement can be used as a
measurable conditioning event.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Projected outer-row energy is continuous in the raw initialization sample. -/
theorem continuous_initializationOuterWeightProjectedEnergy
    (n r : ℕ) (w : Fin r → ℝ) :
    Continuous (initializationOuterWeightProjectedEnergy n r w) := by
  unfold initializationOuterWeightProjectedEnergy
  apply continuous_finsetSum
  intro l _
  apply Continuous.pow
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (continuous_apply (.outerWeight l i : InitializationCoordinate n r))

/-- The simultaneous projected-row bad event is measurable despite its
uncountable direction quantifier: it is a union of open strict-energy events. -/
theorem measurableSet_initializationOuterWeightUniformProjectedEnergySharpBadEvent
    (n r : ℕ) (rowThreshold netThreshold : ℝ) :
    MeasurableSet (initializationOuterWeightUniformProjectedEnergySharpBadEvent
      n r rowThreshold netThreshold) := by
  have hopen : IsOpen (initializationOuterWeightUniformProjectedEnergySharpBadEvent
      n r rowThreshold netThreshold) := by
    rw [show initializationOuterWeightUniformProjectedEnergySharpBadEvent
        n r rowThreshold netThreshold =
        ⋃ w : {w : Fin r → ℝ // ∑ i, w i ^ 2 = 1},
          {z | 2 * netThreshold +
            2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * rowThreshold) <
              initializationOuterWeightProjectedEnergy n r w.1 z} by
      ext z
      simp only [initializationOuterWeightUniformProjectedEnergySharpBadEvent,
        Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨w, hw, hlarge⟩
        exact ⟨⟨w, hw⟩, hlarge⟩
      · rintro ⟨w, hlarge⟩
        exact ⟨w.1, w.2, hlarge⟩]
    exact isOpen_iUnion fun w ↦
      isOpen_lt continuous_const
        (continuous_initializationOuterWeightProjectedEnergy n r w.1)
  exact hopen.measurableSet

/-- Pull the simultaneous projected-row event back to the exposed
non-amplitude environment using its canonical zero-amplitude representative. -/
def nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
    (n r : ℕ) (rowThreshold netThreshold : ℝ) :
    Set (NonAmplitudeEnvironment n r) :=
  nonAmplitudeEnvironmentLift n r ⁻¹'
    initializationOuterWeightUniformProjectedEnergySharpBadEvent
      n r rowThreshold netThreshold

theorem measurableSet_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
    (n r : ℕ) (rowThreshold netThreshold : ℝ) :
    MeasurableSet (nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
      n r rowThreshold netThreshold) :=
  (measurableSet_initializationOuterWeightUniformProjectedEnergySharpBadEvent
    n r rowThreshold netThreshold).preimage
      (measurable_nonAmplitudeEnvironmentLift n r)

/-- Output amplitudes have no effect on the projected-row energy. -/
theorem initializationOuterWeightProjectedEnergy_nonAmplitudeLift_eq
    {n r : ℕ} (w : Fin r → ℝ) (z : InitializationCoordinate n r → ℝ) :
    initializationOuterWeightProjectedEnergy n r w
        (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)) =
      initializationOuterWeightProjectedEnergy n r w z := by
  have hagree := nonAmplitudeEnvironmentLift_agreesOnNonAmplitudeCoordinates
    (nonAmplitudeEnvironmentTuple n r z) z rfl
  unfold initializationOuterWeightProjectedEnergy
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hagree (.outerWeight l i) (by intro k; simp)]

/-- The raw bad event is exactly the pullback of the measurable environment event. -/
theorem mem_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent_iff
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (rowThreshold netThreshold : ℝ) :
    nonAmplitudeEnvironmentTuple n r z ∈
        nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
          n r rowThreshold netThreshold ↔
      z ∈ initializationOuterWeightUniformProjectedEnergySharpBadEvent
        n r rowThreshold netThreshold := by
  simp only [nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent,
    initializationOuterWeightUniformProjectedEnergySharpBadEvent,
    Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, hlarge⟩
    exact ⟨w, hw, by simpa only [initializationOuterWeightProjectedEnergy_nonAmplitudeLift_eq]
      using hlarge⟩
  · rintro ⟨w, hw, hlarge⟩
    exact ⟨w, hw, by simpa only [initializationOuterWeightProjectedEnergy_nonAmplitudeLift_eq]
      using hlarge⟩

/-- The environment bad event has exactly the previously established raw
probability charge. No amplitude-dependent event is introduced. -/
theorem measure_map_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent_eq
    (n r : ℕ) (rowThreshold netThreshold : ℝ) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
        (nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
          n r rowThreshold netThreshold) =
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationOuterWeightUniformProjectedEnergySharpBadEvent
          n r rowThreshold netThreshold) := by
  have htuple : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  rw [Measure.map_apply htuple
    (measurableSet_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
      n r rowThreshold netThreshold)]
  congr 1
  ext z
  exact mem_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent_iff
    z rowThreshold netThreshold

/-- The scheduled simultaneous outer-row failure budget transfers unchanged
to the exposed non-amplitude environment. -/
theorem nonAmplitudeOuterWeightUniformProjectedEnergySharp_badEvent_measureReal_le_scheduled
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (hδle : δ ≤ 4 * (n : ℝ) * (r : ℝ)) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
        (nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent n r
          (initializationAllOuterWeightRowEnergyThreshold n r δ)
          (initializationOuterWeightProjectedEnergyNetThreshold n r (δ / 2))) ≤ δ := by
  rw [Measure.real, measure_map_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent_eq]
  exact initializationOuterWeightUniformProjectedEnergySharp_badEvent_measureReal_le_scheduled
    n r hn hr hδ hδle

/-- On the measurable good environment, the exact-score quadratic part has
one uniform signed spectral budget in every unit normal direction and at every
compactified chord endpoint. This is the fixed-fiber input for the Chernoff
small-ball theorem. -/
theorem exactScoreFiveProjection_bothMass_of_nonAmplitudeGoodEnvironment
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r)
    (hfrequency : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {rowThreshold netThreshold : ℝ}
    (hrow : e ∉ nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
      n r rowThreshold netThreshold)
    (w : Fin 5 → Fin r → ℝ) (hw : ∀ j, ∑ i, w j i ^ 2 = 1)
    (x y : ℝ) :
    let fixed := (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
    let v := innerKernelCompactifiedChord fixed x y
    let S := (n : ℝ)⁻¹ *
      (2 * netThreshold + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * rowThreshold))
    (∀ j, ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
      (exactScoreProjectedHermitianMatrix e v (w j))
      (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)) k ^ 2 ≤ S) ∧
    (∀ j, ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
      (-exactScoreProjectedHermitianMatrix e v (w j))
      (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)).neg k ^ 2 ≤ S) := by
  let z := nonAmplitudeEnvironmentLift n r e
  have hfreqRaw : z ∈ allInnerFrequencyUnitEvent n r := hfrequency
  have hfreq : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 :=
    decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
      z hfreqRaw
  have hrowRaw : z ∉ initializationOuterWeightUniformProjectedEnergySharpBadEvent
      n r rowThreshold netThreshold := hrow
  have hspectral :=
    exactScoreFiveProjection_bothMass_of_frequency_and_uniformProjectedEnergy
      hn z (decodeInitialization z).1 hfreq hrowRaw w hw x y
  simpa only [z, nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift] using hspectral

#print axioms measurableSet_initializationOuterWeightUniformProjectedEnergySharpBadEvent
#print axioms measurableSet_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent
#print axioms mem_nonAmplitudeOuterWeightUniformProjectedEnergySharpBadEvent_iff
#print axioms nonAmplitudeOuterWeightUniformProjectedEnergySharp_badEvent_measureReal_le_scheduled
#print axioms exactScoreFiveProjection_bothMass_of_nonAmplitudeGoodEnvironment

end

end MMNNTrain
