import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedFrozenAtlasSharedEnergyNet

/-!
# Pathwise chart caps for the compactified frozen-score atlas

The shared energy event already contains full-entry coordinate caps and the
unmultiplied conditional residual cap. This file identifies those conditional
coordinates with the raw frozen-score coordinates.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The physical amplitude reconstructed from a raw sample's standardized
coordinate is exactly its original physical amplitude. -/
theorem initializationOutputAmplitudeVector_eq_physical_standardized_forFrozenAtlas
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    initializationOutputAmplitudeVector n r z = physicalInitialAmplitudeOfEuclidean
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
  have hpos : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  rw [initializationStandardizedOutputAmplitudeEuclideanVector_eq_sqrt_smul]
  change initializationOutputAmplitudeVector n r z =
    (Real.sqrt (n : ℝ))⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm
        (Real.sqrt (n : ℝ) • initializationOutputAmplitudeVector n r z))
  rw [(EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply, smul_smul,
    inv_mul_cancel₀ hsqrt, one_smul]

/-- The conditional unmultiplied residual at the standardized raw amplitude
is definitionally the raw frozen-score residual after reconstruction. -/
theorem frozenHiddenTaylorConditionalResidualSectionL2_raw_eq
    {n r M : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) :
    frozenHiddenTaylorConditionalResidualSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
        target.eval (fun _ ↦ 1) target.continuous_eval continuous_const =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
        (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
        target.eval (fun _ ↦ 1) target.continuous_eval continuous_const := by
  unfold frozenHiddenTaylorConditionalResidualSectionL2
  rw [← initializationOutputAmplitudeVector_eq_physical_standardized_forFrozenAtlas hn z]
  rw [nonAmplitudeEnvironmentAmplitudeLift_reconstruct]

/-- On the shared-energy event, the frequency, amplitude, and outer-row
parts of the chart modulus follow from full entry; the residual part is the
same unmultiplied norm already present in the event. -/
theorem initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L : ℝ}
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L) :
    (∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
          (outerWeightMatrixEnvironmentTuple n r z))).innerFrequency j| ≤ 1) ∧
    (∀ k : Fin n,
      |outerWeightMatrixEnvironmentOutputAmplitude n r
        (outerWeightMatrixEnvironmentTuple n r z) k| ≤ A) ∧
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
      (outerWeightMatrixEnvironmentTuple n r z) (initializationOuterWeightMatrix n r z)
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ residualCap ∧
    (∀ j : Fin r,
      (∑ k, |∑ i, (Pi.single j (1 : ℝ) : Fin r → ℝ) i *
        initializationOuterWeightMatrix n r z k i|) ≤ (n : ℝ) * W) := by
  have hentry : z ∈ fullEntryEvent n r B A W H := hz.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    change |z (.innerFrequency j)| ≤ 1
    exact (mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z).mp hz.2.1 j
  · intro k
    change |z (.outputAmplitude k)| ≤ A
    simpa only [decodeInitialization_outputAmplitude] using
      (fullEntryEvent_decoded_outputBlock_bounds B A W H z hentry).2 k
  · rw [← frozenHiddenTaylorConditionalResidualSectionL2_raw_eq hn z target]
    exact hz.2.2.2.1
  · intro j
    classical
    calc
      (∑ k, |∑ i, (Pi.single j (1 : ℝ) : Fin r → ℝ) i *
          initializationOuterWeightMatrix n r z k i|) =
          ∑ k, |(decodeInitialization z).1.outerWeight k j| := by
            congr 1
            funext k
            simp [initializationOuterWeightMatrix, Pi.single_apply,
              decodeInitialization_outerWeight]
      _ ≤ ∑ _k : Fin n, W := by
        apply Finset.sum_le_sum
        intro k _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hentry k j
      _ = (n : ℝ) * W := by simp

#print axioms frozenHiddenTaylorConditionalResidualSectionL2_raw_eq
#print axioms initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps

/-- The shared-energy event now supplies both the node-wise atlas bands and
all chart-Lipschitz caps, with an explicit `n * W * A * residualCap` modulus. -/
theorem measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_shared_caps
    {n r M : ℕ} (hn : 0 < n) (target : RealTrigPolynomial)
    (hrank : 2 * (M + 3) < r)
    {energyFloor amplitudeCap residualCap B A W H L sigma : ℝ}
    (henergyFloor : 0 ≤ energyFloor) (hamplitudeCap : 0 ≤ amplitudeCap)
    (hresidualCap : 0 ≤ residualCap) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) *
      (amplitudeCap ^ 2 * residualCap ^ 2))
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * residualCap ^ 2)) ^ 4)
    (hsigma : 0 < sigma)
    {N : ℕ} (hN : 0 < N) {radius : ℝ} (hradius : 0 ≤ radius)
    (hmesh : (((n : ℝ) * W) * (A * residualCap)) * (4 / (N : ℝ)) ≤ radius / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        ‖initializationCompactifiedFrozenFullScore n r M target.eval p z‖ ≤ radius} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationCompactifiedActualScoreSharedEnergyBandEvent
          n r M target energyFloor amplitudeCap residualCap B A W H L)ᶜ +
        ((N + 1) ^ 2 : ℝ≥0∞) *
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * (3 * radius / 2)))) ^ 5 := by
  apply measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_shared_energy_event
    hn target hrank henergyFloor hamplitudeCap hT hsigmaSq hsigma
    hA hresidualCap (by positivity : 0 ≤ (n : ℝ) * W)
  · intro z hz
    exact initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
      (Nat.ne_of_gt hn) target z hz
  · exact hN
  · exact hradius
  · exact hmesh

#print axioms measure_compactifiedFrozenFullScore_uniformSmallBall_le_of_shared_caps

end

end MMNNTrain
