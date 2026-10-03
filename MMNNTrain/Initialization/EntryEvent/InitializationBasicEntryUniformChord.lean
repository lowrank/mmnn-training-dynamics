import MMNNTrain.Initialization.EntryEvent.InitializationBasicEntryUniformSupport
import MMNNTrain.Dynamics.StoppedPath.InitializedNetworkChord
import MMNNTrain.Dynamics.StoppedPath.InitializedResidualChord

/-!
Deterministic network and residual chord estimates on the basic initialization
entry event augmented with uniform fixed-block support.
-/

namespace MMNNTrain

noncomputable section

/-- The uniform fixed-block part of the packaged entry event supplies the
simultaneous unit inner-frequency support needed by the chord estimates. -/
theorem basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent
    {n r : ℕ} (B A W : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ basicEntryUniformSupportEvent n r B A W) :
    z ∈ allInnerFrequencyUnitEvent n r := by
  change (∀ j : Fin n, |z (.innerFrequency j)| ≤ 1)
  have huniform : z ∈ allUniformFixedBlockEvent n r := by
    exact (show z ∈ basicEntryEvent n r B A W ∩ allUniformFixedBlockEvent n r from hz).2
  change (∀ j : Fin n, z (.innerFrequency j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin n, z (.innerPhase j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ k : Fin n, z (.outerBias k) ∈ Set.Icc (-Real.pi) Real.pi) at huniform
  intro j
  exact abs_le.2 (huniform.1 j)

/-- On the packaged basic entry event, the decoded initialized network obeys
the exact deterministic source-chord estimate. -/
theorem basicEntryUniformSupportEvent_abs_decodedInitialization_network_sub_le
    {n r : ℕ} (B A W : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ basicEntryUniformSupportEvent n r B A W) (x y : ℝ) :
    |network (decodeInitialization z).1 (decodeInitialization z).2 x -
        network (decodeInitialization z).1 (decodeInitialization z).2 y| ≤
      |x - y| * ∑ k, |(decodeInitialization z).2.outputAmplitude k| *
        (∑ i, |(decodeInitialization z).1.outerWeight k i| *
          ∑ j, |(decodeInitialization z).2.hiddenWeight i j|) := by
  exact abs_decodedInitialization_network_sub_le_weighted_outer_hidden_sum_of_mem
    z (basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z hz) x y

/-- On the same packaged event, the decoded residual against any fixed
trigonometric target obeys its exact deterministic source-chord estimate. -/
theorem basicEntryUniformSupportEvent_abs_decodedInitialization_residual_sub_le
    {n r : ℕ} (B A W : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ basicEntryUniformSupportEvent n r B A W)
    (target : RealTrigPolynomial) (x y : ℝ) :
    |residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval x -
        residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y| ≤
      (networkLipschitzEnvelope (decodeInitialization z).1 (decodeInitialization z).2 +
        target.lipschitzEnvelope) * |x - y| := by
  exact abs_decodedInitialization_residual_sub_le_network_add_target_lipschitzEnvelope_of_mem
    z (basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z hz) target x y

end

end MMNNTrain
