import MMNNTrain.Initialization.EntryEvent.InitializationBasicEntryEvent
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAllUniformSupport

/-!
The basic Gaussian entry event intersected with the probability-one compact
support event for the uniformly initialized fixed block.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The basic entry event together with compact support of every uniformly
initialized fixed coordinate. -/
def basicEntryUniformSupportEvent (n r : ℕ) (B A W : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  basicEntryEvent n r B A W ∩ allUniformFixedBlockEvent n r

/-- A sample in the packaged event has decoded fixed parameters in the
compact uniform support set. -/
theorem basicEntryUniformSupportEvent_decoded_fixed_mem_compactUniformFixedBlock
    {n r : ℕ} (B A W : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ basicEntryUniformSupportEvent n r B A W) :
    (decodeInitialization z).1 ∈ compactUniformFixedBlock n r := by
  apply decodeInitialization_fixed_mem_compactUniformFixedBlock_of_mem_allUniformFixedBlockEvent
  exact (show z ∈ basicEntryEvent n r B A W ∩ allUniformFixedBlockEvent n r from hz).2

/-- The packaged event retains the basic entry population-loss bound for the
fully decoded initialization. -/
theorem basicEntryUniformSupportEvent_decoded_populationLoss_le
    {n r : ℕ} (target : RealTrigPolynomial) (B A W : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ basicEntryUniformSupportEvent n r B A W) :
    populationLoss (decodeInitialization z).1 (decodeInitialization z).2 target.eval ≤
      (1 / 2 : ℝ) * (B + (n : ℝ) * A + target.coefficientSum) ^ 2 := by
  apply basicEntryEvent_populationLoss_le (decodeInitialization z).1 target B A W hB hA z
  exact (show z ∈ basicEntryEvent n r B A W ∩ allUniformFixedBlockEvent n r from hz).1

/-- The packaged event retains the deterministic tangent-kernel diagonal
entry envelope. -/
theorem basicEntryUniformSupportEvent_tangentKernel_diagonal_le
    {n r : ℕ} (B A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ basicEntryUniformSupportEvent n r B A W) (x : ℝ) :
    tangentKernel (decodeInitialization z).1 (decodeInitialization z).2 x x ≤
      1 + (n : ℝ) + ((n : ℝ) + 1) * (r : ℝ) * ((n : ℝ) * A * W) ^ 2 := by
  apply basicEntryEvent_tangentKernel_diagonal_le B A W hA hW z
  exact (show z ∈ basicEntryEvent n r B A W ∩ allUniformFixedBlockEvent n r from hz).1

/-- Intersecting with the compact fixed-block support changes the basic entry
event only on a null set. -/
theorem ae_eq_basicEntryUniformSupportEvent_basicEntryEvent (n r : ℕ) (B A W : ℝ) :
    basicEntryUniformSupportEvent n r B A W =ᵐ[
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))]
      basicEntryEvent n r B A W := by
  filter_upwards [ae_mem_allUniformFixedBlockEvent n r] with z hz
  apply propext
  change (z ∈ basicEntryEvent n r B A W ∧ z ∈ allUniformFixedBlockEvent n r) ↔
    z ∈ basicEntryEvent n r B A W
  exact ⟨And.left, fun hentry => ⟨hentry, hz⟩⟩

/-- The packaged event has exactly the same real probability as the original
basic entry event. -/
theorem initialization_basicEntryUniformSupport_measure_eq_basicEntryEvent
    (n r : ℕ) (B A W : ℝ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (basicEntryUniformSupportEvent n r B A W) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (basicEntryEvent n r B A W) :=
  measureReal_congr (ae_eq_basicEntryUniformSupportEvent_basicEntryEvent n r B A W)

end

end MMNNTrain
