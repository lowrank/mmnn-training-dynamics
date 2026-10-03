import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeStandardization
import MMNNTrain.Initialization.ProbabilityBounds.InitializationTails

/-!
Coordinatewise Gaussian tails for standardized initialized output amplitudes.

The standardized variables have exact variance `1 / 3`.  This module records
their finite union tail and the deterministic cap on its complement; it makes
no assertion about a covariance net or a lower spectral margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- The event that one standardized output amplitude has magnitude at least
`B`. -/
def initializationStandardizedOutputAmplitudeAbsTailEvent (n r : ℕ) (k : Fin n) (B : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | B ≤ |initializationStandardizedOutputAmplitudeVector n r z k|}

/-- The event that some standardized output amplitude has magnitude at least
`B`. -/
def initializationAllStandardizedOutputAmplitudeAbsTailEvent (n r : ℕ) (B : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ k, initializationStandardizedOutputAmplitudeAbsTailEvent n r k B

/-- Membership in the simultaneous standardized-amplitude tail is exactly an
entrywise threshold exceedance. -/
theorem mem_initializationAllStandardizedOutputAmplitudeAbsTailEvent_iff (n r : ℕ) (B : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B ↔
      ∃ k : Fin n, B ≤ |initializationStandardizedOutputAmplitudeVector n r z k| := by
  simp [initializationAllStandardizedOutputAmplitudeAbsTailEvent,
    initializationStandardizedOutputAmplitudeAbsTailEvent]

/-- One standardized output amplitude is sub-Gaussian with its exact variance
parameter `1 / 3`. -/
theorem initialization_standardizedOutputAmplitude_hasSubgaussianMGF
    (n r : ℕ) (hn : n ≠ 0) (k : Fin n) :
    HasSubgaussianMGF (fun z ↦ initializationStandardizedOutputAmplitudeVector n r z k)
      (1 / 3 : ℝ≥0)
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
  apply (HasSubgaussianMGF.id_map_iff
    (initialization_standardizedOutputAmplitude_hasLaw n r hn k).aemeasurable).mp
  rw [(initialization_standardizedOutputAmplitude_hasLaw n r hn k).map_eq]
  exact hasSubgaussianMGF_id_centeredGaussian (1 / 3 : ℝ≥0)

/-- The one-sided standardized output-amplitude Gaussian tail. -/
theorem initialization_standardizedOutputAmplitude_measure_ge_le
    (n r : ℕ) (hn : n ≠ 0) (k : Fin n) {B : ℝ} (hB : 0 ≤ B) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | B ≤ initializationStandardizedOutputAmplitudeVector n r z k} ≤
      Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
  exact (initialization_standardizedOutputAmplitude_hasSubgaussianMGF n r hn k).measure_ge_le hB

/-- The two-sided standardized output-amplitude Gaussian tail. -/
theorem initialization_standardizedOutputAmplitude_absTail_measure_le
    (n r : ℕ) (hn : n ≠ 0) (k : Fin n) {B : ℝ} (hB : 0 ≤ B) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationStandardizedOutputAmplitudeAbsTailEvent n r k B) ≤
      2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
  have hpos :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | B ≤ initializationStandardizedOutputAmplitudeVector n r z k} ≤
        Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) :=
    initialization_standardizedOutputAmplitude_measure_ge_le n r hn k hB
  have hneg :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | B ≤ -initializationStandardizedOutputAmplitudeVector n r z k} ≤
        Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
    convert
      (initialization_standardizedOutputAmplitude_hasSubgaussianMGF n r hn k).neg.measure_ge_le hB
      using 1 <;> norm_num
  rw [show initializationStandardizedOutputAmplitudeAbsTailEvent n r k B =
      {z | B ≤ initializationStandardizedOutputAmplitudeVector n r z k} ∪
        {z | B ≤ -initializationStandardizedOutputAmplitudeVector n r z k} by
        ext z
        simp only [initializationStandardizedOutputAmplitudeAbsTailEvent, Set.mem_ofPred_eq,
          Set.mem_union]
        exact le_abs]
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        ({z | B ≤ initializationStandardizedOutputAmplitudeVector n r z k} ∪
          {z | B ≤ -initializationStandardizedOutputAmplitudeVector n r z k}) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | B ≤ initializationStandardizedOutputAmplitudeVector n r z k} +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | B ≤ -initializationStandardizedOutputAmplitudeVector n r z k} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) + Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
      gcongr
    _ = 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by ring

/-- A finite union tail for all standardized initialized output amplitudes. -/
theorem initialization_allStandardizedOutputAmplitude_absTail_measure_le
    (n r : ℕ) (hn : n ≠ 0) {B : ℝ} (hB : 0 ≤ B) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) ≤
      ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) =
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (⋃ k, initializationStandardizedOutputAmplitudeAbsTailEvent n r k B) := rfl
    _ ≤ ∑ k, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationStandardizedOutputAmplitudeAbsTailEvent n r k B) :=
      measureReal_iUnion_fintype_le
        (fun k : Fin n ↦ initializationStandardizedOutputAmplitudeAbsTailEvent n r k B)
    _ ≤ ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
      apply Finset.sum_le_sum
      intro k _
      exact initialization_standardizedOutputAmplitude_absTail_measure_le n r hn k hB

/-- Outside the simultaneous standardized-amplitude tail, every coordinate
is bounded by the threshold. -/
theorem abs_standardizedOutputAmplitude_le_of_not_mem_allTail
    (n r : ℕ) (z : InitializationCoordinate n r → ℝ) {B : ℝ}
    (hz : z ∉ initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) :
    ∀ k, |initializationStandardizedOutputAmplitudeVector n r z k| ≤ B := by
  intro k
  apply le_of_lt
  apply lt_of_not_ge
  intro hk
  apply hz
  exact mem_initializationAllStandardizedOutputAmplitudeAbsTailEvent_iff n r B z |>.2 ⟨k, hk⟩

end

end MMNNTrain
