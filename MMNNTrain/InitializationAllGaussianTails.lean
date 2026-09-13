import MMNNTrain.InitializationAllOuterWeightTails
import MMNNTrain.InitializationAllOutputAmplitudeTails

/-!
The basic finite initialization tail event for the two Gaussian blocks used
in the network: trainable output amplitudes and fixed outer weights.  No
claim about adaptive training events is made here.
-/

namespace MMNNTrain

open MeasureTheory
open ProbabilityTheory

noncomputable section

/-- The event that either the output-amplitude block or the outer-weight
matrix has an absolute-tail exceedance at its own threshold. -/
def allGaussianAbsTailEvent (n r : ℕ) (εAmplitude εOuterWeight : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  allOutputAmplitudeAbsTailEvent n r εAmplitude ∪
    outerWeightMatrixAbsTailEvent n r εOuterWeight

/-- Membership in the two-block Gaussian event is precisely one of the two
corresponding coordinatewise exceedances. -/
theorem mem_allGaussianAbsTailEvent_iff (n r : ℕ) (εAmplitude εOuterWeight : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ allGaussianAbsTailEvent n r εAmplitude εOuterWeight ↔
      (∃ k : Fin n, εAmplitude ≤ |z (.outputAmplitude k)|) ∨
      (∃ k : Fin n, ∃ i : Fin r, εOuterWeight ≤ |z (.outerWeight k i)|) := by
  simp only [allGaussianAbsTailEvent, Set.mem_union,
    mem_allOutputAmplitudeAbsTailEvent_iff,
    mem_outerWeightMatrixAbsTailEvent_iff]

/-- The finite union bound for the two initialized Gaussian parameter blocks. -/
theorem initialization_allGaussian_absTail_measure_le
    (n r : ℕ) {εAmplitude εOuterWeight : ℝ}
    (hAmplitude : 0 ≤ εAmplitude) (hOuterWeight : 0 ≤ εOuterWeight) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allGaussianAbsTailEvent n r εAmplitude εOuterWeight) ≤
      (∑ _k : Fin n,
        2 * Real.exp (-εAmplitude ^ 2 / (2 * (trainableVariance n : ℝ)))) +
      (∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-εOuterWeight ^ 2 / (2 * (outerWeightVariance r : ℝ)))) := by
  rw [allGaussianAbsTailEvent]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (allOutputAmplitudeAbsTailEvent n r εAmplitude ∪
          outerWeightMatrixAbsTailEvent n r εOuterWeight) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (allOutputAmplitudeAbsTailEvent n r εAmplitude) +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (outerWeightMatrixAbsTailEvent n r εOuterWeight) :=
      measureReal_union_le _ _
    _ ≤ (∑ _k : Fin n,
        2 * Real.exp (-εAmplitude ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        (∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-εOuterWeight ^ 2 / (2 * (outerWeightVariance r : ℝ)))) := by
      gcongr
      · exact initialization_allOutputAmplitude_absTail_measure_le n r hAmplitude
      · exact initialization_outerWeight_matrix_absTail_measure_le n r hOuterWeight

end

end MMNNTrain
