import MMNNTrain.Initialization.SourceOutput.InitializationSourceHilbertBasisMeasurability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
Joint measurability of the actual normalized source Hilbert map in its
non-amplitude environment and Euclidean amplitude input.  The finite
Euclidean basis reduces this to the already measurable source columns.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

private instance : SecondCountableTopology (Lp ℝ 2 normalizedIntervalMeasure) := by
  infer_instance

private instance {r : ℕ} : SecondCountableTopology (InitialAmplitudeL2HilbertField r) := by
  infer_instance

/-- The actual normalized source Hilbert map is jointly measurable in the
non-amplitude environment and its Euclidean amplitude input. -/
theorem measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
    {n r : ℕ} :
    Measurable (fun eu : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap eu.1 eu.2) := by
  rw [show (fun eu : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap eu.1 eu.2) =
      fun eu ↦ ∑ k : Fin n, eu.2 k •
        sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap eu.1
          (EuclideanSpace.basisFun (Fin n) ℝ k) by
        funext eu
        nth_rw 1 [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr eu.2]
        simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr]]
  apply Finset.measurable_sum
  intro k hk
  exact (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp measurable_snd).smul
    ((measurable_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basisFun k).comp
      measurable_fst))

end

end MMNNTrain
