import MMNNTrain.InitializationSourceHilbertBasisMeasurability

/-!
Joint measurability of the actual normalized source Hilbert map in its
non-amplitude environment and Euclidean amplitude input.  The finite
Euclidean basis reduces this to the already measurable source columns.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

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
  exact (((measurable_pi_apply k).comp measurable_snd).smul
    ((measurable_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basisFun k).comp
      measurable_fst))

end

end MMNNTrain
