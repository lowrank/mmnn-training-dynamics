import MMNNTrain.FiniteRankFiveSingularValueCompactness
import MMNNTrain.InitializationTrigonometricFiveGramRank

/-!
Compact uniformization of the trigonometric five-test singular margin.

The determinant threshold supplies pointwise fifth-singular positivity. On a
compact environment set, any supplied continuity of that scalar upgrades it
to one uniform positive margin. The continuity and probability estimates are
left as explicit analytic inputs.
-/

namespace MMNNTrain

open Set

noncomputable section

namespace RealTrigPolynomial

/-- A positive row-Gram determinant threshold on a nonempty compact set,
together with continuity of the fifth singular value, supplies one uniform
positive trigonometric margin on that set. -/
theorem exists_pos_uniform_trigonometricFive_fifth_singularValue_lower_bound_of_isCompact
    {n r : ℕ} (K : Set (NonAmplitudeEnvironment n r))
    (hK : IsCompact K) (hKne : K.Nonempty) (δ : ℝ) (hδ : 0 < δ)
    (hdet : ∀ e ∈ K, δ ≤ (sourceTrigonometricFiveOutputAnalysisRowGram e).det)
    (hcontinuous : ContinuousOn (fun e ↦ LinearMap.singularValues
      (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e) 4) K) :
    ∃ σ > 0, ∀ e ∈ K, σ ≤ LinearMap.singularValues
      (scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap e) 4 := by
  apply exists_pos_uniform_fifth_singularValue_lower_bound_of_isCompact K hK hKne
    scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap hcontinuous
  intro e he
  apply
    scaledSourceTrigonometricFiveOutputAnalysisEuclideanLinearMap_singularValue_four_pos_of_rowGram_det_pos
      e
  exact lt_of_lt_of_le hδ (hdet e he)

end RealTrigPolynomial

end

end MMNNTrain
