import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenReferenceCosineAnalysisContraction
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualCompactifiedChordLipschitz

/-!
# The manuscript's finite reference-cosine-weighted chord field

This finite Euclidean field has norm equal to the reference-covariance
seminorm of the moving residual. Its chart Lipschitz constant is controlled
by the same unmultiplied residual norm event as the manuscript argument.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- The fixed-environment reference-cosine analysis of the moving residual
at a compactified chord endpoint. -/
noncomputable def frozenReferenceCosineCompactifiedField
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (target : RealTrigPolynomial) (xi : InitialAmplitudeEuclideanSpace n)
    (k : CompactifiedChordEndpoint) : EuclideanSpace ℝ (Fin n) :=
  frozenHiddenTaylorConditionalReferenceCosineAnalysis n r M e
    (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
      (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
      target.continuous_eval
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e))

/-- The weighted field's squared norm is exactly three times its frozen
reference-cosine covariance energy. -/
theorem norm_sq_frozenReferenceCosineCompactifiedField
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target : RealTrigPolynomial) (xi : InitialAmplitudeEuclideanSpace n)
    (k : CompactifiedChordEndpoint) :
    ‖frozenReferenceCosineCompactifiedField n r M e target xi k‖ ^ 2 =
      3 * inner ℝ
        (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)))
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
          target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)) := by
  exact norm_sq_frozenHiddenTaylorConditionalReferenceCosineAnalysis hn e _

/-- Unit inner-frequency support makes the manuscript's weighted field
Lipschitz in its two compactified endpoints. -/
theorem norm_sub_frozenReferenceCosineCompactifiedField_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (target : RealTrigPolynomial) (xi : InitialAmplitudeEuclideanSpace n)
    (k l : CompactifiedChordEndpoint) :
    ‖frozenReferenceCosineCompactifiedField n r M e target xi k -
      frozenReferenceCosineCompactifiedField n r M e target xi l‖ ≤
      (|k.1.1 - l.1.1| + |k.1.2 - l.1.2|) *
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
          (fun _ ↦ 1) target.continuous_eval continuous_const‖ := by
  let A := frozenHiddenTaylorConditionalReferenceCosineAnalysis n r M e
  let f := frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
    (nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
    target.continuous_eval
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r k.1.1 k.1.2 e)
  let g := frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
    (nonAmplitudeEnvironmentCompactifiedChordSection n r l.1.1 l.1.2 e)
    target.continuous_eval
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r l.1.1 l.1.2 e)
  change ‖A f - A g‖ ≤ _
  rw [← map_sub]
  exact (norm_frozenHiddenTaylorConditionalReferenceCosineAnalysis_le hn e (f - g)).trans
    (norm_sub_frozenHiddenTaylorConditionalResidualSectionL2_compactified_le
      (Nat.pos_of_ne_zero hn) e he target xi k.1.1 k.1.2 l.1.1 l.1.2)

end

end MMNNTrain
