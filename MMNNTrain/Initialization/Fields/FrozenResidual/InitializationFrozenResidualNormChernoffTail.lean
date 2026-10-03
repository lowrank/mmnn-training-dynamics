import MMNNTrain.Initialization.ProbabilityBounds.InitializationFiniteGaussianSynthesisNormTail
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualCompactifiedChordLipschitz
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalResidualEnvelope

/-!
# Sharp frozen-residual norm tail

The unmultiplied residual is a fixed offset plus a finite Gaussian synthesis.
The existing trace Chernoff theorem gives the logarithmic-scale tail needed
for the compactified chart's Lipschitz event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A conditional frozen-residual section with unit section envelope has
an exponential norm tail above its deterministic offset. -/
theorem measureReal_frozenHiddenTaylorConditionalResidualSectionL2_norm_ge_exp
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (v : ℝ → ℝ) (hv : Continuous v)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ 1)
    {offsetCap radius : ℝ}
    (hoffset : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0
      target v htarget hv‖ ≤ offsetCap) (hradius : 0 ≤ radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | offsetCap + radius ≤
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
          target v htarget hv‖} ≤
      Real.exp (-(radius ^ 2 / 2) + 1 / 3) := by
  let L : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
  have hS : ∑ k : Fin n, ‖L (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ 1 := by
    simpa only [L, one_pow] using
      sum_norm_sq_frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap_basisFun_le
        hn e v hv (by norm_num : (0 : ℝ) ≤ 1) hsection
  have htail := measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp
    (r := r) L hn hS (radius ^ 2)
  have hsubset :
      {z | offsetCap + radius ≤
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
          target v htarget hv‖} ⊆
      {z | radius ^ 2 ≤
        ‖L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} := by
    intro z hz
    have hfield := frozenHiddenTaylorConditionalResidualSectionL2_eq_offset_add_amplitudeLinearMap
      (M := M) hn e (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
      target v htarget hv
    have hupper :
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
          target v htarget hv‖ ≤
        offsetCap + ‖L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ := by
      rw [hfield]
      change ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0
        target v htarget hv + L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖
        ≤ offsetCap + ‖L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖
      exact (norm_add_le _ _).trans (add_le_add hoffset (le_refl _))
    have hnorm : radius ≤
        ‖L (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ := by
      change offsetCap + radius ≤ _ at hz
      linarith
    exact pow_le_pow_left₀ hradius hnorm 2
  exact (measureReal_mono hsubset).trans htail

/-- The exact unmultiplied norm event used by the compactified chart has
an exponential complement bound, conditional on its offset cap. -/
theorem measureReal_frozenResidualUnmultipliedNormEvent_compl_le_exp
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target : RealTrigPolynomial) {offsetCap radius : ℝ}
    (hoffset : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ offsetCap)
    (hradius : 0 ≤ radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (frozenResidualUnmultipliedNormEvent n r M e target (offsetCap + radius))ᶜ ≤
      Real.exp (-(radius ^ 2 / 2) + 1 / 3) := by
  have hsubset :
      (frozenResidualUnmultipliedNormEvent n r M e target (offsetCap + radius))ᶜ ⊆
      {z | offsetCap + radius ≤
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
          target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖} := by
    intro z hz
    change ¬‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤
      offsetCap + radius at hz
    exact le_of_lt (lt_of_not_ge hz)
  exact (measureReal_mono hsubset).trans
    (measureReal_frozenHiddenTaylorConditionalResidualSectionL2_norm_ge_exp hn e
      target.eval target.continuous_eval (fun _ ↦ 1) continuous_const
      (by intro x hx; simp) hoffset hradius)

end

end MMNNTrain
