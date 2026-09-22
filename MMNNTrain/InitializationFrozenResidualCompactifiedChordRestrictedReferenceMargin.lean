import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorSmallBall
import MMNNTrain.InitializationFrozenResidualCompactifiedChordAmplitudeCovarianceAdapter

/-!
Reduction of the restricted compactified-residual reference margin to a
selected-cosine-test observability estimate.

The existing five-row minor controls an amplitude-to-test singular value.  A
pointwise lower bound by the full moving residual norm additionally requires
the selected cosine tests to observe that residual.  This file isolates that
extra statement exactly and then feeds it through the centered-covariance
Markov adapter.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- Selected cosine-test observability of one moving residual implies the
restricted deterministic reference-covariance margin at that residual. -/
theorem frozenHiddenTaylorConditionalReferenceCosine_margin_of_fiveRow_observability
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : RealTrigPolynomial) (x y : ℝ) (xi : InitialAmplitudeEuclideanSpace n)
    (s : Fin 5 → Fin n) (hs : Function.Injective s) {margin : ℝ}
    (hobserve :
      3 * margin *
          ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
            (n := n) (r := r) (M := M) e
              (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e))‖ ^ 2) :
    margin *
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
      inner ℝ
        (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)))
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
          (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
          target.continuous_eval
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)) := by
  let f := frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
    (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
    (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
  let tests := frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
    (n := n) (r := r) (M := M) e
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s)
  have hdomination : ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
      tests f‖ ^ 2 ≤
      3 * inner ℝ (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e f) f := by
    exact frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination_of_rowContraction
      e (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s)
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelection_rowContraction s hs) f
  have hobserve' : 3 * margin * ‖f‖ ^ 2 ≤
      ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose tests f‖ ^ 2 := by
    simpa only [f, tests] using hobserve
  change margin * ‖f‖ ^ 2 ≤
    inner ℝ (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e f) f
  nlinarith

/-- On the canonical covariance-good amplitude event, selected-cosine-test
observability supplies the actual compactified coefficient-energy lower
margin. -/
theorem compactifiedChordConditionalCoefficientEnergy_lower_of_fiveRow_observability
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    (s : Fin 5 → Fin n) (hs : Function.Injective s) {kappa radius : ℝ}
    (hradius : 0 ≤ radius)
    (hgood : xi ∈ frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent
      n r M radius e)
    (hobserve :
      3 * (kappa + radius) *
          ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
            (n := n) (r := r) (M := M) e
              (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e))‖ ^ 2) :
    kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
      compactifiedChordConditionalCoefficientEnergy n r M target x y e xi := by
  apply compactifiedChordConditionalCoefficientEnergy_lower_of_mem_covarianceGoodEvent
    hn target x y e xi hradius hgood
  exact frozenHiddenTaylorConditionalReferenceCosine_margin_of_fiveRow_observability
    e target x y xi s hs hobserve

/-- The exact two fibre inputs on the transferred determinant/frequency good
event.  The only remaining premise is selected-cosine-test observability of
the moving residual; neither the frozen-residual determinant event nor the
reference five-row singular margin currently implies this pointwise bound. -/
theorem frozenResidualCompactifiedChord_detEvent_covarianceGood_fiber_inputs_of_observability
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (s : Fin 5 → Fin n) (hs : Function.Injective s)
    {referenceFloor rho kappa radius : ℝ} (hradius : 0 < radius)
    (hobserve : ∀ e ∈
      frozenResidualFiveRowGramDeterminantEvent n r M x y
          (referenceFloor - 600 * rho * (2 + rho) ^ 4) ∩
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r,
      ∀ xi ∈ frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius e,
      3 * (kappa + radius) *
          ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        ‖RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
            (n := n) (r := r) (M := M) e
              (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
            (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
            target.continuous_eval
            (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e))‖ ^ 2) :
    (∀ e ∈
      frozenResidualFiveRowGramDeterminantEvent n r M x y
          (referenceFloor - 600 * rho * (2 + rho) ^ 4) ∩
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r,
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          (frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent
            n r M radius e)ᶜ ≤
        ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2)) ∧
    (∀ e ∈
      frozenResidualFiveRowGramDeterminantEvent n r M x y
          (referenceFloor - 600 * rho * (2 + rho) ^ 4) ∩
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r,
      ∀ xi ∈ frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent n r M radius e,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        compactifiedChordConditionalCoefficientEnergy n r M target x y e xi) := by
  constructor
  · intro e _
    exact measure_frozenResidualCompactifiedChordAmplitudeCovarianceGoodEvent_compl_le
      hn e hradius
  · intro e he xi hxi
    exact compactifiedChordConditionalCoefficientEnergy_lower_of_fiveRow_observability
      hn target x y e xi s hs hradius.le hxi (hobserve e he xi hxi)

end

end MMNNTrain
