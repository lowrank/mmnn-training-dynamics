import
  MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinorQuantitativeMargin
import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineSmallBall

/-!
The conditional selected-five-row small-ball adapter.

A literal selected-minor determinant and trace certificate supplies the
singular-value premise of the existing reference-cosine energy small ball.
No probability estimate for the environmental certificate is asserted here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- A positive determinant floor and trace ceiling for one selected
reference-cosine minor give the corresponding conditional fifth-power energy
small ball. -/
theorem
measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_fiveRowMinor_det_trace
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (s : Fin 5 → Fin n) (hs : Function.Injective s)
    {delta traceCap sigma u : ℝ} (hdelta : 0 < delta)
    (hdet : delta ≤ (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s).det)
    (htrace : (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e v hv s).trace ≤ traceCap)
    (htraceCap : 0 < traceCap) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hsigmaSq : sigma ^ 2 ≤ delta / traceCap ^ 4) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi |
        inner ℝ
          (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
            (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) ≤
            u ^ 2 / 3} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  apply measure_map_frozenHiddenTaylorConditionalReferenceCosineEnergy_le_of_finiteTests
    hn e target v htarget hv
      (frozenHiddenTaylorConditionalReferenceCosineRowCombinationTests
        (n := n) (r := r) (M := M) e
          (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s))
  · exact frozenHiddenTaylorConditionalReferenceCosineFiniteTestDomination_of_rowContraction
      e (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelectionMatrix s)
      (frozenHiddenTaylorConditionalReferenceCosineFiveRowSelection_rowContraction s hs)
  · exact hu
  · exact hsigma
  · rw [← frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_eq_exact]
    exact
   frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMap_singularValue_four_lower_of_det_trace
        e v hv s hdelta hdet htrace htraceCap hsigma hsigmaSq

end

end MMNNTrain
