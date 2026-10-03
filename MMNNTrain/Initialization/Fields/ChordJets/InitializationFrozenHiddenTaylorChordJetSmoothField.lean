import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetHigherCoefficientDerivatives
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetChartIntegratedEnergy

/-!
# Continuous third-order jet of the frozen chord coefficient field

Each of the ten coefficient fields is jointly continuous in the two chart
endpoints. The derivative edges below reach every multiindex through total
order three. These are classical pointwise identities, including on the
diagonal, for the smooth core used in the chart Sobolev argument.
-/

namespace MMNNTrain

noncomputable section

/-- A two-variable scalar field with a continuous ten-component jet through
order three. The edges choose one derivative path for each mixed multiindex. -/
structure ChordCoefficientJet3 (F : Fin 10 → ℝ × ℝ → ℝ) : Prop where
  continuous : ∀ j, Continuous (F j)
  zero_left : ∀ x y, HasDerivAt (fun u ↦ F 0 (u, y)) (F 1 (x, y)) x
  zero_right : ∀ x y, HasDerivAt (fun u ↦ F 0 (x, u)) (F 2 (x, y)) y
  one_left : ∀ x y, HasDerivAt (fun u ↦ F 1 (u, y)) (F 3 (x, y)) x
  one_right : ∀ x y, HasDerivAt (fun u ↦ F 1 (x, u)) (F 4 (x, y)) y
  two_right : ∀ x y, HasDerivAt (fun u ↦ F 2 (x, u)) (F 5 (x, y)) y
  three_left : ∀ x y, HasDerivAt (fun u ↦ F 3 (u, y)) (F 6 (x, y)) x
  three_right : ∀ x y, HasDerivAt (fun u ↦ F 3 (x, u)) (F 7 (x, y)) y
  four_right : ∀ x y, HasDerivAt (fun u ↦ F 4 (x, u)) (F 8 (x, y)) y
  five_right : ∀ x y, HasDerivAt (fun u ↦ F 5 (x, u)) (F 9 (x, y)) y

/-- The coefficient at endpoint-jet index `j`, viewed as a field on the
two-endpoint chart. -/
def frozenHiddenTaylorChordCoefficientField {n r M : ℕ}
    (fixed : FixedParameters n r) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (k : Fin n)
    (j : Fin 10) (p : ℝ × ℝ) : ℝ :=
  outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
    (innerKernelCompactifiedChordEndpointJetTest fixed p.1 p.2 j) k

/-- The frozen chord coefficient has a continuous third-order endpoint jet
under unit frequency support. -/
theorem frozenHiddenTaylorChordCoefficientField_jet3
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) :
    ChordCoefficientJet3
      (frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k) := by
  constructor
  · intro j
    exact continuous_frozenHiddenTaylorChordJetCoefficient_chart
      fixed e A target htarget j k
  · intro x y
    simpa [frozenHiddenTaylorChordCoefficientField,
      innerKernelCompactifiedChordEndpointJetTest] using
      hasDerivAt_frozenHiddenTaylorChordCoefficient_left
        fixed hn hfrequency e A target htarget k x y
  · intro x y
    simpa [frozenHiddenTaylorChordCoefficientField,
      innerKernelCompactifiedChordEndpointJetTest] using
      hasDerivAt_frozenHiddenTaylorChordCoefficient_right
        fixed hn hfrequency e A target htarget k x y
  · intro x y
    exact hasDerivAt_frozenHiddenTaylorChordJetCoefficient_one_left
      fixed hn hfrequency e A target htarget k x y
  · intro x y
    exact hasDerivAt_frozenHiddenTaylorChordJetCoefficient_one_right
      fixed hn hfrequency e A target htarget k x y
  · intro x y
    exact hasDerivAt_frozenHiddenTaylorChordJetCoefficient_two_right
      fixed hn hfrequency e A target htarget k x y
  · intro x y
    exact hasDerivAt_frozenHiddenTaylorChordJetCoefficient_three_left
      fixed hn hfrequency e A target htarget k x y
  · intro x y
    exact hasDerivAt_frozenHiddenTaylorChordJetCoefficient_three_right
      fixed hn hfrequency e A target htarget k x y
  · intro x y
    exact hasDerivAt_frozenHiddenTaylorChordJetCoefficient_four_right
      fixed hn hfrequency e A target htarget k x y
  · intro x y
    exact hasDerivAt_frozenHiddenTaylorChordJetCoefficient_five_right
      fixed hn hfrequency e A target htarget k x y

#print axioms frozenHiddenTaylorChordCoefficientField_jet3

end

end MMNNTrain
