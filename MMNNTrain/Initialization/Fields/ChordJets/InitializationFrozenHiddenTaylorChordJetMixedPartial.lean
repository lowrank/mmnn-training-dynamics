import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSmoothField

/-!
# The missing mixed endpoint derivative of the chord coefficient jet

The right-endpoint first jet is the left-endpoint first jet after swapping
endpoints.  The mixed second jet is invariant under the same swap, by the
change of variables `t ↦ 1-t` in its integral representation.
-/

namespace MMNNTrain

noncomputable section

/-- Endpoint swap interchanges the first-derivative chord source tests. -/
theorem innerKernelCompactifiedChordEndpointJetTest_two_swap_one
    {n r : ℕ} (fixed : FixedParameters n r) (x y : ℝ) :
    innerKernelCompactifiedChordEndpointJetTest fixed x y 2 =
      innerKernelCompactifiedChordEndpointJetTest fixed y x 1 := by
  funext z
  rfl

/-- The mixed second-derivative chord test is invariant under endpoint
swap, including on the diagonal. -/
theorem innerKernelCompactifiedChordEndpointJetTest_four_swap
    {n r : ℕ} (fixed : FixedParameters n r) (x y : ℝ) :
    innerKernelCompactifiedChordEndpointJetTest fixed y x 4 =
      innerKernelCompactifiedChordEndpointJetTest fixed x y 4 := by
  funext z
  let g : ℝ → ℝ := fun t ↦
    (t * (1 - t)) * innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z
  have hchange : (∫ t in (0 : ℝ)..1, g (1 - t)) = ∫ t in (0 : ℝ)..1, g t := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left g (a := 0) (b := 1) 1)
  have hintegrand (t : ℝ) :
      g (1 - t) = (t * (1 - t)) *
        innerKernelLeftThirdDerivative fixed (x + t * (y - x)) z := by
    have harg : y + (1 - t) * (x - y) = x + t * (y - x) := by ring
    simp only [g, harg]
    ring
  change (∫ t in (0 : ℝ)..1,
      (t * (1 - t)) * innerKernelLeftThirdDerivative fixed (x + t * (y - x)) z) =
    ∫ t in (0 : ℝ)..1,
      (t * (1 - t)) * innerKernelLeftThirdDerivative fixed (y + t * (x - y)) z
  calc
    _ = ∫ t in (0 : ℝ)..1, g (1 - t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact (hintegrand t).symm
    _ = ∫ t in (0 : ℝ)..1, g t := hchange

/-- Differentiating the right-endpoint first jet in the left endpoint gives
the existing mixed second-order jet. -/
theorem hasDerivAt_frozenHiddenTaylorChordJetCoefficient_two_left
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed u y 2) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 4) k) x := by
  have h := hasDerivAt_frozenHiddenTaylorChordJetCoefficient_one_right (M := M)
    fixed hn hfrequency e A target htarget k y x
  simpa only [innerKernelCompactifiedChordEndpointJetTest_two_swap_one,
    innerKernelCompactifiedChordEndpointJetTest_four_swap] using h

/-- The concrete frozen coefficient jet has the full mixed edge required by
the rectangle `H³ → C¹` estimate. -/
theorem frozenHiddenTaylorChordCoefficientField_two_left
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k 2 (u, y))
      (frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k 4 (x, y)) x := by
  exact hasDerivAt_frozenHiddenTaylorChordJetCoefficient_two_left
    fixed hn hfrequency e A target htarget k x y

/-- The ten-component chart jet with both paths to the mixed second
derivative identified. -/
structure ChordCoefficientJet3Mixed (F : Fin 10 → ℝ × ℝ → ℝ) : Prop where
  jet3 : ChordCoefficientJet3 F
  two_left : ∀ x y, HasDerivAt (fun u ↦ F 2 (u, y)) (F 4 (x, y)) x

/-- The frozen chord coefficient realizes the complete mixed chart jet. -/
theorem frozenHiddenTaylorChordCoefficientField_jet3Mixed
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) :
    ChordCoefficientJet3Mixed
      (frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k) := by
  constructor
  · exact frozenHiddenTaylorChordCoefficientField_jet3
      fixed hn hfrequency e A target htarget k
  · intro x y
    exact frozenHiddenTaylorChordCoefficientField_two_left
      fixed hn hfrequency e A target htarget k x y

end

end MMNNTrain
