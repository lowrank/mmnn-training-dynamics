import MMNNTrain.InitializationFrozenHiddenTaylorChordJetMixedPartial

/-!
# The remaining mixed paths in the frozen chord coefficient jet

The ten concrete source-integrated coefficients represent all endpoint
derivatives through total order three.  The chosen jet paths already reach
every component.  Endpoint symmetry identifies the two remaining alternate
paths, so both orders of differentiation give the same mixed coefficients.
-/

namespace MMNNTrain

noncomputable section

/-- Swapping endpoints exchanges the two pure second-order chord tests. -/
theorem innerKernelCompactifiedChordEndpointJetTest_five_swap_three
    {n r : ℕ} (fixed : FixedParameters n r) (x y : ℝ) :
    innerKernelCompactifiedChordEndpointJetTest fixed x y 5 =
      innerKernelCompactifiedChordEndpointJetTest fixed y x 3 := by
  funext z
  rfl

/-- Endpoint swap exchanges the two mixed third-order chord tests. -/
theorem innerKernelCompactifiedChordEndpointJetTest_seven_swap_eight
    {n r : ℕ} (fixed : FixedParameters n r) (x y : ℝ) :
    innerKernelCompactifiedChordEndpointJetTest fixed y x 7 =
      innerKernelCompactifiedChordEndpointJetTest fixed x y 8 := by
  funext z
  let g : ℝ → ℝ := fun t ↦
    (t * (1 - t) ^ 2) *
      innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z
  have hchange : (∫ t in (0 : ℝ)..1, g (1 - t)) =
      ∫ t in (0 : ℝ)..1, g t := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left g (a := 0) (b := 1) 1)
  have hintegrand (t : ℝ) :
      g (1 - t) = (t ^ 2 * (1 - t)) *
        innerKernelLeftFourthDerivative fixed (x + t * (y - x)) z := by
    have harg : y + (1 - t) * (x - y) = x + t * (y - x) := by ring
    simp only [g, harg]
    ring
  change (∫ t in (0 : ℝ)..1,
      (t ^ 2 * (1 - t)) *
        innerKernelLeftFourthDerivative fixed (x + t * (y - x)) z) =
    ∫ t in (0 : ℝ)..1,
      (t * (1 - t) ^ 2) *
        innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z
  calc
    _ = ∫ t in (0 : ℝ)..1, g (1 - t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact (hintegrand t).symm
    _ = ∫ t in (0 : ℝ)..1, g t := hchange
    _ = ∫ t in (0 : ℝ)..1,
          (t * (1 - t) ^ 2) *
            innerKernelLeftFourthDerivative fixed (y + t * (x - y)) z := by
      rfl

/-- Differentiating the mixed second-order coefficient in the first
endpoint gives the two-left, one-right third-order coefficient. -/
theorem hasDerivAt_frozenHiddenTaylorChordJetCoefficient_four_left
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed u y 4) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 7) k) x := by
  have h := hasDerivAt_frozenHiddenTaylorChordJetCoefficient_four_right (M := M)
    fixed hn hfrequency e A target htarget k y x
  simpa only [innerKernelCompactifiedChordEndpointJetTest_four_swap,
    innerKernelCompactifiedChordEndpointJetTest_seven_swap_eight] using h

/-- Differentiating the pure right-second coefficient in the first
endpoint gives the one-left, two-right third-order coefficient. -/
theorem hasDerivAt_frozenHiddenTaylorChordJetCoefficient_five_left
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed u y 5) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 8) k) x := by
  have h := hasDerivAt_frozenHiddenTaylorChordJetCoefficient_three_right (M := M)
    fixed hn hfrequency e A target htarget k y x
  simpa only [innerKernelCompactifiedChordEndpointJetTest_five_swap_three,
    innerKernelCompactifiedChordEndpointJetTest_seven_swap_eight] using h

/-- The concrete coefficient field admits every first derivative edge
between the ten jet coordinates through total order three. -/
structure ChordCoefficientJet3AllPaths (F : Fin 10 → ℝ × ℝ → ℝ) : Prop where
  mixed : ChordCoefficientJet3Mixed F
  four_left : ∀ x y, HasDerivAt (fun u ↦ F 4 (u, y)) (F 7 (x, y)) x
  five_left : ∀ x y, HasDerivAt (fun u ↦ F 5 (u, y)) (F 8 (x, y)) x

theorem frozenHiddenTaylorChordCoefficientField_jet3AllPaths
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) :
    ChordCoefficientJet3AllPaths
      (frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k) := by
  constructor
  · exact frozenHiddenTaylorChordCoefficientField_jet3Mixed
      fixed hn hfrequency e A target htarget k
  · intro x y
    exact hasDerivAt_frozenHiddenTaylorChordJetCoefficient_four_left
      fixed hn hfrequency e A target htarget k x y
  · intro x y
    exact hasDerivAt_frozenHiddenTaylorChordJetCoefficient_five_left
      fixed hn hfrequency e A target htarget k x y

#print axioms frozenHiddenTaylorChordCoefficientField_jet3AllPaths

end

end MMNNTrain
