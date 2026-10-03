import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetCoefficientDerivatives

/-!
# Higher endpoint derivatives of frozen chord coefficients

The first endpoint-jet coefficients differentiate to the second-order jet
coefficients. The underlying chord identities hold on the diagonal as well.
-/

namespace MMNNTrain

noncomputable section

/-- Differentiating the first-endpoint coefficient once more in that endpoint
gives jet index three. -/
theorem hasDerivAt_frozenHiddenTaylorChordJetCoefficient_one_left
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed u y 1) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 3) k) x := by
  apply hasDerivAt_frozenHiddenTaylorCoefficient_of_boundedTestDerivative (B := 1)
    e A target htarget k
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed u y 1 z)
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed u y 3 z)
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed u y 1
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed u y 3
  · intro u z
    have hrepr (q : ℝ) :
        innerKernelCompactifiedChordEndpointJetTest fixed q y 1 z =
          deriv (fun v ↦ innerKernelCompactifiedChord fixed v y z) q := by
      simpa [innerKernelCompactifiedChordEndpointJetTest] using
        (hasDerivAt_innerKernelCompactifiedChord_left fixed hn hfrequency q y z).deriv.symm
    have h := hasDerivAt_innerKernelCompactifiedChord_leftDerivative
      fixed hn hfrequency u y z
    rw [show (fun q ↦ innerKernelCompactifiedChordEndpointJetTest fixed q y 1 z) =
      (fun q ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v y z) q) from funext hrepr]
    simpa [innerKernelCompactifiedChordEndpointJetTest] using h
  · norm_num
  · intro u z
    exact abs_innerKernelCompactifiedChordEndpointJetTest_le_one
      fixed hn hfrequency u y 3 z

/-- Differentiating the first-endpoint coefficient in the second endpoint
gives the mixed second-order jet coefficient. -/
theorem hasDerivAt_frozenHiddenTaylorChordJetCoefficient_one_right
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x u 1) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 4) k) y := by
  apply hasDerivAt_frozenHiddenTaylorCoefficient_of_boundedTestDerivative (B := 1)
    e A target htarget k
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed x u 1 z)
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed x u 4 z)
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed x u 1
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed x u 4
  · intro u z
    have hrepr (q : ℝ) :
        innerKernelCompactifiedChordEndpointJetTest fixed x q 1 z =
          deriv (fun v ↦ innerKernelCompactifiedChord fixed v q z) x := by
      simpa [innerKernelCompactifiedChordEndpointJetTest] using
        (hasDerivAt_innerKernelCompactifiedChord_left fixed hn hfrequency x q z).deriv.symm
    have h := hasDerivAt_innerKernelCompactifiedChord_leftDerivative_right
      fixed hn hfrequency x u z
    rw [show (fun q ↦ innerKernelCompactifiedChordEndpointJetTest fixed x q 1 z) =
      (fun q ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v q z) x) from funext hrepr]
    simpa [innerKernelCompactifiedChordEndpointJetTest] using h
  · norm_num
  · intro u z
    exact abs_innerKernelCompactifiedChordEndpointJetTest_le_one
      fixed hn hfrequency x u 4 z

/-- Differentiating the second-endpoint coefficient once more in that endpoint
gives jet index five. -/
theorem hasDerivAt_frozenHiddenTaylorChordJetCoefficient_two_right
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x u 2) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 5) k) y := by
  apply hasDerivAt_frozenHiddenTaylorCoefficient_of_boundedTestDerivative (B := 1)
    e A target htarget k
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed x u 2 z)
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed x u 5 z)
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed x u 2
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed x u 5
  · intro u z
    have hrepr (q : ℝ) :
        innerKernelCompactifiedChordEndpointJetTest fixed x q 2 z =
          deriv (fun v ↦ innerKernelCompactifiedChord fixed x v z) q := by
      simpa [innerKernelCompactifiedChordEndpointJetTest] using
        (hasDerivAt_innerKernelCompactifiedChord_right fixed hn hfrequency x q z).deriv.symm
    have h := hasDerivAt_innerKernelCompactifiedChord_rightDerivative
      fixed hn hfrequency x u z
    rw [show (fun q ↦ innerKernelCompactifiedChordEndpointJetTest fixed x q 2 z) =
      (fun q ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed x v z) q) from funext hrepr]
    simpa [innerKernelCompactifiedChordEndpointJetTest] using h
  · norm_num
  · intro u z
    exact abs_innerKernelCompactifiedChordEndpointJetTest_le_one
      fixed hn hfrequency x u 5 z

/-- The left-endpoint derivative of jet index 3 is jet index 6. -/
theorem hasDerivAt_frozenHiddenTaylorChordJetCoefficient_three_left
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed u y 3) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 6) k) x := by
  apply hasDerivAt_frozenHiddenTaylorCoefficient_of_boundedTestDerivative (B := 1)
    e A target htarget k
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed u y 3 z)
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed u y 6 z)
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed u y 3
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed u y 6
  · intro u z
    have hrepr (q : ℝ) :
        innerKernelCompactifiedChordEndpointJetTest fixed q y 3 z =
          deriv (fun w ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v y z) w) q := by
      simpa [innerKernelCompactifiedChordEndpointJetTest] using
        (hasDerivAt_innerKernelCompactifiedChord_leftDerivative
          fixed hn hfrequency q y z).deriv.symm
    have h := hasDerivAt_innerKernelCompactifiedChord_leftSecondDerivative
      fixed hn hfrequency u y z
    rw [show (fun q ↦ innerKernelCompactifiedChordEndpointJetTest fixed q y 3 z) =
      (fun q ↦ deriv (fun w ↦ deriv (fun v ↦
        innerKernelCompactifiedChord fixed v y z) w) q) from funext hrepr]
    simpa [innerKernelCompactifiedChordEndpointJetTest] using h
  · norm_num
  · intro u z
    exact abs_innerKernelCompactifiedChordEndpointJetTest_le_one
      fixed hn hfrequency u y 6 z

/-- The right-endpoint derivative of jet index 3 is jet index 7. -/
theorem hasDerivAt_frozenHiddenTaylorChordJetCoefficient_three_right
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x u 3) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 7) k) y := by
  apply hasDerivAt_frozenHiddenTaylorCoefficient_of_boundedTestDerivative (B := 1)
    e A target htarget k
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed x u 3 z)
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed x u 7 z)
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed x u 3
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed x u 7
  · intro u z
    have hrepr (q : ℝ) :
        innerKernelCompactifiedChordEndpointJetTest fixed x q 3 z =
          deriv (fun w ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v q z) w) x := by
      simpa [innerKernelCompactifiedChordEndpointJetTest] using
        (hasDerivAt_innerKernelCompactifiedChord_leftDerivative
          fixed hn hfrequency x q z).deriv.symm
    have h := hasDerivAt_innerKernelCompactifiedChord_leftSecondDerivative_right
      fixed hn hfrequency x u z
    rw [show (fun q ↦ innerKernelCompactifiedChordEndpointJetTest fixed x q 3 z) =
      (fun q ↦ deriv (fun w ↦ deriv (fun v ↦
        innerKernelCompactifiedChord fixed v q z) w) x) from funext hrepr]
    simpa [innerKernelCompactifiedChordEndpointJetTest] using h
  · norm_num
  · intro u z
    exact abs_innerKernelCompactifiedChordEndpointJetTest_le_one
      fixed hn hfrequency x u 7 z

/-- The right-endpoint derivative of jet index 4 is jet index 8. -/
theorem hasDerivAt_frozenHiddenTaylorChordJetCoefficient_four_right
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x u 4) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 8) k) y := by
  apply hasDerivAt_frozenHiddenTaylorCoefficient_of_boundedTestDerivative (B := 1)
    e A target htarget k
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed x u 4 z)
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed x u 8 z)
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed x u 4
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed x u 8
  · intro u z
    have hrepr (q : ℝ) :
        innerKernelCompactifiedChordEndpointJetTest fixed x q 4 z =
          deriv (fun q' ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed v q' z) x) q := by
      simpa [innerKernelCompactifiedChordEndpointJetTest] using
        (hasDerivAt_innerKernelCompactifiedChord_leftDerivative_right
          fixed hn hfrequency x q z).deriv.symm
    have h := hasDerivAt_innerKernelCompactifiedChord_leftDerivative_rightDerivative
      fixed hn hfrequency x u z
    rw [show (fun q ↦ innerKernelCompactifiedChordEndpointJetTest fixed x q 4 z) =
      (fun q ↦ deriv (fun q' ↦ deriv (fun v ↦
        innerKernelCompactifiedChord fixed v q' z) x) q) from funext hrepr]
    simpa [innerKernelCompactifiedChordEndpointJetTest] using h
  · norm_num
  · intro u z
    exact abs_innerKernelCompactifiedChordEndpointJetTest_le_one
      fixed hn hfrequency x u 8 z

/-- The right-endpoint derivative of jet index 5 is jet index 9. -/
theorem hasDerivAt_frozenHiddenTaylorChordJetCoefficient_five_right
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x u 5) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 9) k) y := by
  apply hasDerivAt_frozenHiddenTaylorCoefficient_of_boundedTestDerivative (B := 1)
    e A target htarget k
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed x u 5 z)
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed x u 9 z)
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed x u 5
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed x u 9
  · intro u z
    have hrepr (q : ℝ) :
        innerKernelCompactifiedChordEndpointJetTest fixed x q 5 z =
          deriv (fun w ↦ deriv (fun v ↦ innerKernelCompactifiedChord fixed x v z) w) q := by
      simpa [innerKernelCompactifiedChordEndpointJetTest] using
        (hasDerivAt_innerKernelCompactifiedChord_rightDerivative
          fixed hn hfrequency x q z).deriv.symm
    have h := hasDerivAt_innerKernelCompactifiedChord_rightSecondDerivative
      fixed hn hfrequency x u z
    rw [show (fun q ↦ innerKernelCompactifiedChordEndpointJetTest fixed x q 5 z) =
      (fun q ↦ deriv (fun w ↦ deriv (fun v ↦
        innerKernelCompactifiedChord fixed x v z) w) q) from funext hrepr]
    simpa [innerKernelCompactifiedChordEndpointJetTest] using h
  · norm_num
  · intro u z
    exact abs_innerKernelCompactifiedChordEndpointJetTest_le_one
      fixed hn hfrequency x u 9 z

#print axioms hasDerivAt_frozenHiddenTaylorChordJetCoefficient_one_left
#print axioms hasDerivAt_frozenHiddenTaylorChordJetCoefficient_one_right
#print axioms hasDerivAt_frozenHiddenTaylorChordJetCoefficient_two_right
#print axioms hasDerivAt_frozenHiddenTaylorChordJetCoefficient_three_left
#print axioms hasDerivAt_frozenHiddenTaylorChordJetCoefficient_three_right
#print axioms hasDerivAt_frozenHiddenTaylorChordJetCoefficient_four_right
#print axioms hasDerivAt_frozenHiddenTaylorChordJetCoefficient_five_right

end

end MMNNTrain
