import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetEnvironmentChartEnergy
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating frozen chord coefficients in chart variables

The chart's endpoint derivative formulas pass through the normalized source
integral defining a frozen row coefficient. The domination uses only a
uniform derivative bound for the chart test and the integrable residual.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A bounded derivative of a continuous source test can be passed through
the frozen coefficient's normalized source integral. -/
theorem hasDerivAt_frozenHiddenTaylorCoefficient_of_boundedTestDerivative
    {n r M : ℕ} (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (htarget : Continuous target)
    (k : Fin n) (v v' : ℝ → ℝ → ℝ)
    (hv : ∀ u, Continuous (v u)) (hv' : ∀ u, Continuous (v' u))
    (hderiv : ∀ u z, HasDerivAt (fun q ↦ v q z) (v' u z) u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ u z, |v' u z| ≤ B) (x : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
        n r M e A target (v u) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
        n r M e A target (v' x) k) x := by
  let R := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target
  let C := outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k
  let a := outerWeightMatrixEnvironmentOutputAmplitude n r e k
  let F : ℝ → ℝ → ℝ := fun u z ↦ R z * v u z * C z
  let F' : ℝ → ℝ → ℝ := fun u z ↦ R z * v' u z * C z
  let bound : ℝ → ℝ := fun z ↦ |R z| * B
  have hR : Continuous R :=
    continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A htarget
  have hC : Continuous C :=
    continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k
  have hFcont (u : ℝ) : Continuous (F u) := ((hR.mul (hv u)).mul hC)
  have hF'cont (u : ℝ) : Continuous (F' u) := ((hR.mul (hv' u)).mul hC)
  have hFmeas : ∀ᶠ u in nhds x, AEStronglyMeasurable (F u) normalizedIntervalMeasure :=
    Filter.Eventually.of_forall fun u ↦ (hFcont u).aestronglyMeasurable
  have hFint : Integrable (F x) normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact (hFcont x).integrableOn_Icc.smul_measure (by norm_num)
  have hF'meas : AEStronglyMeasurable (F' x) normalizedIntervalMeasure :=
    (hF'cont x).aestronglyMeasurable
  have hboundInt : Integrable bound normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact (hR.abs.mul continuous_const).integrableOn_Icc.smul_measure (by norm_num)
  have hF'bound : ∀ᵐ z ∂normalizedIntervalMeasure,
      ∀ u ∈ (Set.univ : Set ℝ), ‖F' u z‖ ≤ bound z := by
    filter_upwards with z
    intro u _
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hCbound : |C z| ≤ 1 := by
      change |Real.cos
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorPhase n r M e A k ((z + 1) / 2))| ≤ 1
      exact Real.abs_cos_le_one _
    have hcos : |v' u z| * |C z| ≤ B :=
      (mul_le_mul_of_nonneg_right (hbound u z) (abs_nonneg _)).trans
        (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hCbound hB)
    calc
      |R z| * |v' u z| * |C z| = |R z| * (|v' u z| * |C z|) := by ring
      _ ≤ |R z| * B := mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
  have hF'deriv : ∀ᵐ z ∂normalizedIntervalMeasure,
      ∀ u ∈ (Set.univ : Set ℝ), HasDerivAt (F · z) (F' u z) u :=
    Filter.Eventually.of_forall fun z u _ ↦ by
      simpa only [F, F', Function.comp_def] using
        ((hderiv u z).const_mul (R z)).mul_const (C z)
  have hInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := normalizedIntervalMeasure) (x₀ := x) (s := Set.univ)
    (F := F) (F' := F') (bound := bound) (by simp)
    hFmeas hFint hF'meas hF'bound hboundInt hF'deriv).2
  change HasDerivAt (fun u ↦ a * ∫ z, F u z ∂normalizedIntervalMeasure)
    (a * ∫ z, F' x z ∂normalizedIntervalMeasure) x
  exact hInt.const_mul a

#print axioms hasDerivAt_frozenHiddenTaylorCoefficient_of_boundedTestDerivative

/-- The first-endpoint derivative of a frozen chord coefficient is its
first endpoint-jet coefficient, including on the diagonal. -/
theorem hasDerivAt_frozenHiddenTaylorChordCoefficient_left
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
        n r M e A target (innerKernelCompactifiedChord fixed u y) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
        n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 1) k) x := by
  apply hasDerivAt_frozenHiddenTaylorCoefficient_of_boundedTestDerivative (B := 1)
    e A target htarget k
    (fun u z ↦ innerKernelCompactifiedChord fixed u y z)
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed u y 1 z)
  · intro u
    exact continuous_innerKernelCompactifiedChord_right fixed u y
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed u y 1
  · intro u z
    simpa [innerKernelCompactifiedChordEndpointJetTest] using
      hasDerivAt_innerKernelCompactifiedChord_left fixed hn hfrequency u y z
  · norm_num
  · intro u z
    exact abs_innerKernelCompactifiedChordEndpointJetTest_le_one
      fixed hn hfrequency u y 1 z

/-- The second-endpoint derivative of a frozen chord coefficient is its
second endpoint-jet coefficient. -/
theorem hasDerivAt_frozenHiddenTaylorChordCoefficient_right
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (k : Fin n) (x y : ℝ) :
    HasDerivAt
      (fun u ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
        n r M e A target (fun z ↦ innerKernelCompactifiedChord fixed x u z) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
        n r M e A target
        (innerKernelCompactifiedChordEndpointJetTest fixed x y 2) k) y := by
  apply hasDerivAt_frozenHiddenTaylorCoefficient_of_boundedTestDerivative (B := 1)
    e A target htarget k
    (fun u z ↦ innerKernelCompactifiedChord fixed x u z)
    (fun u z ↦ innerKernelCompactifiedChordEndpointJetTest fixed x u 2 z)
  · intro u
    exact continuous_innerKernelCompactifiedChord_right fixed x u
  · intro u
    exact continuous_innerKernelCompactifiedChordEndpointJetTest fixed x u 2
  · intro u z
    simpa [innerKernelCompactifiedChordEndpointJetTest] using
      hasDerivAt_innerKernelCompactifiedChord_right fixed hn hfrequency x u z
  · norm_num
  · intro u z
    exact abs_innerKernelCompactifiedChordEndpointJetTest_le_one
      fixed hn hfrequency x u 2 z

#print axioms hasDerivAt_frozenHiddenTaylorChordCoefficient_left
#print axioms hasDerivAt_frozenHiddenTaylorChordCoefficient_right

end

end MMNNTrain
