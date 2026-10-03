import MMNNTrain.Dynamics.Descent.FirstStepAlgebra

/-!
The exact finite-feature kernel appearing in one population-gradient kick of
a hidden coordinate.  This file records algebraic identities only; it makes
no shell, concentration, or large-width estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The unnormalized finite inner-feature kernel numerator. -/
def innerKernelNumerator {n r : ℕ} (fixed : FixedParameters n r)
    (x y : ℝ) : ℝ :=
  1 + ∑ j, innerFeature fixed j x * innerFeature fixed j y

/-- The width-normalized finite inner-feature kernel.  The unnormalized
numerator is retained separately so exact identities need no width
positivity or nonzero-width assumption. -/
def innerKernel {n r : ℕ} (fixed : FixedParameters n r) (x y : ℝ) : ℝ :=
  (1 / (n : ℝ)) * innerKernelNumerator fixed x y

/-- The exact hidden-coordinate displacement is the residual paired with
the finite inner-feature kernel numerator. -/
theorem hiddenCoordinate_populationGradientStep_eq_integral_innerKernelNumerator
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (eta x : ℝ) (i : Fin r) :
    hiddenCoordinate fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta) i x =
      hiddenCoordinate fixed parameters i x - eta *
        ∫ y, residual fixed parameters target y *
          hiddenTangentCoefficient fixed parameters i y *
            innerKernelNumerator fixed x y ∂normalizedIntervalMeasure := by
  have hBias : Integrable (fun y => residual fixed parameters target y *
      hiddenTangentCoefficient fixed parameters i y) normalizedIntervalMeasure := by
    simpa only [networkTangentFeature] using
      integrable_residual_mul_networkTangentFeature_hiddenBias fixed parameters htarget i
  have hWeight (j : Fin n) : Integrable (fun y => residual fixed parameters target y *
      (hiddenTangentCoefficient fixed parameters i y * innerFeature fixed j y))
      normalizedIntervalMeasure := by
    simpa only [networkTangentFeature] using
      integrable_residual_mul_networkTangentFeature_hiddenWeight
        fixed parameters htarget i j
  have hTerm (j : Fin n) : Integrable (fun y => residual fixed parameters target y *
      (hiddenTangentCoefficient fixed parameters i y *
        (innerFeature fixed j x * innerFeature fixed j y)))
      normalizedIntervalMeasure := by
    rw [show (fun y => residual fixed parameters target y *
        (hiddenTangentCoefficient fixed parameters i y *
          (innerFeature fixed j x * innerFeature fixed j y))) =
        fun y => (residual fixed parameters target y *
          (hiddenTangentCoefficient fixed parameters i y * innerFeature fixed j y)) *
            innerFeature fixed j x by
          funext y
          ring]
    exact (hWeight j).mul_const (innerFeature fixed j x)
  have hSum : Integrable (fun y => ∑ j, residual fixed parameters target y *
      (hiddenTangentCoefficient fixed parameters i y *
        (innerFeature fixed j x * innerFeature fixed j y)))
      normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ fun j _ => hTerm j
  have hExpansion :
      (fun y => residual fixed parameters target y *
        hiddenTangentCoefficient fixed parameters i y * innerKernelNumerator fixed x y) =
      fun y => residual fixed parameters target y *
          hiddenTangentCoefficient fixed parameters i y +
        ∑ j, residual fixed parameters target y *
          (hiddenTangentCoefficient fixed parameters i y *
            (innerFeature fixed j x * innerFeature fixed j y)) := by
    funext y
    unfold innerKernelNumerator
    rw [mul_add, Finset.mul_sum]
    ring_nf
  have hIntegralExpansion :
      (∫ y, residual fixed parameters target y *
        hiddenTangentCoefficient fixed parameters i y * innerKernelNumerator fixed x y
          ∂normalizedIntervalMeasure) =
        (∫ y, residual fixed parameters target y *
          hiddenTangentCoefficient fixed parameters i y ∂normalizedIntervalMeasure) +
        ∫ y, ∑ j, residual fixed parameters target y *
          (hiddenTangentCoefficient fixed parameters i y *
            (innerFeature fixed j x * innerFeature fixed j y))
          ∂normalizedIntervalMeasure := by
    rw [hExpansion, integral_add hBias hSum]
  rw [hiddenCoordinate_populationGradientStep, hIntegralExpansion,
    integral_finsetSum Finset.univ fun j _ => hTerm j]
  simp only [networkTangentFeature]
  apply congrArg (fun z => hiddenCoordinate fixed parameters i x - eta * z)
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show (fun y => residual fixed parameters target y *
      (hiddenTangentCoefficient fixed parameters i y *
        (innerFeature fixed j x * innerFeature fixed j y))) =
      fun y => (residual fixed parameters target y *
        (hiddenTangentCoefficient fixed parameters i y * innerFeature fixed j y)) *
          innerFeature fixed j x by
        funext y
        ring, integral_mul_const]

/-- For nonzero width, the normalized kernel gives the equivalent exact
`n * eta` form of the hidden-coordinate kick. -/
theorem hiddenCoordinate_populationGradientStep_eq_integral_innerKernel
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) {target : ℝ → ℝ}
    (htarget : Continuous target) (hn : n ≠ 0) (eta x : ℝ) (i : Fin r) :
    hiddenCoordinate fixed
        (simultaneousStep parameters (populationGradient fixed parameters target) eta) i x =
      hiddenCoordinate fixed parameters i x - (n : ℝ) * eta *
        ∫ y, residual fixed parameters target y *
          hiddenTangentCoefficient fixed parameters i y * innerKernel fixed x y
            ∂normalizedIntervalMeasure := by
  rw [hiddenCoordinate_populationGradientStep_eq_integral_innerKernelNumerator
    fixed parameters htarget eta x i]
  have hkernelIntegral :
      (∫ y, residual fixed parameters target y *
        hiddenTangentCoefficient fixed parameters i y * innerKernel fixed x y
          ∂normalizedIntervalMeasure) =
        (1 / (n : ℝ)) *
          ∫ y, residual fixed parameters target y *
            hiddenTangentCoefficient fixed parameters i y * innerKernelNumerator fixed x y
              ∂normalizedIntervalMeasure := by
    rw [show (fun y => residual fixed parameters target y *
        hiddenTangentCoefficient fixed parameters i y * innerKernel fixed x y) =
        fun y => (1 / (n : ℝ)) *
          (residual fixed parameters target y *
            hiddenTangentCoefficient fixed parameters i y * innerKernelNumerator fixed x y) by
          funext y
          unfold innerKernel
          ring, integral_const_mul]
  rw [hkernelIntegral]
  have hnReal : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  field_simp [hnReal]

end

end MMNNTrain
