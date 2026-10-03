import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterCauchyEnvelope
import MMNNTrain.Initialization.Compression.Taylor.InitializationFiniteOrderGeometricTaylorH10Tail

/-!
The deterministic Cauchy-to-`H^10` handoff for the initialized outer columns.

For a circle radius `R > 1`, a uniform complex circle estimate gives the
finite-order direct-Taylor bound with geometric parameter `R⁻¹`.  This file
does not assert the circle estimate on a random initialization event or make a
choice of Taylor degree.
-/

namespace MMNNTrain

open Metric Set MeasureTheory

noncomputable section

private theorem nonneg_of_outerFeature_complex_circle_bound
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) {A R : ℝ} (hR : 0 < R)
    (hbound : ∀ y : ℝ, y ∈ Icc (0 : ℝ) 1 →
      ∀ z ∈ sphere (y : ℂ) R,
        ‖sourceTaylorRescaledComplexOuterFeature fixed trainable k z‖ ≤ A) :
    0 ≤ A := by
  have hcircle : (R : ℂ) ∈ sphere (0 : ℂ) R := by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hR)]
  exact (norm_nonneg _).trans (hbound 0 (by norm_num) (R : ℂ) hcircle)

private theorem nonneg_of_outerWeightCosineFeature_complex_circle_bound
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) {A R : ℝ} (hR : 0 < R)
    (hbound : ∀ y : ℝ, y ∈ Icc (0 : ℝ) 1 →
      ∀ z ∈ sphere (y : ℂ) R,
        ‖sourceTaylorRescaledComplexOuterWeightCosineFeature fixed trainable k i z‖ ≤ A) :
    0 ≤ A := by
  have hcircle : (R : ℂ) ∈ sphere (0 : ℂ) R := by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hR)]
  exact (norm_nonneg _).trans (hbound 0 (by norm_num) (R : ℂ) hcircle)

/-- A uniform complex circle bound of radius `R > 1` for an initialized outer
sine feature gives its finite-order direct-Taylor `H^10` tail. -/
theorem normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_of_complex
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (M : ℕ) (hM : 10 ≤ M) {A R : ℝ} (hR : 1 < R)
    (hbound : ∀ y : ℝ, y ∈ Icc (0 : ℝ) 1 →
      ∀ z ∈ sphere (y : ℂ) R,
        ‖sourceTaylorRescaledComplexOuterFeature fixed trainable k z‖ ≤ A) :
    normalizedIntervalH10Norm
      (outerFeature fixed trainable k -
        sourcePolynomialTest (sourceTaylorPolynomial (outerFeature fixed trainable k) M))
      ((contDiff_of_contDiff_sourceTaylorRescaled (outerFeature fixed trainable k) 10
        ((contDiff_sourceTaylorRescaled_outerFeature (M + 1) fixed trainable k).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest
          (sourceTaylorPolynomial (outerFeature fixed trainable k) M) 10)) ≤
      √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A R⁻¹ m ^ 2) := by
  apply normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le_of_finite_geometric_envelope
    M hM
  · exact nonneg_of_outerFeature_complex_circle_bound fixed trainable k
      (lt_trans (by norm_num) hR) hbound
  · exact inv_nonneg.mpr (le_of_lt (lt_trans (by norm_num) hR))
  · exact contDiff_sourceTaylorRescaled_outerFeature (M + 1) fixed trainable k
  · intro y hy
    exact (hasRescaledCauchyTaylorCoefficientEnvelope_outerFeature_of_complex
      fixed trainable k (lt_trans (by norm_num) hR) hbound) (M + 1) y hy

/-- A uniform complex circle bound of radius `R > 1` for an initialized
cosine--outer-weight response column gives its finite-order direct-Taylor
`H^10` tail. -/
theorem normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le_of_complex
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) (M : ℕ) (hM : 10 ≤ M) {A R : ℝ} (hR : 1 < R)
    (hbound : ∀ y : ℝ, y ∈ Icc (0 : ℝ) 1 →
      ∀ z ∈ sphere (y : ℂ) R,
        ‖sourceTaylorRescaledComplexOuterWeightCosineFeature fixed trainable k i z‖ ≤ A) :
    normalizedIntervalH10Norm
      (outerWeightCosineFeature fixed trainable k i -
        sourcePolynomialTest
          (sourceTaylorPolynomial (outerWeightCosineFeature fixed trainable k i) M))
      ((contDiff_of_contDiff_sourceTaylorRescaled
        (outerWeightCosineFeature fixed trainable k i) 10
        ((contDiff_sourceTaylorRescaled_outerWeightCosineFeature (M + 1)
          fixed trainable k i).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest
          (sourceTaylorPolynomial (outerWeightCosineFeature fixed trainable k i) M) 10)) ≤
      √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A R⁻¹ m ^ 2) := by
  apply normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le_of_finite_geometric_envelope
    M hM
  · exact nonneg_of_outerWeightCosineFeature_complex_circle_bound fixed trainable k i
      (lt_trans (by norm_num) hR) hbound
  · exact inv_nonneg.mpr (le_of_lt (lt_trans (by norm_num) hR))
  · exact contDiff_sourceTaylorRescaled_outerWeightCosineFeature (M + 1)
      fixed trainable k i
  · intro y hy
    exact (hasRescaledCauchyTaylorCoefficientEnvelope_outerWeightCosineFeature_of_complex
      fixed trainable k i (lt_trans (by norm_num) hR) hbound) (M + 1) y hy

end

end MMNNTrain
