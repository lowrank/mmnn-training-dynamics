import MMNNTrain.Model.Analysis.BoundedIntervalSobolev10
import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceTaylorPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
The finite smooth-core `H^10` estimate for direct source Taylor candidates.

This turns derivative-wise remainder envelopes on `[-1, 1]` into the finite
jet norm used by the analytic compression layer.  It deliberately does not
identify the direct Taylor candidate with a Legendre projection, nor prove a
Bernstein-ellipse rate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Affinely evaluated source polynomials are smooth to every finite order. -/
theorem contDiff_sourcePolynomialTest (p : Polynomial ℝ) (m : ℕ) :
    ContDiff ℝ m (sourcePolynomialTest p) := by
  unfold sourcePolynomialTest
  simpa [Function.comp_def, Polynomial.aeval_def] using
    (p.contDiff_aeval (𝕜 := ℝ) m).comp (by fun_prop :
      ContDiff ℝ m (fun x : ℝ => (x + 1) / 2))

/-- A pointwise envelope for one derivative controls its normalized interval
`L²` representative. -/
theorem norm_normalizedIntervalIteratedDerivL2_le_of_envelope
    (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) (m : Fin 11) {C : ℝ} (hC : 0 ≤ C)
    (henvelope : ∀ x ∈ Icc (-1 : ℝ) 1, ‖iteratedDeriv m f x‖ ≤ C) :
    ‖normalizedIntervalIteratedDerivL2 f hf m‖ ≤ C := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  let hmem := normalizedInterval_iteratedDeriv_memLpTwo f hf m
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  refine (Lp.norm_le_of_ae_bound (f := hmem.toLp (iteratedDeriv m f)) hC ?_).trans_eq ?_
  · filter_upwards [hmem.coeFn_toLp, hIcc] with x hLp hx
    rw [hLp]
    exact henvelope x hx
  · have hmass : measureUnivNNReal normalizedIntervalMeasure = 1 := by
      change (normalizedIntervalMeasure Set.univ).toNNReal = 1
      rw [normalizedIntervalMeasure_univ]
      norm_num
    simp [hmass]

/-- Derivative-wise envelopes control the smooth-core bounded-interval
`H^10` norm by their Euclidean sum. -/
theorem normalizedIntervalH10Norm_le_of_derivative_envelopes
    (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) (C : Fin 11 → ℝ)
    (hC : ∀ m, 0 ≤ C m)
    (henvelope : ∀ m : Fin 11, ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv m.1 f x‖ ≤ C m) :
    normalizedIntervalH10Norm f hf ≤ √(∑ m, C m ^ 2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  change normalizedIntervalH10Norm f hf ^ 2 ≤ _
  rw [normalizedIntervalH10Norm_sq, Real.sq_sqrt]
  · refine Finset.sum_le_sum fun m _ => ?_
    exact (sq_le_sq₀ (norm_nonneg _) (hC m)).mpr
      (norm_normalizedIntervalIteratedDerivL2_le_of_envelope f hf m (hC m)
        (henvelope m))
  · exact Finset.sum_nonneg fun m _ => sq_nonneg (C m)

/-- A derivative envelope for the direct source Taylor remainder yields a
finite smooth-core `H^10` bound.  Establishing this hypothesis with a useful
analytic rate is the remaining source-specific calculation. -/
theorem normalizedIntervalH10Norm_sub_sourceTaylorPolynomial_le
    {f : ℝ → ℝ} (hf : ContDiff ℝ 10 f) (M : ℕ) (C : Fin 11 → ℝ)
    (hC : ∀ m, 0 ≤ C m)
    (henvelope : ∀ m : Fin 11, ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv m.1
        (f - sourcePolynomialTest (sourceTaylorPolynomial f M)) x‖ ≤ C m) :
    normalizedIntervalH10Norm
      (f - sourcePolynomialTest (sourceTaylorPolynomial f M))
      (hf.sub (contDiff_sourcePolynomialTest (sourceTaylorPolynomial f M) 10)) ≤
      √(∑ m, C m ^ 2) :=
  normalizedIntervalH10Norm_le_of_derivative_envelopes _
    (hf.sub (contDiff_sourcePolynomialTest (sourceTaylorPolynomial f M) 10)) C hC henvelope

end

end MMNNTrain
