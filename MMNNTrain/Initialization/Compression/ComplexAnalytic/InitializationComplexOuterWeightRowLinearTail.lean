import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowLinearTail
import Mathlib.Analysis.Complex.Norm

/-!
Gaussian control of one deterministic complex linear functional of one
initialized outer-weight row.  The coefficient vector is fixed before the
initialization sample; this module has no adaptive coefficient, outer-field,
or network-level assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

noncomputable section

/-- A complex linear functional of a real outer-weight row with deterministic
complex coefficients. -/
def complexOuterWeightRowLinearFunctional (r : ℕ) (a : Fin r → ℂ)
    (row : Fin r → ℝ) : ℂ :=
  ∑ i, (row i : ℂ) * a i

/-- The exact real-part variance proxy of a deterministic complex outer-row
functional. -/
def complexOuterWeightRowRealVarianceProxy (r : ℕ) (a : Fin r → ℂ) : ℝ≥0 :=
  outerWeightLinearVarianceProxy r (fun i => (a i).re)

/-- The exact imaginary-part variance proxy of a deterministic complex
outer-row functional. -/
def complexOuterWeightRowImagVarianceProxy (r : ℕ) (a : Fin r → ℂ) : ℝ≥0 :=
  outerWeightLinearVarianceProxy r (fun i => (a i).im)

/-- The real part is the real weighted-row functional with coefficient
vector `Re a`. -/
theorem re_complexOuterWeightRowLinearFunctional
    {r : ℕ} (a : Fin r → ℂ) (row : Fin r → ℝ) :
    (complexOuterWeightRowLinearFunctional r a row).re =
      ∑ i, (a i).re * row i := by
  unfold complexOuterWeightRowLinearFunctional
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The imaginary part is the real weighted-row functional with coefficient
vector `Im a`. -/
theorem im_complexOuterWeightRowLinearFunctional
    {r : ℕ} (a : Fin r → ℂ) (row : Fin r → ℝ) :
    (complexOuterWeightRowLinearFunctional r a row).im =
      ∑ i, (a i).im * row i := by
  unfold complexOuterWeightRowLinearFunctional
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The real component of the deterministic complex outer-row functional has
its exact real-part Gaussian variance proxy. -/
theorem initialization_complexOuterWeightRowLinearFunctional_re_absTail_measure_le
    (n r : ℕ) (k : Fin n) (a : Fin r → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |(complexOuterWeightRowLinearFunctional r a
        (initializationOuterWeightRowVector n r k z)).re|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (complexOuterWeightRowRealVarianceProxy r a : ℝ))) := by
  rw [show {z | ε ≤ |(complexOuterWeightRowLinearFunctional r a
      (initializationOuterWeightRowVector n r k z)).re|} =
      {z | ε ≤ |∑ i, (a i).re * z (.outerWeight k i)|} by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [re_complexOuterWeightRowLinearFunctional]
      rfl]
  simpa only [complexOuterWeightRowRealVarianceProxy] using
    initialization_outerWeight_row_weighted_absTail_measure_le n r k
      (fun i => (a i).re) hε

/-- The imaginary component of the deterministic complex outer-row
functional has its exact imaginary-part Gaussian variance proxy. -/
theorem initialization_complexOuterWeightRowLinearFunctional_im_absTail_measure_le
    (n r : ℕ) (k : Fin n) (a : Fin r → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |(complexOuterWeightRowLinearFunctional r a
        (initializationOuterWeightRowVector n r k z)).im|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (complexOuterWeightRowImagVarianceProxy r a : ℝ))) := by
  rw [show {z | ε ≤ |(complexOuterWeightRowLinearFunctional r a
      (initializationOuterWeightRowVector n r k z)).im|} =
      {z | ε ≤ |∑ i, (a i).im * z (.outerWeight k i)|} by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [im_complexOuterWeightRowLinearFunctional]
      rfl]
  simpa only [complexOuterWeightRowImagVarianceProxy] using
    initialization_outerWeight_row_weighted_absTail_measure_le n r k
      (fun i => (a i).im) hε

/-- The complex norm tail is the union of the real and imaginary weighted-row
tails at threshold `ε / 2`, retaining their two exact variance proxies. -/
theorem initialization_complexOuterWeightRowLinearFunctional_norm_tail_measure_le
    (n r : ℕ) (k : Fin n) (a : Fin r → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ ‖complexOuterWeightRowLinearFunctional r a
        (initializationOuterWeightRowVector n r k z)‖} ≤
      2 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (complexOuterWeightRowRealVarianceProxy r a : ℝ))) +
      2 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (complexOuterWeightRowImagVarianceProxy r a : ℝ))) := by
  let u : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    (complexOuterWeightRowLinearFunctional r a
      (initializationOuterWeightRowVector n r k z)).re
  let v : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    (complexOuterWeightRowLinearFunctional r a
      (initializationOuterWeightRowVector n r k z)).im
  have hsubset : {z | ε ≤ ‖complexOuterWeightRowLinearFunctional r a
      (initializationOuterWeightRowVector n r k z)‖} ⊆
      {z | ε / 2 ≤ |u z|} ∪ {z | ε / 2 ≤ |v z|} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_contra h
    push_neg at h
    have hnorm : ‖complexOuterWeightRowLinearFunctional r a
        (initializationOuterWeightRowVector n r k z)‖ ≤ |u z| + |v z| :=
      Complex.norm_le_abs_re_add_abs_im _
    have hlt : |u z| + |v z| < ε := by
      nlinarith [h.1, h.2]
    exact (not_lt_of_ge hz) (lt_of_le_of_lt hnorm hlt)
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ ‖complexOuterWeightRowLinearFunctional r a
          (initializationOuterWeightRowVector n r k z)‖} ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        ({z | ε / 2 ≤ |u z|} ∪ {z | ε / 2 ≤ |v z|}) :=
      measureReal_mono hsubset
    _ ≤ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real {z | ε / 2 ≤ |u z|} +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real {z | ε / 2 ≤ |v z|} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexOuterWeightRowRealVarianceProxy r a : ℝ))) +
        2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexOuterWeightRowImagVarianceProxy r a : ℝ))) := by
      gcongr
      · exact initialization_complexOuterWeightRowLinearFunctional_re_absTail_measure_le
          n r k a (by positivity)
      · exact initialization_complexOuterWeightRowLinearFunctional_im_absTail_measure_le
          n r k a (by positivity)

end

end MMNNTrain
