import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendrePolynomialL2Span

/-!
Pointwise-to-`L²` error transfer for the polynomial candidates used by the
shifted-Legendre compression.  This is intentionally independent of a
particular analytic approximation construction: a Taylor, Chebyshev, or
ellipse estimate can supply the displayed uniform bound.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On the normalized source interval, an almost-everywhere uniform error
bound for an `L²` function and an affine polynomial candidate is also an
`L²`-norm error bound. -/
theorem norm_sub_sourcePolynomialTestL2_le_of_ae_abs_sub_le
    {f : ℝ → ℝ} (hf : MemLp f 2 normalizedIntervalMeasure)
    {p : Polynomial ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂normalizedIntervalMeasure,
      |f x - sourcePolynomialTest p x| ≤ C) :
    ‖hf.toLp f - sourcePolynomialTestL2 p‖ ≤ C := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  let hp : MemLp (sourcePolynomialTest p) 2 normalizedIntervalMeasure :=
    sourcePolynomialTest_memLpTwo p
  change ‖hf.toLp f - hp.toLp (sourcePolynomialTest p)‖ ≤ C
  rw [← MemLp.toLp_sub hf hp]
  refine (Lp.norm_le_of_ae_bound hC ?_).trans_eq ?_
  · filter_upwards [(hf.sub hp).coeFn_toLp, hbound] with x hLp hbound
    rw [hLp]
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hbound
  · have hmass : measureUnivNNReal normalizedIntervalMeasure = 1 := by
      change (normalizedIntervalMeasure Set.univ).toNNReal = 1
      rw [normalizedIntervalMeasure_univ]
      norm_num
    simp [hmass]

/-- The everywhere form of the pointwise-to-`L²` polynomial error transfer. -/
theorem norm_sub_sourcePolynomialTestL2_le_of_abs_sub_le
    {f : ℝ → ℝ} (hf : MemLp f 2 normalizedIntervalMeasure)
    {p : Polynomial ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, |f x - sourcePolynomialTest p x| ≤ C) :
    ‖hf.toLp f - sourcePolynomialTestL2 p‖ ≤ C :=
  norm_sub_sourcePolynomialTestL2_le_of_ae_abs_sub_le hf hC
    (Filter.Eventually.of_forall hbound)

end

end MMNNTrain
