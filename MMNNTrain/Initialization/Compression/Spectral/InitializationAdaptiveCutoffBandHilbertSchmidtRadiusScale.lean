import MMNNTrain.Initialization.Compression.Spectral.InitializationRenewalCutoffCanonicalCauchyExposureScale

/-!
# Scalar rate for the adaptive cutoff-band Hilbert--Schmidt radius

The Cauchy-plus-cutoff exposure has a tenth-power width decay. This lemma
isolates the remaining row, square-root rank, kick, residual, and strict-high
factors in the Hilbert--Schmidt radius and tracks their exponent budget.
-/

namespace MMNNTrain

noncomputable section

/-- Five fortieth-power caps leave a square-root fortieth-power saving in the
Hilbert--Schmidt radius, provided the exposure is at most `2 / x⁴`. -/
theorem adaptiveCutoffBandHilbertSchmidtRadius_le_subpower
    (r : ℕ) (expansion L D H exposure x : ℝ)
    (hx : 5 ≤ x) (hr : (r : ℝ) ≤ x)
    (hexpansion : |expansion| ≤ x)
    (hLcap : L ≤ x)
    (hD : 0 ≤ D) (hDcap : D ≤ 2 * x)
    (hH : 0 ≤ H) (hHcap : H ≤ x)
    (hE : 0 ≤ exposure) (hEcap : exposure ≤ 2 / x ^ 4) :
    L * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * exposure * (D + 2 * H + exposure))) ≤
        20 * Real.sqrt x / x := by
  have hxpos : 0 < x := by linarith
  have hxone : 1 ≤ x := by linarith
  have hxpow : 1 ≤ x ^ 4 := by
    simpa using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hxone 4)
  have hfrac : 2 / x ^ 4 ≤ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < x ^ 4)).mpr
    nlinarith
  have hEx : exposure ≤ x := by linarith
  have hbracket : D + 2 * H + exposure ≤ 5 * x := by linarith
  have hbracket0 : 0 ≤ D + 2 * H + exposure := by positivity
  have hsqrt : Real.sqrt (r : ℝ) ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt hr
  have hmajor : L * (Real.sqrt (r : ℝ) * |expansion| *
      (2 * exposure * (D + 2 * H + exposure))) ≤
      x * (Real.sqrt x * x * (2 * (2 / x ^ 4) * (5 * x))) := by
    gcongr
  calc
    L * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * exposure * (D + 2 * H + exposure))) ≤
      x * (Real.sqrt x * x * (2 * (2 / x ^ 4) * (5 * x))) := hmajor
    _ = 20 * Real.sqrt x / x := by
      field_simp
      ring

#print axioms adaptiveCutoffBandHilbertSchmidtRadius_le_subpower

end

end MMNNTrain
