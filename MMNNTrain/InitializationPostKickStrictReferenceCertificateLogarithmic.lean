import MMNNTrain.InitializationPostKickStrictReferenceCertificateSharedQuantile

/-!
One logarithmic choice for every remaining finite strict-reference tail budget.

The choice is intentionally scalar: it does not claim the target-aligned
reference margin or the stopped-dynamics closure required by the theorem.
-/

namespace MMNNTrain

noncomputable section

/-- At a width with `log n > 1`, the named inverse-logarithmic tolerances give
the shared-quantile, zero-cutoff strict-reference certificate. -/
noncomputable def generalDelta_logarithmic_strictReferenceCertificate_zeroCutoff
    (target : RealTrigPolynomial) (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {D zeta meshD scaleA mu expansion : ℝ}
    (hD : 0 ≤ D) (hmeshD : 0 < meshD)
    (hscaleExponent : -zeta ≤ scaleA)
    (hlog : 1 < Real.log (n : ℝ)) (hmu : 0 < mu) := by
  let L : ℝ := Real.log (n : ℝ)
  have hLpos : 0 < L := zero_lt_one.trans (by simpa only [L] using hlog)
  have htailPos : 0 < logarithmicTailTolerance n D := by
    unfold logarithmicTailTolerance
    exact Real.rpow_pos_of_pos hLpos _
  have htailOne : logarithmicTailTolerance n D ≤ 1 := by
    unfold logarithmicTailTolerance
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by simpa only [L] using hlog.le) (neg_nonpos.mpr hD)
  have hcountNat : 1 ≤ fullEntryGaussianCoordinateCount n r := by
    unfold fullEntryGaussianCoordinateCount
    omega
  have hcount : (1 : ℝ) ≤ fullEntryGaussianCoordinateCount n r := by
    exact_mod_cast hcountNat
  have hentryBudget : logarithmicTailTolerance n D ≤
      2 * (fullEntryGaussianCoordinateCount n r : ℝ) := by
    calc
      logarithmicTailTolerance n D ≤ 1 := htailOne
      _ ≤ 2 * (fullEntryGaussianCoordinateCount n r : ℝ) := by nlinarith
  have htolPos : 0 < logarithmicTailTolerance n zeta := by
    unfold logarithmicTailTolerance
    exact Real.rpow_pos_of_pos hLpos _
  have hscale : logarithmicTailTolerance n zeta ≤ L ^ scaleA := by
    unfold logarithmicTailTolerance
    exact Real.rpow_le_rpow_of_exponent_le hLpos.le hscaleExponent
  exact generalDelta_logDegree_strictReferenceCertificate_sharedQuantile_zeroCutoff
    (entryδ := logarithmicTailTolerance n D) (δ := logarithmicTailTolerance n D)
    (tolerance := logarithmicTailTolerance n zeta) target n r hn hr
    htailPos hentryBudget htailPos htailOne hmeshD htolPos hD hD hlog hmu
    (by simpa only [L] using hscale)

end

end MMNNTrain
