import MMNNTrain.InitializationLogarithmicRankSourceFiveData
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandExplicitMargin

/-!
The source five-row population data at logarithmic rank has a canonical
relative-band calibration.  This chooses the covariance entry tolerance and
the conditional Gaussian small-ball scale in the exact form consumed by the
direct-Taylor H10 high-shell ledger.

It is only a source-side scalar calibration: it does not estimate the
residual-shell probability, the target-reference determinant, or the H10
analytic Cauchy event.
-/

namespace MMNNTrain

open Filter

noncomputable section

/-- The canonical source entry tolerance leaves the exact determinant-derived
quadratic margin used by the five-row shell. -/
theorem directTaylorH10SourceShell_margin_eq
    {n : ℕ} {d : ℝ} (hn : n ≠ 0) :
    relativeBandReferenceQuadraticMargin n ((n : ℝ) ^ 5 * d) / 2 -
        5 * ((n : ℝ) * d / 12500) =
      (n : ℝ) * d / 2500 := by
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  unfold relativeBandReferenceQuadraticMargin
  field_simp [hnReal.ne']
  ring

/-- After normalizing by `n^5`, the canonical source small-ball threshold is
independent of the width. -/
theorem directTaylorH10SourceShell_smallBallThreshold_eq
    {n : ℕ} {d : ℝ} (hn : n ≠ 0) :
    ((relativeBandReferenceQuadraticMargin n ((n : ℝ) ^ 5 * d) / 2 -
        5 * ((n : ℝ) * d / 12500)) ^ 5 / (n : ℝ) ^ 5) / 1875 =
      (d / 2500) ^ 5 / 1875 := by
  rw [directTaylorH10SourceShell_margin_eq hn]
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  field_simp [hnReal.ne']
  ring

/-- The cofinal source determinant floor has a fixed Gaussian small-ball
scale.  At width `n`, the determinant-derived quadratic margin is linear in
`n`; choosing the entry tolerance to be one tenth of that margin leaves the
literal threshold `(n * d / 2500)^5 / n^5`. -/
theorem exists_pos_eventually_sourceFiveRelativeBandCalibration_logarithmicRank
    {R : ℝ} (hR : 0 < R) :
    ∃ d delta rho sigma : ℝ, 0 < d ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧ 0 < sigma ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let sourceDetFloor := (n : ℝ) ^ 5 * d
        let rowEpsilon := (n : ℝ) * d / 12500
        sourceDetFloor ≤
            (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det ∧
          2 / (9 * (r : ℝ) + 2) ≤ delta ∧
          0 ≤ 9 * rho * (n : ℝ) ∧
          (∀ i j : Fin 5, (n : ℝ) * 4 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
                n delta (9 * rho * (n : ℝ)) <
              relativeBandReferenceEntryRadius n sourceDetFloor) ∧
          0 ≤ rowEpsilon ∧
          0 ≤ relativeBandReferenceQuadraticMargin n sourceDetFloor / 2 -
            5 * rowEpsilon ∧
          sigma ^ 2 ≤
            ((relativeBandReferenceQuadraticMargin n sourceDetFloor / 2 -
              5 * rowEpsilon) ^ 5 / (n : ℝ) ^ 5) / 1875 := by
  obtain ⟨d, delta, rho, hd, hdelta, hdelta_lt_one, hrho, hdata⟩ :=
    exists_sourceFiveRelativeBandData_logarithmicRank hR
  let q : ℝ := (d / 2500) ^ 5 / 1875
  have hq : 0 < q := by
    dsimp only [q]
    positivity
  let sigma : ℝ := Real.sqrt q / 2
  have hsigma : 0 < sigma := by
    dsimp only [sigma]
    positivity
  refine ⟨d, delta, rho, sigma, hd, hdelta, hdelta_lt_one, hrho, hsigma, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hdata] with n hn hdata
  let r := logarithmicHiddenRank R n
  let sourceDetFloor : ℝ := (n : ℝ) ^ 5 * d
  let rowEpsilon : ℝ := (n : ℝ) * d / 12500
  have hnNe : n ≠ 0 := Nat.ne_of_gt hn
  have hentryRadius : 0 < relativeBandReferenceEntryRadius n sourceDetFloor := by
    unfold relativeBandReferenceEntryRadius relativeBandReferenceQuadraticMargin
    positivity
  have hrowEpsilon : 0 ≤ rowEpsilon := by
    dsimp only [rowEpsilon]
    positivity
  have hmargin_eq :
      relativeBandReferenceQuadraticMargin n sourceDetFloor / 2 - 5 * rowEpsilon =
        (n : ℝ) * d / 2500 := by
    simpa only [sourceDetFloor, rowEpsilon] using
      directTaylorH10SourceShell_margin_eq hnNe
  have hmargin : 0 ≤ relativeBandReferenceQuadraticMargin n sourceDetFloor / 2 -
      5 * rowEpsilon := by
    rw [hmargin_eq]
    positivity
  have hsmallBall_eq :
      ((relativeBandReferenceQuadraticMargin n sourceDetFloor / 2 -
          5 * rowEpsilon) ^ 5 / (n : ℝ) ^ 5) / 1875 = q := by
    simpa only [sourceDetFloor, rowEpsilon, q] using
      directTaylorH10SourceShell_smallBallThreshold_eq hnNe
  have hsigma_sq : sigma ^ 2 ≤ q := by
    dsimp only [sigma]
    rw [div_pow, Real.sq_sqrt hq.le]
    nlinarith [hq.le]
  refine ⟨?_, ?_, ?_, ?_, hrowEpsilon, hmargin, ?_⟩
  · simpa only [r, sourceDetFloor] using hdata.1
  · simpa only [r] using hdata.2.1
  · positivity
  · intro i j
    have hslack := hdata.2.2
    exact hslack.trans_le (le_of_lt (half_lt_self hentryRadius))
  · rw [hsmallBall_eq]
    exact hsigma_sq

end

end MMNNTrain
