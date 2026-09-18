import MMNNTrain.InitializationLogarithmicRankSourceFiveExplicitTail
import MMNNTrain.InitializationLogarithmicRankSourceFiveRelativeBandCalibration

/-!
The direct-Taylor high residual shell needs one source five-row determinant
tail together with the matching conditional Gaussian small-ball scale.  This
module makes those source-side choices simultaneous at the manuscript
logarithmic hidden rank.

It does not bound the residual-shell event itself: that event also contains a
continuous five-dimensional Gaussian small ball and full-entry charges.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The literal source-side parameters consumed by the direct-Taylor H10
high-shell probability ledger at one width. -/
def directTaylorH10SourceShellCalibrationData
    (R D d delta rho sigma : ℝ) (n : ℕ) : Prop :=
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
    0 ≤ relativeBandReferenceQuadraticMargin n sourceDetFloor / 2 - 5 * rowEpsilon ∧
    sigma ^ 2 ≤
      ((relativeBandReferenceQuadraticMargin n sourceDetFloor / 2 -
        5 * rowEpsilon) ^ 5 / (n : ℝ) ^ 5) / 1875 ∧
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)).real
      (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
        ((d / 2500) ^ 5))ᶜ < logarithmicTailTolerance n D

/-- At logarithmic rank, one normalized source floor supplies every scalar
input on the source side of the direct-Taylor high-shell ledger.  In
particular, the row determinant tail and the Gaussian small-ball scale use
the same width-independent threshold `(d / 2500)^5`. -/
theorem exists_pos_eventually_directTaylorH10SourceShellCalibration_logarithmicRank
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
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
              5 * rowEpsilon) ^ 5 / (n : ℝ) ^ 5) / 1875 ∧
          ((initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).map
              (nonAmplitudeEnvironmentTuple n r)).real
            (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
              ((d / 2500) ^ 5))ᶜ < logarithmicTailTolerance n D := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  obtain ⟨d, delta, rho, hd, hdelta, hdelta_lt_one, hrho, hdata⟩ :=
    exists_sourceFiveRelativeBandData_logarithmicRank hRpos
  let q : ℝ := (d / 2500) ^ 5 / 1875
  have hq : 0 < q := by
    dsimp only [q]
    positivity
  let sigma : ℝ := Real.sqrt q / 2
  have hsigma : 0 < sigma := by
    dsimp only [sigma]
    positivity
  have hmesh := eventually_sourceFiveRelativeBandExplicitMeshData_logarithmicRank_of_data
    hRpos hd hdata
  have hrate := eventually_sourceFiveRelativeBandExplicitWidthCutoffCharge_lt
    hR hd hdelta hdelta_lt_one hrho hD
  have hrank : ∀ᶠ n : ℕ in atTop, 1 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1)
  refine ⟨d, delta, rho, sigma, hd, hdelta, hdelta_lt_one, hrho, hsigma, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hrank, hdata, hmesh, hrate]
    with n hn hrank hdata hmesh hrate
  let r := logarithmicHiddenRank R n
  let sourceDetFloor : ℝ := (n : ℝ) ^ 5 * d
  let rowEpsilon : ℝ := (n : ℝ) * d / 12500
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n r (n : ℝ) (d / 100000)
  have hnNe : n ≠ 0 := Nat.ne_of_gt hn
  have hrPos : 0 < r := by
    dsimp only [r]
    exact lt_of_lt_of_le Nat.zero_lt_one hrank
  have hN : 0 < N := by
    dsimp only [N, r]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      n (logarithmicHiddenRank R n) (n : ℝ) (d / 100000)
  have hentryRadius : 0 < relativeBandReferenceEntryRadius n sourceDetFloor := by
    unfold relativeBandReferenceEntryRadius relativeBandReferenceQuadraticMargin
    dsimp only [sourceDetFloor]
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
  have hsource := sourceTrigonometricFiveRowGramDetEvent_compl_measureReal_le_explicitWidthCutoff
    (n := n) (r := r) (N := N) (d := d) (delta := delta) (eta := 9 * rho * (n : ℝ))
    hnNe hrPos hN hd hmesh.1 hdelta hdelta_lt_one hmesh.2.1 (by positivity) (by
      intro i j
      exact hmesh.2.2)
  have hsource' :
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r)
          ((d / 2500) ^ 5))ᶜ ≤
        50 * Real.exp (-((n : ℝ) * d / 12500) ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n r delta (9 * rho * (n : ℝ)) +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2))) := by
    simpa only [N] using hsource
  refine ⟨?_, ?_, ?_, ?_, hrowEpsilon, hmargin, ?_, hsource'.trans_lt hrate⟩
  · simpa only [r, sourceDetFloor] using hdata.1
  · simpa only [r] using hdata.2.1
  · positivity
  · intro i j
    exact hdata.2.2.trans_le (le_of_lt (half_lt_self hentryRadius))
  · rw [hsmallBall_eq]
    exact hsigma_sq

end RealTrigPolynomial

end

end MMNNTrain
