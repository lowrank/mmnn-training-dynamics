import MMNNTrain.Initialization.Trajectory.InitializationTA1SpatialEnvelopeSchedule

/-!
# Spatial motion tolerance for the paper-horizon capture lemma

The selected TA1 kernel-motion estimate is bounded by the minimum of the
regularity-ball allowance `mu / 8` and the tolerance that absorbs the ceiling
in `paperHorizon`.  Taking that minimum as the spatial `delta` supplies both
capture hypotheses at once: the kernel-motion fit and the finite-prefix drift
budget.  The latter is obtained from the existing exact paper-horizon ceiling
lemma, with no alteration of its constants.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The scheduled TA1 kernel-motion estimate yields a spatial `delta` that
simultaneously fits the regularity-ball cap and the exact finite-horizon drift
budget used by `postEntry_captureBy_paperHorizon_of_readableShell`.
-/
theorem eventually_selectedTA1KernelMotionEnvelope_captureBudgets
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdeltaExp : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let Q := selectedQExponent zeta Keff deltaExp
      let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
      let Kanc := selectedAnchorExponent lambda
      let R := selectedRankExponent Kanc Q lambda zeta deltaExp
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let epsilon := logarithmicTailTolerance n zeta
      let mu := ell ^ (-(Q + lambda))
      ∀ E, epsilon < E → E ≤ energyCap →
        ∀ etaInfinity, 0 < etaInfinity →
          etaInfinity * ((n : ℝ) * mu) ≤ 1 / 4 →
            let decayTolerance := mu * Real.sqrt epsilon /
              (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon))
            let delta := min (mu / 8) decayTolerance
            0 ≤ delta ∧
              delta ≤ mu / 8 ∧
              delta ≤ decayTolerance ∧
              4 * ((n : ℝ) * delta) *
                (paperHorizon E epsilon (etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
                  etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt epsilon / 32 ∧
              scheduledTA1KernelMotionEnvelope target n r Dfield
                (etaKick n r (ell ^ lambda))
                (paperStoppedRadius E epsilon ((n : ℝ) * mu)) ≤ delta := by
  have hfits := eventually_selectedTA1KernelMotionEnvelope_fits_decayTolerance
    target hzeta hKeff hKtgt hKsh hdeltaExp hDfield henergyCap htarget
  filter_upwards [hfits, eventually_gt_atTop (1 : ℕ)] with n hfits hn
  dsimp only at hfits ⊢
  let Q := selectedQExponent zeta Keff deltaExp
  let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
  let Kanc := selectedAnchorExponent lambda
  let R := selectedRankExponent Kanc Q lambda zeta deltaExp
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let epsilon := logarithmicTailTolerance n zeta
  let mu := ell ^ (-(Q + lambda))
  have hell : 0 < ell := by
    dsimp [ell]
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    exact logarithmicTailTolerance_pos hn zeta
  have hmu : 0 < mu := by
    dsimp [mu]
    exact Real.rpow_pos_of_pos hell _
  intro E hE hEcap etaInfinity hetaInfinity hsmall
  let decayTolerance := mu * Real.sqrt epsilon /
    (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon))
  let delta := min (mu / 8) decayTolerance
  have hratio : 1 < 2 * E / epsilon := by
    apply (lt_div_iff₀ hepsilon).2
    nlinarith
  have hlog : 0 < Real.log (2 * E / epsilon) := Real.log_pos hratio
  have hEpos : 0 < E := lt_trans hepsilon hE
  have hdecayTolerance : 0 < decayTolerance := by
    dsimp [decayTolerance]
    positivity
  have hdelta : 0 ≤ delta := by
    dsimp [delta]
    exact le_min (by positivity) hdecayTolerance.le
  have hdeltaCap : delta ≤ mu / 8 := by
    dsimp [delta]
    exact min_le_left _ _
  have hdeltaTest : delta ≤ decayTolerance := by
    dsimp [delta]
    exact min_le_right _ _
  have hmotion := hfits E hE.le hEcap
  have hmoveBudget : scheduledTA1KernelMotionEnvelope target n r Dfield
      (etaKick n r (ell ^ lambda))
      (paperStoppedRadius E epsilon ((n : ℝ) * mu)) ≤ delta := by
    simpa only [delta, decayTolerance] using hmotion
  have hdriftBudget := readableShell_driftBudget_of_selectedKernelMotionTest
    (hn := by omega) (hmu := hmu) (heps := hepsilon) (hthreshold := hE)
    (heta := hetaInfinity) (hsmall := hsmall) hdelta hdeltaTest
  exact ⟨hdelta, hdeltaCap, hdeltaTest, hdriftBudget, hmoveBudget⟩

end

end MMNNTrain
