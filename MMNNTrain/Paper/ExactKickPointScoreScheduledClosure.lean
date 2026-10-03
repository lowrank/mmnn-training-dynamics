import MMNNTrain.Initialization.Fields.Score.InitializationActualPointScoreScheduledSharedEnergyBand
import MMNNTrain.Paper.ExactKickPointScoreH10GridPromotion
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMixedNetAmplitudeCorrectionScale
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetNonneg
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridCosineRate
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.Initialization.Schedules.InitializationLogarithmicRankMeshCardinality
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordActualScoreTail
import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickFineGridLogarithmicSchedule
import MMNNTrain.Initialization.Fields.Score.InitializationInitialCurveEnvelopeRenewalSchedule
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickPointScoreSeparation
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickNormalizedTargetSharpEntry
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickSharpEntryEnergyAssembly
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceMapErrorSchedule
import MMNNTrain.Initialization.Trajectory.InitializationActualRenewalStrictHighRadiusSchedule
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickAdaptiveLowFilterFieldBridge
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceConditionSourceBounds
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidateHilbertSchmidtBound
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickAnalyticCurveNetSafeCoreCanonicalGaussianHeadline

/-!
# Scheduled literal point-score lower tail for the kick/entry chain

This downstream paper module joins the scheduled shared-energy band to the
existing one-dimensional H10 promotion.  The dependencies point toward the
older exact-kick owner, so keeping this final splice downstream avoids an
import cycle.  It also feeds that scheduled point-score failure into the

/-!
## Mathematical correspondence

Role: Paper-specific grid or probability-ledger proof step.
Mathematical content: Combines the shared-energy and point-grid charges and supplies actual
first-update correction and loss estimates.
Lean entry:
`eventually_measureReal_actualFirstUpdateCorrection_bad_le_logTail_of_largeKickExponent`.
Manuscript references (secondary): `lem: exact kick lower`, `prop: entry package`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/
existing residual-cap/mixed-net entry ledger.  This does not close the full
entry package or stopped trajectory.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The scheduled common-section band feeds the existing H10 promotion and
gives an explicit eventual failure bound for the literal interval point-score
event.  The determinant, energy-band, H10, and normal-response charges remain
visible in the bound. -/
theorem
    exists_eventually_measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_scheduledSharedEnergyBand
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∃ d delta rho : ℝ, ∃ sourceN : ℕ,
      0 < d ∧ 0 < sourceN ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let Kkick := D / 3 + 3 / 8
        let KH10 := D / 3 + 3 / 4
        let u := logarithmicTailTolerance n Kkick / 40
        let q := logarithmicTailTolerance n (D + 5)
        let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
        let μ : Measure (InitializationCoordinate n r → ℝ) :=
          initializationProbabilitySpace n r
        μ.real (initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2))ᶜ ≤
          (100 * (D + 25) * q + 2 * ((n : ℝ) ^ (D + 5))⁻¹ + q) +
            (ENNReal.ofReal (2 * q) +
              initializationActualPointScoreH10SharedBandFailureCharge
                (R := R) (D := D) target d delta rho sourceN n +
              ∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal := by
  obtain ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho,
      hshared⟩ :=
    exists_eventually_initializationActualPointScoreH10SharedBandFailureBudget
      hR hD target htarget
  let bandCeiling : ℕ → ℝ := fun n ↦
    4 * standardizedAmplitudeEnergyShellLogThreshold n ^ 2 *
      (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n (D + 2)) + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n D) ^ 2
  let bandCharge : ℕ → ℝ≥0∞ := fun n ↦
    initializationActualPointScoreH10SharedBandFailureCharge
      (R := R) (D := D) target d delta rho sourceN n
  have hband : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      μ (((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r (r / 4) z).fst)) ⁻¹'
        initializationActualPointScoreCommonSectionEnergyBandEvent
          (n := n) (r := r) (m := N + 1) (M := r / 4) target
          (exactKickPointScoreUniformSourceGrid N) (500 * u ^ 2)
          (bandCeiling n))ᶜ) ≤ bandCharge n := by
    simpa only [bandCeiling, bandCharge] using hshared
  have hbandFinite : ∀ᶠ n : ℕ in atTop, bandCharge n ≠ ⊤ := by
    refine Filter.Eventually.of_forall ?_
    intro n
    exact initializationActualPointScoreH10SharedBandFailureCharge_ne_top
      (R := R) (D := D) target d delta rho sourceN n
  refine ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho, ?_⟩
  simpa only [bandCeiling, bandCharge] using
    (eventually_measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_exactKickH10SharedBandCharge
      hR hD target htarget bandCeiling bandCharge hband hbandFinite)

#print axioms
  exists_eventually_measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_scheduledSharedEnergyBand

/-- Feed the scheduled literal point-score tail into the existing mixed-net
entry probability ledger.  Only the residual-cap and analytic-net parameters
are left as inputs; the point-score failure is no longer a separate premise.
-/
theorem
    exists_eventually_measureReal_residualCap_inter_mixedNetScore_compl_le_of_scheduledSharedEnergyBand
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1)
    (curveDegree curveMesh curveSourceCount : ℕ → ℕ)
    (B A W H step epsilon expansion residualCap residualFailure : ℕ → ℝ)
    (hparameters : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ logarithmicHiddenRank R n ≠ 0 ∧ 0 < curveSourceCount n ∧
        0 ≤ B n ∧ 0 ≤ A n ∧ 0 ≤ W n ∧ 0 ≤ H n ∧ 0 ≤ epsilon n)
    (hresidual : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      μ.real (initializationExactResidualL2CapEvent n r target (residualCap n))ᶜ ≤
        residualFailure n) :
    ∃ d delta rho : ℝ, ∃ sourceN : ℕ,
      0 < d ∧ 0 < sourceN ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let Kkick := D / 3 + 3 / 8
        let u := logarithmicTailTolerance n Kkick / 40
        let q := u ^ 2
        let qtail := logarithmicTailTolerance n (D + 5)
        let scoreN := Nat.ceil (6 * (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4) / u)
        let μ : Measure (InitializationCoordinate n r → ℝ) :=
          initializationProbabilitySpace n r
        μ.real
            (initializationExactResidualL2CapEvent n r target (residualCap n) ∩
              initializationPostKickMixedNetScoreGoodEvent target n r
                (curveDegree n) (curveMesh n) (curveSourceCount n)
                (B n) (A n) (W n) (H n) (step n) (epsilon n) (expansion n) q)ᶜ ≤
          residualFailure n +
            (fullEntryGaussianFailureBudget n r (B n) (A n) (W n) (H n) +
              postKickMixedAnalyticCurveNetFailureBudget n r (curveDegree n)
                (curveMesh n) (curveSourceCount n) (epsilon n) +
              ((100 * (D + 25) * qtail +
                  2 * ((n : ℝ) ^ (D + 5))⁻¹ + qtail) +
                (ENNReal.ofReal (2 * qtail) +
                  initializationActualPointScoreH10SharedBandFailureCharge
                    (R := R) (D := D) target d delta rho sourceN n +
                  ∑ _j : Fin (scoreN + 1),
                    ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal)) := by
  obtain ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho,
      hscore⟩ :=
    exists_eventually_measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_scheduledSharedEnergyBand
      hR hD target htarget
  refine ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [hparameters, hresidual, hscore] with n hparameters hresidual hscore
  dsimp only at hparameters hresidual hscore ⊢
  rcases hparameters with
    ⟨hn2, hr, hN, hB, hA, hW, hH, hepsilon⟩
  let r := logarithmicHiddenRank R n
  let Kkick : ℝ := D / 3 + 3 / 8
  let u := logarithmicTailTolerance n Kkick / 40
  let q := u ^ 2
  let qtail := logarithmicTailTolerance n (D + 5)
  let scoreN := Nat.ceil (6 * (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4) / u)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hn : n ≠ 0 := by omega
  have hscore' : μ.real
      (initializationPostKickMixedPointScoreGoodEvent target n r q)ᶜ ≤
        (100 * (D + 25) * qtail +
            2 * ((n : ℝ) ^ (D + 5))⁻¹ + qtail) +
          (ENNReal.ofReal (2 * qtail) +
            initializationActualPointScoreH10SharedBandFailureCharge
              (R := R) (D := D) target d delta rho sourceN n +
            ∑ _j : Fin (scoreN + 1),
              ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal := by
    simpa only [μ, r, Kkick, u, q, qtail, scoreN] using hscore
  let scoreFailure :=
    (100 * (D + 25) * qtail +
        2 * ((n : ℝ) ^ (D + 5))⁻¹ + qtail) +
      (ENNReal.ofReal (2 * qtail) +
        initializationActualPointScoreH10SharedBandFailureCharge
          (R := R) (D := D) target d delta rho sourceN n +
        ∑ _j : Fin (scoreN + 1),
          ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal
  have hscore'' : μ.real
      (initializationPostKickMixedPointScoreGoodEvent target n r q)ᶜ ≤ scoreFailure := by
    simpa only [scoreFailure, add_assoc] using hscore'
  have hnetScore := measureReal_initializationPostKickMixedNetScoreGoodEvent_compl_le_explicit
    (target := target) (n := n) (r := r) (d := curveDegree n) (L := curveMesh n)
    (N := curveSourceCount n) hn hr hN (B := B n) (A := A n) (W := W n)
    (H := H n) (step := step n) (epsilon := epsilon n) (expansion := expansion n)
    (q := q) (scoreFailure := scoreFailure) hB hA hW hH hepsilon hscore''
  let residual := initializationExactResidualL2CapEvent n r target (residualCap n)
  let mixed := initializationPostKickMixedNetScoreGoodEvent target n r
    (curveDegree n) (curveMesh n) (curveSourceCount n)
    (B n) (A n) (W n) (H n) (step n) (epsilon n) (expansion n) q
  have hcombined : μ.real (residual ∩ mixed)ᶜ ≤
      residualFailure n +
        (fullEntryGaussianFailureBudget n r (B n) (A n) (W n) (H n) +
          postKickMixedAnalyticCurveNetFailureBudget n r (curveDegree n)
            (curveMesh n) (curveSourceCount n) (epsilon n) + scoreFailure) := by
    rw [compl_inter]
    calc
      μ.real (residualᶜ ∪ mixedᶜ) ≤ μ.real residualᶜ + μ.real mixedᶜ :=
        measureReal_union_le _ _
      _ ≤ residualFailure n +
          (fullEntryGaussianFailureBudget n r (B n) (A n) (W n) (H n) +
            postKickMixedAnalyticCurveNetFailureBudget n r (curveDegree n)
              (curveMesh n) (curveSourceCount n) (epsilon n) + scoreFailure) := by
        exact add_le_add hresidual hnetScore
  simpa only [μ, r, q, residual, mixed, scoreFailure, add_assoc] using hcombined

#print axioms
  exists_eventually_measureReal_residualCap_inter_mixedNetScore_compl_le_of_scheduledSharedEnergyBand

/-- Instantiate the score/residual/net splice at the paper's logarithmic-rank
and polynomial-net schedules.  Only the shared-band score charge and the
standard full-entry/net/residual tails remain visible in the resulting ledger.
-/
theorem
    exists_eventually_measureReal_paperScheduledEntryIntersection_compl_le_of_pointScore
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    {R D lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (K M N₀ Dnet : ℕ) :
    ∃ d delta rho : ℝ, ∃ sourceN : ℕ,
      0 < d ∧ 0 < sourceN ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let Dtail := D + 5
        let δ := logarithmicTailTolerance n Dtail
        let B := fullEntryGaussianTrainableThreshold n r δ
        let W := fullEntryGaussianOuterThreshold n r δ
        let degree := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
        let mesh := analyticCurveNetPolynomialGridParameter (K + M + 2) n
        let sourceCount := n ^ 25 - 1
        let epsilon := postKickMixedRenewalHoeffdingAccuracy n
        let expansion := (Real.log (n : ℝ)) ^ lambda
        let step := postKickMixedAnalyticCurveCanonicalStep
          target n r mesh B B W B expansion
        let residualCap := B + ‖target.evalL2‖ +
          Real.sqrt (2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2)
        let Kkick := Dtail / 3 + 3 / 8
        let u := logarithmicTailTolerance n Kkick / 40
        let q := u ^ 2
        let qtail := logarithmicTailTolerance n (Dtail + 5)
        let scoreN := Nat.ceil
          (6 * (Real.log (n : ℝ)) ^ (Dtail / 3 + 3 / 4) / u)
        let μ : Measure (InitializationCoordinate n r → ℝ) :=
          initializationProbabilitySpace n r
        μ.real
            (initializationExactResidualL2CapEvent n r target residualCap ∩
              initializationPostKickMixedNetScoreGoodEvent target n r
                degree mesh sourceCount B B W B step epsilon expansion q)ᶜ ≤
          (fullEntryGaussianFailureBudget n r B B W B +
            Real.exp (-((2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2) / 2) +
              1 / 3)) +
            (fullEntryGaussianFailureBudget n r B B W B +
              postKickMixedAnalyticCurveNetFailureBudget n r degree mesh sourceCount epsilon +
              ((100 * (Dtail + 25) * qtail +
                  2 * ((n : ℝ) ^ (Dtail + 5))⁻¹ + qtail) +
                (ENNReal.ofReal (2 * qtail) +
                  initializationActualPointScoreH10SharedBandFailureCharge
                    (R := R) (D := Dtail) target d delta rho sourceN n +
                  ∑ _j : Fin (scoreN + 1),
                    ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal)) := by
  let Dtail : ℝ := D + 5
  let rank : ℕ → ℕ := fun n ↦ logarithmicHiddenRank R n
  let δ : ℕ → ℝ := fun n ↦ logarithmicTailTolerance n Dtail
  let B : ℕ → ℝ := fun n ↦ fullEntryGaussianTrainableThreshold n (rank n) (δ n)
  let W : ℕ → ℝ := fun n ↦ fullEntryGaussianOuterThreshold n (rank n) (δ n)
  let degree : ℕ → ℕ := fun n ↦ analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let mesh : ℕ → ℕ := fun n ↦ analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let sourceCount : ℕ → ℕ := fun n ↦ n ^ 25 - 1
  let epsilon : ℕ → ℝ := fun n ↦ postKickMixedRenewalHoeffdingAccuracy n
  let expansion : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ)) ^ lambda
  let step : ℕ → ℝ := fun n ↦ postKickMixedAnalyticCurveCanonicalStep target n
    (rank n) (mesh n) (B n) (B n) (W n) (B n) (expansion n)
  let residualCap : ℕ → ℝ := fun n ↦ B n + ‖target.evalL2‖ +
    Real.sqrt (2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2)
  let residualFailure : ℕ → ℝ := fun n ↦
    fullEntryGaussianFailureBudget n (rank n) (B n) (B n) (W n) (B n) +
      Real.exp (-((2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2) / 2) + 1 / 3)
  have hRpos : 0 < R := by linarith
  have hDtail : 0 ≤ Dtail := by dsimp [Dtail]; linarith
  have hrank : ∀ᶠ n : ℕ in atTop, rank n ≠ 0 := by
    have h := (tendsto_logarithmicHiddenRank_atTop hRpos).eventually
      (eventually_ge_atTop (1 : ℕ))
    filter_upwards [h] with n hn
    dsimp [rank]
    omega
  have hparameters : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ rank n ≠ 0 ∧ 0 < sourceCount n ∧
        0 ≤ B n ∧ 0 ≤ B n ∧ 0 ≤ W n ∧ 0 ≤ B n ∧ 0 ≤ epsilon n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hrank] with n hn hr
    have hN : 0 < sourceCount n := by
      dsimp [sourceCount]
      have hpow : 1 < n ^ 25 := Nat.one_lt_pow (by omega) (by omega)
      omega
    have hB : 0 ≤ B n := by
      dsimp only [B, fullEntryGaussianTrainableThreshold]
      exact Real.sqrt_nonneg _
    have hW : 0 ≤ W n := by
      dsimp only [W, fullEntryGaussianOuterThreshold]
      exact Real.sqrt_nonneg _
    have hepsilon : 0 ≤ epsilon n := by
      dsimp [epsilon, postKickMixedRenewalHoeffdingAccuracy]
      positivity
    exact ⟨hn, hr, hN, hB, hB, hW, hB, hepsilon⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := by
    have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact h.eventually (eventually_ge_atTop 1)
  have hresidual : ∀ᶠ n : ℕ in atTop,
      let r := rank n
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      μ.real (initializationExactResidualL2CapEvent n r target (residualCap n))ᶜ ≤
        residualFailure n := by
    filter_upwards [eventually_gt_atTop (1 : ℕ), hparameters, hlog]
      with n hn hparams hlogn
    rcases hparams with ⟨_, hr, _, hB, _, hW, _, _⟩
    let r := rank n
    let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
    have hcap := measure_initializationExactResidualL2CapEvent_compl_le_logLogThreshold
      (r := r) (show 1 < n by omega) target (B n) (B n) (W n) (B n) Dtail hB hB hW hB
      hDtail (by simpa only [r, rank] using hlogn)
    have hbudgetNonneg := fullEntryGaussianFailureBudget_nonneg n r
      (B n) (B n) (W n) (B n)
    have hexpNonneg : 0 ≤ Real.exp
        (-((2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2) / 2) + 1 / 3) :=
      Real.exp_nonneg _
    have hfailureNonneg : 0 ≤ residualFailure n := by
      dsimp [residualFailure]
      exact add_nonneg hbudgetNonneg hexpNonneg
    have hcapReal : ENNReal.ofReal
        (μ.real (initializationExactResidualL2CapEvent n r target (residualCap n))ᶜ) ≤
          ENNReal.ofReal (residualFailure n) := by
      rw [MeasureTheory.ofReal_measureReal]
      simpa only [μ, r, residualCap, residualFailure, rank, B, W, δ,
        ENNReal.ofReal_add hbudgetNonneg hexpNonneg] using hcap
    have hresult :=
      (ENNReal.ofReal_le_ofReal_iff hfailureNonneg).mp hcapReal
    simpa only [μ, r, residualCap, residualFailure, rank] using hresult
  obtain ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho,
      hledger⟩ :=
    exists_eventually_measureReal_residualCap_inter_mixedNetScore_compl_le_of_scheduledSharedEnergyBand
      hR hDtail target htarget degree mesh sourceCount B B W B step epsilon expansion
      residualCap residualFailure hparameters hresidual
  refine ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho, ?_⟩
  simpa only [rank, Dtail, δ, B, W, degree, mesh, sourceCount, epsilon, expansion,
    step, residualCap] using hledger

#print axioms
  exists_eventually_measureReal_paperScheduledEntryIntersection_compl_le_of_pointScore

/-- The twenty-five weighted-sine Hoeffding terms over the H10 mesh are
negligible at every fixed inverse-logarithmic rate. -/
theorem eventually_exactKickPointScoreH10WeightedSineCharge_le
    {D a : ℝ} (hD : 0 ≤ D) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      (∑ _j : Fin (N + 1), ENNReal.ofReal
        (∑ _ij : Fin 5 × Fin 5,
          4 * Real.exp (-(2 * (a / 2)) ^ 2 /
            (2 * ∑ _k : Fin n,
              boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2))))) ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hexp := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    100 (a ^ 2 / 8) D 1 (by norm_num) (by positivity) hD
  have hgrid := eventually_exactKickPointScoreH10GridCardinality_le_width_tenth hD
  filter_upwards [hexp, hgrid, eventually_gt_atTop 1] with n hexp hgrid hn
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  let u := logarithmicTailTolerance n Kkick / 40
  let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hvar :
      (∑ _k : Fin n,
        boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)) =
        4 / (n : ℝ) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hnReal]
    ring
  have hexpArg :
      -(2 * (a / 2)) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)) =
        -(a ^ 2 / 8 * (n : ℝ)) := by
    rw [hvar]
    field_simp [ne_of_gt hnReal]
    ring
  have hgrid' : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hgridWidth : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
      simpa only [Kkick, KH10, u, N] using hgrid
    have hnOne : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
    have hpow : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) := by
      calc
        (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hnOne (by norm_num)
        _ = (n : ℝ) := by rw [Real.rpow_one]
    exact hgridWidth.trans hpow
  have hexp' :
      100 * ((n : ℝ) * Real.exp (-(a ^ 2 / 8 * (n : ℝ)))) <
        logarithmicTailTolerance n D := by
    have harg : -(a ^ 2 / 8) * (n : ℝ) = -(a ^ 2 / 8 * (n : ℝ)) := by ring
    simpa only [one_mul, pow_one, harg] using hexp
  have hinner :
      (∑ _ij : Fin 5 × Fin 5,
        4 * Real.exp (-(2 * (a / 2)) ^ 2 /
          (2 * ∑ _k : Fin n,
            boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) =
        100 * Real.exp (-(a ^ 2 / 8 * (n : ℝ))) := by
    rw [hexpArg]
    norm_num [Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum :
      (∑ _j : Fin (N + 1), ENNReal.ofReal
        (100 * Real.exp (-(a ^ 2 / 8 * (n : ℝ))))) =
        ENNReal.ofReal (((N + 1 : ℕ) : ℝ) *
          (100 * Real.exp (-(a ^ 2 / 8 * (n : ℝ))))) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_mul
      (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ))]
  dsimp only [Kkick, KH10, u, N]
  simp_rw [hinner]
  rw [hsum]
  apply ENNReal.ofReal_le_ofReal
  calc
    ((N + 1 : ℕ) : ℝ) *
        (100 * Real.exp (-(a ^ 2 / 8 * (n : ℝ)))) ≤
      (n : ℝ) * (100 * Real.exp (-(a ^ 2 / 8 * (n : ℝ)))) := by
        gcongr
    _ = 100 * ((n : ℝ) * Real.exp (-(a ^ 2 / 8 * (n : ℝ)))) := by ring
    _ ≤ logarithmicTailTolerance n D := hexp'.le

/-- The point-square, cosine, and weighted-sine width tails together fit
three inverse-log units at the paper's H10 point-score scale. -/
theorem eventually_exactKickPointScoreH10WidthCharges_le
    {D a : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (sourceN : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
          (2 * Real.exp (-((n : ℝ) * (a / 16)) ^ 2 /
            (2 * ∑ _j : Fin n, boundedIntervalSubgaussianVariance (-1) 1)))) +
        ENNReal.ofReal (20 / ((n : ℝ) * (a / 2) ^ 2)) +
        (∑ _j : Fin (N + 1), ENNReal.ofReal
          (∑ _ij : Fin 5 × Fin 5,
            4 * Real.exp (-(2 * (a / 2)) ^ 2 /
              (2 * ∑ _k : Fin n,
                boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2))))) ≤
        ENNReal.ofReal (3 * logarithmicTailTolerance n D) := by
  have hpointRate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    (2 * ((sourceN + 1 : ℕ) : ℝ) ^ 2) (a ^ 2 / 512) D 0
    (by positivity) (by positivity) hD
  have hcosRate := eventually_const_div_width_lt_logarithmicTailTolerance
    (80 / a ^ 2) D
  have hsineRate := eventually_exactKickPointScoreH10WeightedSineCharge_le hD ha
  filter_upwards [hpointRate, hcosRate, hsineRate, eventually_gt_atTop 1] with
      n hpointRate hcosRate hsineRate hn
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  let u := logarithmicTailTolerance n Kkick / 40
  let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hvarPoint :
      (∑ _j : Fin n, boundedIntervalSubgaussianVariance (-1) 1) = (n : ℝ) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
  have hpointExp :
      -((n : ℝ) * (a / 16)) ^ 2 /
          (2 * ∑ _j : Fin n, boundedIntervalSubgaussianVariance (-1) 1) =
        -(a ^ 2 / 512 * (n : ℝ)) := by
    rw [hvarPoint]
    field_simp [ne_of_gt hnReal]
    ring
  have hpointRate' :
      2 * (((sourceN + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(a ^ 2 / 512 * (n : ℝ)))) <
        logarithmicTailTolerance n D := by
    have harg : -(a ^ 2 / 512) * (n : ℝ) = -(a ^ 2 / 512 * (n : ℝ)) := by ring
    simpa only [pow_zero, mul_one, one_mul, mul_assoc, harg] using hpointRate
  have hpoint :
      ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
          (2 * Real.exp (-((n : ℝ) * (a / 16)) ^ 2 /
            (2 * ∑ _j : Fin n, boundedIntervalSubgaussianVariance (-1) 1)))) ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
    rw [hpointExp]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [hpointRate']
  have hcosRate' :
      20 / ((n : ℝ) * (a / 2) ^ 2) < logarithmicTailTolerance n D := by
    have hcosRate'' : (80 / a ^ 2) / (n : ℝ) < logarithmicTailTolerance n D :=
      hcosRate
    calc
      20 / ((n : ℝ) * (a / 2) ^ 2) = (80 / a ^ 2) / (n : ℝ) := by
        field_simp [ne_of_gt hnReal, ne_of_gt ha]
        ring
      _ < logarithmicTailTolerance n D := hcosRate''
  have hcos :
      ENNReal.ofReal (20 / ((n : ℝ) * (a / 2) ^ 2)) ≤
        ENNReal.ofReal (logarithmicTailTolerance n D) := by
    exact ENNReal.ofReal_le_ofReal hcosRate'.le
  have htol : 0 ≤ logarithmicTailTolerance n D :=
    (logarithmicTailTolerance_pos (by omega) D).le
  have hthree :
      ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal (logarithmicTailTolerance n D) =
      ENNReal.ofReal (3 * logarithmicTailTolerance n D) := by
    rw [← ENNReal.ofReal_add htol htol,
      ← ENNReal.ofReal_add (by positivity) htol]
    congr 1
    ring
  dsimp only [Kkick, KH10, u, N]
  dsimp only [Kkick, KH10, u, N] at hsineRate
  rw [← hthree]
  exact add_le_add (add_le_add hpoint hcos) hsineRate

/-- The shared full-entry quantile and compactified reference-mesh/row-energy
terms also admit a fixed inverse-logarithmic budget at the H10 score schedule.
-/
theorem eventually_exactKickPointScoreH10QuantileReferenceRowCharges_le
    {R D a delta rho : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (ha : 0 < a)
    (hdelta : 0 < delta) (hdeltaOne : delta < 1) (hrho : 0 < rho) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let referenceN :=
        initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
          n r (n : ℝ) a
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r
        (fullEntryGaussianTrainableThreshold n r q)
        (fullEntryGaussianTrainableThreshold n r q)
        (fullEntryGaussianOuterThreshold n r q)
        (fullEntryGaussianTrainableThreshold n r q) + q / 8) +
        ENNReal.ofReal
          ((((referenceN + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r delta (9 * rho * (n : ℝ))) +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2))) ≤
        ENNReal.ofReal (4 * logarithmicTailTolerance n D) := by
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (lt_of_lt_of_le (by norm_num) hR) (by linarith : 0 < D + 5)
  have href :=
    eventually_four_mul_logarithmicRankMesh_gridSquared_mul_relativeBandReferenceCharge_lt
      hR ha hdelta hdeltaOne hrho hD
  have hrank := eventually_logarithmicHiddenRank_succ_le_width R
  have hrowRate := eventually_natCast_pow_mul_exp_neg_mul_lt_logarithmicTailTolerance
    2 (3 / 2) D 2 (by norm_num) (by norm_num) hD
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := by
    have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact hlogAtTop.eventually (eventually_ge_atTop 1)
  filter_upwards [hfull, href, hrank, hrowRate, hlog, eventually_gt_atTop 1] with
      n hfull href hrank hrowRate hlog hn
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let referenceN :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      n r (n : ℝ) a
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hq : 0 < logarithmicTailTolerance n (D + 5) :=
    logarithmicTailTolerance_pos (by omega) (D + 5)
  have htol : 0 < logarithmicTailTolerance n D :=
    logarithmicTailTolerance_pos (by omega) D
  have hqle : q ≤ logarithmicTailTolerance n D := by
    dsimp only [q]
    exact logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
  have hfull' :
      fullEntryGaussianFailureBudget n r
        (fullEntryGaussianTrainableThreshold n r q)
        (fullEntryGaussianTrainableThreshold n r q)
        (fullEntryGaussianOuterThreshold n r q)
        (fullEntryGaussianTrainableThreshold n r q) ≤ q := by
    simpa only [r, q] using hfull
  have hfullq :
      fullEntryGaussianFailureBudget n r
        (fullEntryGaussianTrainableThreshold n r q)
        (fullEntryGaussianTrainableThreshold n r q)
        (fullEntryGaussianOuterThreshold n r q)
        (fullEntryGaussianTrainableThreshold n r q) + q / 8 ≤
        2 * logarithmicTailTolerance n D := by
    have hq8 : q / 8 ≤ logarithmicTailTolerance n D := by
      dsimp only [q]
      have hqnonneg : 0 ≤ logarithmicTailTolerance n (D + 5) := hq.le
      nlinarith
    calc
      _ ≤ q + logarithmicTailTolerance n D := add_le_add hfull' hq8
      _ ≤ 2 * logarithmicTailTolerance n D := by nlinarith [hqle]
  have href' :
      4 * (((referenceN + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta (9 * rho * (n : ℝ))) < logarithmicTailTolerance n D := by
    simpa only [r, referenceN] using href
  have hrowRank : (r : ℝ) ≤ (n : ℝ) := by
    have hle : r + 1 ≤ n := by simpa only [r] using hrank
    exact_mod_cast (Nat.le_of_succ_le hle)
  have hrowRate' :
      2 * ((n : ℝ) ^ 2 * Real.exp (-(3 / 2 : ℝ) * (n : ℝ))) <
        logarithmicTailTolerance n D := by
    have harg : -(3 * (n : ℝ) / 2) = -(3 / 2 : ℝ) * (n : ℝ) := by ring
    simpa only [harg, pow_two] using hrowRate
  have hrow :
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2)) ≤
        logarithmicTailTolerance n D := by
    have hexp : 0 ≤ Real.exp (-(3 * (n : ℝ) / 2)) := Real.exp_nonneg _
    have hmul : (r : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc
        (r : ℝ) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hrowRank (Nat.cast_nonneg n)
        _ = (n : ℝ) ^ 2 := by ring
    calc
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2)) =
          ((r : ℝ) * (n : ℝ)) * (2 * Real.exp (-(3 * (n : ℝ) / 2))) := by ring
      _ ≤ (n : ℝ) ^ 2 * (2 * Real.exp (-(3 * (n : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = 2 * ((n : ℝ) ^ 2 * Real.exp (-(3 / 2 : ℝ) * (n : ℝ))) := by
        have harg : -(3 * (n : ℝ) / 2) = -(3 / 2 : ℝ) * (n : ℝ) := by ring
        rw [harg]
        ring
      _ ≤ logarithmicTailTolerance n D := hrowRate'.le
  have hrefRow :
      (((referenceN + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta (9 * rho * (n : ℝ))) +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2)) ≤
        2 * logarithmicTailTolerance n D := by
    have htolNonneg : 0 ≤ logarithmicTailTolerance n D := htol.le
    nlinarith [href'.le, hrow]
  have hfirst :
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r
        (fullEntryGaussianTrainableThreshold n r q)
        (fullEntryGaussianTrainableThreshold n r q)
        (fullEntryGaussianOuterThreshold n r q)
        (fullEntryGaussianTrainableThreshold n r q) + q / 8) ≤
        ENNReal.ofReal (2 * logarithmicTailTolerance n D) := by
    exact ENNReal.ofReal_le_ofReal hfullq
  have hsecond :
      ENNReal.ofReal
          ((((referenceN + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r delta (9 * rho * (n : ℝ))) +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2))) ≤
        ENNReal.ofReal (2 * logarithmicTailTolerance n D) :=
    ENNReal.ofReal_le_ofReal hrefRow
  have hdouble :
      ENNReal.ofReal (2 * logarithmicTailTolerance n D) +
        ENNReal.ofReal (2 * logarithmicTailTolerance n D) =
      ENNReal.ofReal (4 * logarithmicTailTolerance n D) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  dsimp only [r, q, referenceN]
  rw [← hdouble]
  exact add_le_add hfirst hsecond

/-- The standardized-amplitude shell summand in the common-band ledger is
smaller than every fixed inverse-logarithmic budget. -/
theorem eventually_exactKickPointScoreH10AmplitudeCharge_le
    {D : ℝ} :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (∑ _k : Fin n,
        2 * Real.exp (-standardizedAmplitudeEnergyShellLogThreshold n ^ 2 /
          (2 * (1 / 3 : ℝ)))) ≤ ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hrate := eventually_const_div_width_lt_logarithmicTailTolerance 2 D
  filter_upwards [hrate, eventually_gt_atTop 1] with n hrate hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hcapSq : standardizedAmplitudeEnergyShellLogThreshold n ^ 2 =
      4 * Real.log (n : ℝ) := by
    exact Real.sq_sqrt (by positivity)
  have hexp :
      Real.exp (-standardizedAmplitudeEnergyShellLogThreshold n ^ 2 /
        (2 * (1 / 3 : ℝ))) = ((n : ℝ) ^ 6)⁻¹ := by
    rw [hcapSq]
    calc
      Real.exp (-(4 * Real.log (n : ℝ)) / (2 * (1 / 3 : ℝ))) =
          Real.exp (Real.log (n : ℝ) * (-(6 : ℝ))) := by congr 1; ring
      _ = (n : ℝ) ^ (-(6 : ℝ)) := (Real.rpow_def_of_pos hnReal _).symm
      _ = ((n : ℝ) ^ 6)⁻¹ := by
        rw [Real.rpow_neg hnReal.le]
        norm_num
  have hsum :
      (∑ _k : Fin n,
        2 * Real.exp (-standardizedAmplitudeEnergyShellLogThreshold n ^ 2 /
          (2 * (1 / 3 : ℝ)))) = 2 / (n : ℝ) ^ 5 := by
    rw [hexp, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hnReal]
  have hbound : 2 / (n : ℝ) ^ 5 ≤ 2 / (n : ℝ) := by
    have hnOne : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_lt hn)
    have hnPow : (n : ℝ) ≤ (n : ℝ) ^ 5 := by
      calc
        (n : ℝ) = (n : ℝ) ^ 1 := by ring
        _ ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ hnOne (by omega)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hnPow
  have htotal : 2 / (n : ℝ) ^ 5 < logarithmicTailTolerance n D :=
    hbound.trans_lt hrate
  rw [hsum]
  exact ENNReal.ofReal_le_ofReal htotal.le

/-- For the scheduled determinant and shell parameters, the complete
common-section failure ledger is bounded by thirteen inverse-log units. -/
theorem eventually_initializationActualPointScoreH10SharedBandFailureCharge_le_of_parameters
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (d delta rho : ℝ) (sourceN : ℕ) (hd : 0 < d) (_hsourceN : 0 < sourceN)
    (hdelta : 0 < delta) (hdeltaOne : delta < 1) (hrho : 0 < rho) :
    ∀ᶠ n : ℕ in atTop,
      initializationActualPointScoreH10SharedBandFailureCharge
        (R := R) (D := D) target d delta rho sourceN n ≤
          ENNReal.ofReal (13 * logarithmicTailTolerance n D) := by
  let a : ℝ := min 1 (d / 10000000000)
  have ha : 0 < a := by
    dsimp only [a]
    exact lt_min (by norm_num) (by positivity)
  have hwidth := eventually_exactKickPointScoreH10WidthCharges_le hD ha sourceN
  have hquantRef := eventually_exactKickPointScoreH10QuantileReferenceRowCharges_le
    hR hD ha hdelta hdeltaOne hrho
  have hgrid := eventually_exactKickPointScoreH10SharedBandGridLocalCharges_le
    (R := R) hD hd target
  have hamp := eventually_exactKickPointScoreH10AmplitudeCharge_le (D := D)
  filter_upwards [hwidth, hquantRef, hgrid, hamp, eventually_gt_atTop 1] with
      n hwidth hquantRef hgrid hamp hn
  let r := logarithmicHiddenRank R n
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  let uScore := logarithmicTailTolerance n Kkick / 40
  let u := uScore
  let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / uScore)
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let Benv := fullEntryGaussianTrainableThreshold n r
    (logarithmicTailTolerance n (D + 2))
  let envelopeRadius := (n : ℝ) ^ ((1 : ℝ) / 10)
  let biasCap := B + Benv
  let covarianceRadius := uScore ^ 2 /
    (100 * ((biasCap + target.coefficientSum) * 2 + envelopeRadius) ^ 2)
  let referenceN :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
      n r (n : ℝ) a
  let eta := 9 * rho * (n : ℝ)
  let marginSigma := Real.sqrt ((d / (2 * 3 ^ 5)) / 20 ^ 4)
  let sigma := marginSigma
  let bandScale := 100 * uScore
  let amplitudeCap := standardizedAmplitudeEnergyShellLogThreshold n
  let pointWidthCharge := ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
    (2 * Real.exp (-((n : ℝ) * (a / 16)) ^ 2 /
      (2 * ∑ _j : Fin n, boundedIntervalSubgaussianVariance (-1) 1))))
  let cosineWidthCharge := ENNReal.ofReal (20 / ((n : ℝ) * (a / 2) ^ 2))
  let sineWidthCharge := ∑ _j : Fin (N + 1), ENNReal.ofReal
    (∑ _ij : Fin 5 × Fin 5,
      4 * Real.exp (-(2 * (a / 2)) ^ 2 /
        (2 * ∑ _k : Fin n,
          boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2))))
  let widthCharge := pointWidthCharge + cosineWidthCharge + sineWidthCharge
  let quantileReferenceRowCharge :=
    ENNReal.ofReal (fullEntryGaussianFailureBudget n r
      (fullEntryGaussianTrainableThreshold n r q)
      (fullEntryGaussianTrainableThreshold n r q)
      (fullEntryGaussianOuterThreshold n r q)
      (fullEntryGaussianTrainableThreshold n r q) + q / 8) +
    ENNReal.ofReal
      ((((referenceN + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta) +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 2)))
  let marginCharge := initializationPointKernelScaledActualMarginRelativeBandFailureCharge
    n r sourceN referenceN (N + 1) B B W B delta eta (n : ℝ)
    (a / 16) (a / 2) (a / 2) q
  let gridLocalCharge := ∑ _j : Fin (N + 1),
    (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
      ENNReal.ofReal (((1 / 3 : ℝ) * 2 ^ 2) / envelopeRadius ^ 2) +
      (ENNReal.ofReal ((√(2 * Real.pi) * marginSigma)⁻¹) *
        ENNReal.ofReal (2 * bandScale)) ^ 5)
  let amplitudeResidualCharge :=
    ENNReal.ofReal (∑ _k : Fin n,
      2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
      (ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal (logarithmicTailTolerance n D))
  have hwidth' : widthCharge ≤ ENNReal.ofReal (3 * logarithmicTailTolerance n D) := by
    dsimp only [widthCharge, pointWidthCharge, cosineWidthCharge, sineWidthCharge,
      Kkick, KH10, uScore, N]
    simpa only [Kkick, KH10, u, N] using hwidth
  have hquantRef' :
      quantileReferenceRowCharge ≤ ENNReal.ofReal (4 * logarithmicTailTolerance n D) := by
    dsimp only [quantileReferenceRowCharge, r, q, referenceN, eta]
    simpa only [r, q, referenceN] using hquantRef
  have hgrid' : gridLocalCharge ≤ ENNReal.ofReal (3 * logarithmicTailTolerance n D) := by
    dsimp only [gridLocalCharge, r, Kkick, KH10, uScore, N, q, B, Benv,
      envelopeRadius, biasCap, covarianceRadius, marginSigma, bandScale]
    simpa only [r, Kkick, KH10, u, N, q, B, Benv, envelopeRadius, biasCap,
      covarianceRadius, sigma] using hgrid
  have hamp' : amplitudeResidualCharge ≤ ENNReal.ofReal
      (3 * logarithmicTailTolerance n D) := by
    dsimp only [amplitudeResidualCharge, amplitudeCap]
    have htol : 0 ≤ logarithmicTailTolerance n D :=
      (logarithmicTailTolerance_pos (by omega) D).le
    have hpair :
        ENNReal.ofReal (logarithmicTailTolerance n D) +
          ENNReal.ofReal (logarithmicTailTolerance n D) =
        ENNReal.ofReal (2 * logarithmicTailTolerance n D) := by
      rw [← ENNReal.ofReal_add htol htol]
      congr 1
      ring
    rw [hpair]
    calc
      _ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) +
          ENNReal.ofReal (2 * logarithmicTailTolerance n D) :=
        add_le_add hamp le_rfl
      _ = ENNReal.ofReal (3 * logarithmicTailTolerance n D) := by
        rw [← ENNReal.ofReal_add htol (by positivity)]
        congr 1
        ring
  have hmarginDecomp : marginCharge = quantileReferenceRowCharge + widthCharge := by
    dsimp only [marginCharge, quantileReferenceRowCharge, widthCharge,
      pointWidthCharge, cosineWidthCharge, sineWidthCharge,
      initializationPointKernelScaledActualMarginRelativeBandFailureCharge]
    ac_rfl
  have htol : 0 ≤ logarithmicTailTolerance n D :=
    (logarithmicTailTolerance_pos (by omega) D).le
  have hmargin : marginCharge ≤ ENNReal.ofReal
      (7 * logarithmicTailTolerance n D) := by
    calc
      marginCharge = quantileReferenceRowCharge + widthCharge := hmarginDecomp
      _ ≤ ENNReal.ofReal (4 * logarithmicTailTolerance n D) +
          ENNReal.ofReal (3 * logarithmicTailTolerance n D) :=
        add_le_add hquantRef' hwidth'
      _ = ENNReal.ofReal (7 * logarithmicTailTolerance n D) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hdecomp :
      initializationActualPointScoreH10SharedBandFailureCharge
          (R := R) (D := D) target d delta rho sourceN n =
        marginCharge + gridLocalCharge + amplitudeResidualCharge := by
    rfl
  have htotal :
      initializationActualPointScoreH10SharedBandFailureCharge
          (R := R) (D := D) target d delta rho sourceN n ≤
        ENNReal.ofReal (13 * logarithmicTailTolerance n D) := by
    rw [hdecomp]
    calc
      marginCharge + gridLocalCharge + amplitudeResidualCharge ≤
          ENNReal.ofReal (7 * logarithmicTailTolerance n D) +
            ENNReal.ofReal (3 * logarithmicTailTolerance n D) +
              ENNReal.ofReal (3 * logarithmicTailTolerance n D) := by
        exact add_le_add (add_le_add hmargin hgrid') hamp'
      _ = ENNReal.ofReal (13 * logarithmicTailTolerance n D) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  simpa only [r, Kkick, KH10, uScore, N, q, B, W, Benv, envelopeRadius,
    biasCap, covarianceRadius, referenceN, eta, marginSigma, bandScale,
    amplitudeCap] using htotal

/-- The scheduled determinant and shell choices satisfy the common-band
charge bound together with the corresponding measurable event tail. -/
theorem exists_eventually_initializationActualPointScoreH10SharedBandFailureCharge_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∃ d delta rho : ℝ, ∃ sourceN : ℕ,
      0 < d ∧ 0 < sourceN ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      (∀ᶠ n : ℕ in atTop,
        initializationActualPointScoreH10SharedBandFailureCharge
          (R := R) (D := D) target d delta rho sourceN n ≤
            ENNReal.ofReal (13 * logarithmicTailTolerance n D)) ∧
      (∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let Kkick := D / 3 + 3 / 8
        let KH10 := D / 3 + 3 / 4
        let uScore := logarithmicTailTolerance n Kkick / 40
        let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / uScore)
        let M := r / 4
        let μ : Measure (InitializationCoordinate n r → ℝ) :=
          initializationProbabilitySpace n r
        μ ((fun z ↦
          (outerWeightMatrixEnvironmentTuple n r z,
            (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
              n r M z).fst)) ⁻¹'
          initializationActualPointScoreCommonSectionEnergyBandEvent
            (n := n) (r := r) (m := N + 1) (M := M) target
            (exactKickPointScoreUniformSourceGrid N) (500 * uScore ^ 2)
            (4 * standardizedAmplitudeEnergyShellLogThreshold n ^ 2 *
              (fullEntryGaussianTrainableThreshold n r
                  (logarithmicTailTolerance n (D + 2)) + target.coefficientSum +
                frozenResidualNormLogarithmicRadius n D) ^ 2))ᶜ ≤
          initializationActualPointScoreH10SharedBandFailureCharge
            (R := R) (D := D) target d delta rho sourceN n) := by
  obtain ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho,
      hshared⟩ :=
    exists_eventually_initializationActualPointScoreH10SharedBandFailureBudget
      hR hD target htarget
  have hcharge := eventually_initializationActualPointScoreH10SharedBandFailureCharge_le_of_parameters
    hR hD target d delta rho sourceN hd hsourceN hdelta hdeltaOne hrho
  exact ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho,
    hcharge, hshared⟩

/-- The explicit point-score probability ledger is bounded at the paper rate
for any admissible shared-band parameters. -/
theorem eventually_initializationActualPointScoreH10FailureLedger_le_paperRate
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (d delta rho : ℝ) (sourceN : ℕ) (hd : 0 < d) (hsourceN : 0 < sourceN)
    (hdelta : 0 < delta) (hdeltaOne : delta < 1) (hrho : 0 < rho) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let u := logarithmicTailTolerance n Kkick / 40
      let q := logarithmicTailTolerance n (D + 5)
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
      (100 * (D + 25) * q + 2 * ((n : ℝ) ^ (D + 5))⁻¹ + q) +
          (ENNReal.ofReal (2 * q) +
            initializationActualPointScoreH10SharedBandFailureCharge
              (R := R) (D := D) target d delta rho sourceN n +
            ∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal ≤
        100 * (D + 26) * logarithmicTailTolerance n D := by
  have hcharge := eventually_initializationActualPointScoreH10SharedBandFailureCharge_le_of_parameters
    hR hD target d delta rho sourceN hd hsourceN hdelta hdeltaOne hrho
  have hnormal := eventually_exactKickPointScoreH10NormalResponseNodeCharge_lt hR hD
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := by
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hcharge, hnormal, hlog, eventually_gt_atTop 1]
    with n hcharge hnormal hlog hn
  let r := logarithmicHiddenRank R n
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  let u := logarithmicTailTolerance n Kkick / 40
  let q := logarithmicTailTolerance n (D + 5)
  let t := logarithmicTailTolerance n D
  let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
  have hcharge' :
      initializationActualPointScoreH10SharedBandFailureCharge
          (R := R) (D := D) target d delta rho sourceN n ≤ ENNReal.ofReal (13 * t) := by
    simpa only [t] using hcharge
  have hnormal' :
      (∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) ≤
        ENNReal.ofReal t := by
    simpa only [r, Kkick, KH10, u, t, N] using hnormal
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlogPos : 0 < Real.log (n : ℝ) := by linarith [hlog]
  have hlogLe : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hnReal.le
  have hqle : q ≤ t := by
    change (Real.log (n : ℝ)) ^ (-(D + 5)) ≤
      (Real.log (n : ℝ)) ^ (-D)
    exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  have hpolyle : ((n : ℝ) ^ (D + 5))⁻¹ ≤ q := by
    rw [← Real.rpow_neg hnReal.le]
    change (n : ℝ) ^ (-(D + 5)) ≤
      (Real.log (n : ℝ)) ^ (-(D + 5))
    exact Real.rpow_le_rpow_of_nonpos hlogPos hlogLe (by linarith)
  have htNonneg : 0 ≤ t := (logarithmicTailTolerance_pos (by omega) D).le
  have hqNonneg : 0 ≤ q := (logarithmicTailTolerance_pos (by omega) (D + 5)).le
  have hbandNormal :
      initializationActualPointScoreH10SharedBandFailureCharge
          (R := R) (D := D) target d delta rho sourceN n +
          (∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) ≤
        ENNReal.ofReal (14 * t) := by
    calc
      _ ≤ ENNReal.ofReal (13 * t) + ENNReal.ofReal t := add_le_add hcharge' hnormal'
      _ = ENNReal.ofReal (14 * t) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  have hinsideENN :
      ENNReal.ofReal (2 * q) +
          initializationActualPointScoreH10SharedBandFailureCharge
            (R := R) (D := D) target d delta rho sourceN n +
          (∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) ≤
        ENNReal.ofReal (2 * q + 14 * t) := by
    calc
      _ ≤ ENNReal.ofReal (2 * q) + ENNReal.ofReal (14 * t) := by
        calc
          _ = initializationActualPointScoreH10SharedBandFailureCharge
                (R := R) (D := D) target d delta rho sourceN n +
              (∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) +
              ENNReal.ofReal (2 * q) := by ac_rfl
          _ ≤ ENNReal.ofReal (14 * t) + ENNReal.ofReal (2 * q) :=
            add_le_add hbandNormal (le_refl _)
          _ = ENNReal.ofReal (2 * q) + ENNReal.ofReal (14 * t) := by ac_rfl
      _ = ENNReal.ofReal (2 * q + 14 * t) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hinsideReal :
      (ENNReal.ofReal (2 * q) +
        initializationActualPointScoreH10SharedBandFailureCharge
          (R := R) (D := D) target d delta rho sourceN n +
        ∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal ≤
          2 * q + 14 * t := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hinsideENN
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * q + 14 * t)] at h
    exact h
  have hpolyle' : ((n : ℝ) ^ (D + 5))⁻¹ ≤ t := hpolyle.trans hqle
  have houter :
      100 * (D + 25) * q + 2 * ((n : ℝ) ^ (D + 5))⁻¹ + q ≤
        (100 * (D + 25) + 3) * t := by
    calc
      _ ≤ 100 * (D + 25) * t + 2 * t + t := by
        exact add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left hqle (by positivity))
            (mul_le_mul_of_nonneg_left hpolyle' (by norm_num))) hqle
      _ = (100 * (D + 25) + 3) * t := by ring
  have hsmallInner : 2 * q + 14 * t ≤ 16 * t := by nlinarith [hqle]
  have htotal :
      (100 * (D + 25) * q + 2 * ((n : ℝ) ^ (D + 5))⁻¹ + q) +
          (ENNReal.ofReal (2 * q) +
            initializationActualPointScoreH10SharedBandFailureCharge
              (R := R) (D := D) target d delta rho sourceN n +
            ∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal ≤
        100 * (D + 26) * t := by
    calc
      _ ≤ ((100 * (D + 25) + 3) * t) + 16 * t :=
        add_le_add houter (hinsideReal.trans hsmallInner)
      _ = (100 * (D + 25) + 19) * t := by ring
      _ ≤ 100 * (D + 26) * t := by
        apply mul_le_mul_of_nonneg_right _ htNonneg
        nlinarith
  simpa only [r, Kkick, KH10, u, q, N, t] using htotal

/-- Calibrate the complete scheduled literal point-score failure ledger to a
single inverse-logarithmic budget.  The shared band costs thirteen units, the
normal-response grid one unit, and the remaining polynomial/logarithmic terms
are absorbed by the explicit linear prefactor. -/
theorem
    exists_eventually_measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_paperRate
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∃ d delta rho : ℝ, ∃ sourceN : ℕ,
      0 < d ∧ 0 < sourceN ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let Kkick := D / 3 + 3 / 8
        let u := logarithmicTailTolerance n Kkick / 40
        let μ : Measure (InitializationCoordinate n r → ℝ) :=
          initializationProbabilitySpace n r
        μ.real (initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2))ᶜ ≤
          100 * (D + 26) * logarithmicTailTolerance n D := by
  obtain ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho,
      _hcharge, hshared⟩ :=
    exists_eventually_initializationActualPointScoreH10SharedBandFailureCharge_le
      hR hD target htarget
  let bandCeiling : ℕ → ℝ := fun n ↦
    4 * standardizedAmplitudeEnergyShellLogThreshold n ^ 2 *
      (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
          (logarithmicTailTolerance n (D + 2)) + target.coefficientSum +
        frozenResidualNormLogarithmicRadius n D) ^ 2
  let bandCharge : ℕ → ℝ≥0∞ := fun n ↦
    initializationActualPointScoreH10SharedBandFailureCharge
      (R := R) (D := D) target d delta rho sourceN n
  have hband : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Kkick := D / 3 + 3 / 8
      let KH10 := D / 3 + 3 / 4
      let uScore := logarithmicTailTolerance n Kkick / 40
      let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / uScore)
      let M := r / 4
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      μ ((fun z ↦
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)) ⁻¹'
        initializationActualPointScoreCommonSectionEnergyBandEvent
          (n := n) (r := r) (m := N + 1) (M := M) target
          (exactKickPointScoreUniformSourceGrid N) (500 * uScore ^ 2)
          (bandCeiling n))ᶜ ≤ bandCharge n := by
    simpa only [bandCeiling, bandCharge] using hshared
  have hbandFinite : ∀ᶠ n : ℕ in atTop, bandCharge n ≠ ⊤ := by
    refine Filter.Eventually.of_forall ?_
    intro n
    exact initializationActualPointScoreH10SharedBandFailureCharge_ne_top
      (R := R) (D := D) target d delta rho sourceN n
  have hscore :=
    eventually_measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_exactKickH10SharedBandCharge
      hR hD target htarget bandCeiling bandCharge hband hbandFinite
  have hledger := eventually_initializationActualPointScoreH10FailureLedger_le_paperRate
    hR hD target d delta rho sourceN hd hsourceN hdelta hdeltaOne hrho
  refine ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [hscore, hledger] with n hscore hledger
  let r := logarithmicHiddenRank R n
  let Kkick : ℝ := D / 3 + 3 / 8
  let KH10 : ℝ := D / 3 + 3 / 4
  let u := logarithmicTailTolerance n Kkick / 40
  let q := logarithmicTailTolerance n (D + 5)
  let t := logarithmicTailTolerance n D
  let N : ℕ := Nat.ceil (6 * (Real.log (n : ℝ)) ^ KH10 / u)
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hscore' : μ.real
      (initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2))ᶜ ≤
        (100 * (D + 25) * q + 2 * ((n : ℝ) ^ (D + 5))⁻¹ + q) +
          (ENNReal.ofReal (2 * q) + bandCharge n +
            ∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal := by
    simpa only [r, Kkick, KH10, u, q, N, μ, bandCharge] using hscore
  have hledger' :
      (100 * (D + 25) * q + 2 * ((n : ℝ) ^ (D + 5))⁻¹ + q) +
          (ENNReal.ofReal (2 * q) + bandCharge n +
            ∑ _j : Fin (N + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal ≤
        100 * (D + 26) * t := by
    simpa only [r, Kkick, KH10, u, q, N, bandCharge, t] using hledger
  have hresult := hscore'.trans hledger'
  simpa only [r, Kkick, KH10, u, N, μ, t] using hresult

#print axioms eventually_exactKickPointScoreH10WeightedSineCharge_le
#print axioms eventually_exactKickPointScoreH10WidthCharges_le
#print axioms eventually_exactKickPointScoreH10QuantileReferenceRowCharges_le
#print axioms eventually_exactKickPointScoreH10AmplitudeCharge_le
#print axioms eventually_initializationActualPointScoreH10SharedBandFailureCharge_le_of_parameters
#print axioms exists_eventually_initializationActualPointScoreH10SharedBandFailureCharge_le
#print axioms
  exists_eventually_measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_paperRate

/-- The scheduled residual-cap, analytic-net, and literal point-score failures
share a single inverse-logarithmic probability budget. -/
theorem
    exists_eventually_measureReal_paperScheduledEntryIntersection_compl_le_paperRate
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    {R D lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (K M N₀ Dnet : ℕ) :
    ∃ d delta rho : ℝ, ∃ sourceN : ℕ,
      0 < d ∧ 0 < sourceN ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let Dtail := D + 5
        let δ := logarithmicTailTolerance n Dtail
        let B := fullEntryGaussianTrainableThreshold n r δ
        let W := fullEntryGaussianOuterThreshold n r δ
        let degree := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
        let mesh := analyticCurveNetPolynomialGridParameter (K + M + 2) n
        let sourceCount := n ^ 25 - 1
        let epsilon := postKickMixedRenewalHoeffdingAccuracy n
        let expansion := (Real.log (n : ℝ)) ^ lambda
        let step := postKickMixedAnalyticCurveCanonicalStep
          target n r mesh B B W B expansion
        let residualCap := B + ‖target.evalL2‖ +
          Real.sqrt (2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2)
        let Kkick := Dtail / 3 + 3 / 8
        let u := logarithmicTailTolerance n Kkick / 40
        let q := u ^ 2
        let μ : Measure (InitializationCoordinate n r → ℝ) :=
          initializationProbabilitySpace n r
        μ.real
            (initializationExactResidualL2CapEvent n r target residualCap ∩
              initializationPostKickMixedNetScoreGoodEvent target n r
                degree mesh sourceCount B B W B step epsilon expansion q)ᶜ ≤
          logarithmicTailTolerance n D := by
  let Dtail : ℝ := D + 5
  have hRpos : 0 < R := by linarith
  have hDtail : 0 < Dtail := by dsimp [Dtail]; linarith
  obtain ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho,
      hledger⟩ :=
    exists_eventually_measureReal_paperScheduledEntryIntersection_compl_le_of_pointScore
      (R := R) (D := D) (lambda := lambda) target htarget hR hD K M N₀ Dnet
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (R := R) (D := Dtail) hRpos hDtail
  have hnet := eventually_postKickMixedAnalyticCurveNetFailureBudget_renewalSchedule_le
    K M N₀ Dnet hRpos.le
  have hscore := eventually_initializationActualPointScoreH10FailureLedger_le_paperRate
    (R := R) (D := Dtail) hR hDtail.le target d delta rho sourceN
    hd hsourceN hdelta hdeltaOne hrho
  have hresidualTail : ∀ᶠ n : ℕ in atTop,
      Real.exp (-((2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2) / 2) +
        1 / 3) ≤ logarithmicTailTolerance n Dtail := by
    have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
    filter_upwards [hlog, eventually_gt_atTop (1 : ℕ)] with n hlog hn
    have hlogPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog
    have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog
    unfold logarithmicTailTolerance
    rw [Real.rpow_def_of_pos hlogPos]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ (3 : ℝ) by norm_num) hloglog]
  have hlogLittle :
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 : ℝ)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 5) :=
    (isLittleO_log_rpow_rpow_atTop (1 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 5)).comp_tendsto tendsto_natCast_atTop_atTop
  have hlogLittle4 := hlogLittle.const_mul_left (4 : ℝ)
  have hlogVsPower : ∀ᶠ n : ℕ in atTop,
      4 * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    filter_upwards [hlogLittle4.eventuallyLE, eventually_ge_atTop (3 : ℕ)]
      with n hsmall hn
    have hlogNonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hpowNonneg : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_nonneg (Nat.cast_nonneg n) _
    have habs : |4 * Real.log (n : ℝ)| ≤ |(n : ℝ) ^ ((1 : ℝ) / 5)| := by
      simpa only [Real.norm_eq_abs, Real.rpow_one,
        abs_of_nonneg (by positivity : 0 ≤ 4 * Real.log (n : ℝ)),
        abs_of_nonneg hpowNonneg] using hsmall
    simpa only [abs_of_nonneg (by positivity : 0 ≤ 4 * Real.log (n : ℝ)),
      abs_of_nonneg hpowNonneg] using habs
  have hnetTail : ∀ᶠ n : ℕ in atTop,
      postKickMixedAnalyticCurveNetFailureBudget n (logarithmicHiddenRank R n)
          (analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n ^ 25 - 1) (postKickMixedRenewalHoeffdingAccuracy n) ≤
        logarithmicTailTolerance n Dtail := by
    have hwidth := eventually_const_div_width_lt_logarithmicTailTolerance 1 Dtail
    filter_upwards [hnet, hwidth, hlogVsPower, eventually_gt_atTop (1 : ℕ)]
      with n hnet hwidth hlogVsPower hn
    have hnPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hwidth' : (n : ℝ)⁻¹ < logarithmicTailTolerance n Dtail := by
      simpa only [one_div] using hwidth
    have hcompare : Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) ≤
        (n : ℝ)⁻¹ := by
      calc
        _ ≤ Real.exp (-Real.log (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          nlinarith
        _ = (n : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hnPos]
    exact hnet.trans (hcompare.trans hwidth'.le)
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (100 * (Dtail + 27)) (D + 4) (by positivity)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  refine ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [hledger, hfull, hnetTail, hscore, hresidualTail, hscale, hlog,
    eventually_gt_atTop (1 : ℕ)]
    with n hledger hfull hnet hscore hresidualTail hscale hlog hn
  dsimp only at hledger hfull hscore ⊢
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n Dtail
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let degree := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let mesh := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let sourceCount := n ^ 25 - 1
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let step := postKickMixedAnalyticCurveCanonicalStep target n r mesh B B W B expansion
  let residualCap := B + ‖target.evalL2‖ +
    Real.sqrt (2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2)
  let Kkick : ℝ := Dtail / 3 + 3 / 8
  let u := logarithmicTailTolerance n Kkick / 40
  let q := u ^ 2
  let qtail := logarithmicTailTolerance n (Dtail + 5)
  let scoreN := Nat.ceil (6 * (Real.log (n : ℝ)) ^ (Dtail / 3 + 3 / 4) / u)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let full := fullEntryGaussianFailureBudget n r B B W B
  let residualExp := Real.exp
    (-((2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2) / 2) + 1 / 3)
  let net := postKickMixedAnalyticCurveNetFailureBudget n r degree mesh sourceCount epsilon
  let score := (100 * (Dtail + 25) * qtail +
      2 * ((n : ℝ) ^ (Dtail + 5))⁻¹ + qtail) +
    (ENNReal.ofReal (2 * qtail) +
      initializationActualPointScoreH10SharedBandFailureCharge
        (R := R) (D := Dtail) target d delta rho sourceN n +
      ∑ _j : Fin (scoreN + 1), ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))).toReal
  let q₀ := logarithmicTailTolerance n Dtail
  have hq₀ : 0 ≤ q₀ :=
    (logarithmicTailTolerance_pos (by omega) Dtail).le
  have hfull' : full ≤ q₀ := by
    simpa only [full, r, Dtail, δ, B, W, q₀] using hfull
  have hscore' : score ≤ 100 * (Dtail + 26) * q₀ := by
    simpa only [score, r, Dtail, Kkick, u, q, qtail, scoreN, q₀] using hscore
  have hresidual' : residualExp ≤ q₀ := by
    simpa only [residualExp, Dtail, q₀] using hresidualTail
  have hnet' : net ≤ q₀ := by
    simpa only [net, r, degree, mesh, sourceCount, epsilon, q₀] using hnet
  have hresidualSum : full + residualExp ≤ 2 * q₀ := by
    calc
      _ ≤ q₀ + q₀ := add_le_add hfull' hresidual'
      _ = 2 * q₀ := by ring
  have hnetSum : full + net + score ≤
      (100 * (Dtail + 26) + 2) * q₀ := by
    calc
      _ ≤ q₀ + q₀ + 100 * (Dtail + 26) * q₀ := by
        exact add_le_add (add_le_add hfull' hnet') hscore'
      _ = (100 * (Dtail + 26) + 2) * q₀ := by ring
  have htotal : (full + residualExp) + (full + net + score) ≤
      100 * (Dtail + 27) * q₀ := by
    have hsum : (full + residualExp) + (full + net + score) ≤
        (100 * (Dtail + 26) + 4) * q₀ := by
      calc
        _ ≤ 2 * q₀ + (100 * (Dtail + 26) + 2) * q₀ :=
          add_le_add hresidualSum hnetSum
        _ = (100 * (Dtail + 26) + 4) * q₀ := by ring
    have hcoeff : 100 * (Dtail + 26) + 4 ≤ 100 * (Dtail + 27) := by
      nlinarith
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff hq₀)
  have hscale' : 100 * (Dtail + 27) * q₀ <
      logarithmicTailTolerance n (D + 4) := by
    have harg : D + 4 + 1 = Dtail := by dsimp [Dtail]; ring
    simpa only [harg, Dtail, q₀] using hscale
  have htolMono : logarithmicTailTolerance n (D + 4) ≤
      logarithmicTailTolerance n D := by
    change (Real.log (n : ℝ)) ^ (-(D + 4)) ≤
      (Real.log (n : ℝ)) ^ (-D)
    exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  have hbudget : (full + residualExp) + (full + net + score) ≤
      logarithmicTailTolerance n D := by
    exact (lt_of_lt_of_le (lt_of_le_of_lt htotal hscale') htolMono).le
  calc
    _ ≤ (full + residualExp) + (full + net + score) := hledger
    _ ≤ logarithmicTailTolerance n D := hbudget

#print axioms
  exists_eventually_measureReal_paperScheduledEntryIntersection_compl_le_paperRate

/-- The residual-cap, mixed-net/score, and old-curve envelope events fit one
paper-rate ledger. One extra inverse-logarithmic power pays for the envelope
failure without treating the three events as independent. -/
theorem
    exists_eventually_measureReal_paperScheduledEntryIntersection_envelope_compl_le_paperRate
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    {R D lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (K M N₀ Dnet : ℕ) :
    ∃ d delta rho : ℝ, ∃ sourceN : ℕ,
      0 < d ∧ 0 < sourceN ∧ 0 < delta ∧ delta < 1 ∧ 0 < rho ∧
      ∀ᶠ n : ℕ in atTop,
        let r := logarithmicHiddenRank R n
        let Dtail := (D + 1) + 5
        let δ := logarithmicTailTolerance n Dtail
        let B := fullEntryGaussianTrainableThreshold n r δ
        let W := fullEntryGaussianOuterThreshold n r δ
        let degree := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
        let mesh := analyticCurveNetPolynomialGridParameter (K + M + 2) n
        let sourceCount := n ^ 25 - 1
        let epsilon := postKickMixedRenewalHoeffdingAccuracy n
        let expansion := (Real.log (n : ℝ)) ^ lambda
        let step := postKickMixedAnalyticCurveCanonicalStep
          target n r mesh B B W B expansion
        let residualCap := B + ‖target.evalL2‖ +
          Real.sqrt (2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2)
        let Kkick := Dtail / 3 + 3 / 8
        let u := logarithmicTailTolerance n Kkick / 40
        let q := u ^ 2
        let envelopeN := n ^ 2
        let envelopeFailure := initializationInitialCurveEnvelopeFailureAllocation n Dtail
        let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold envelopeN r
          initializationInitialCurveEnvelopeMeshOrders.card 11 envelopeFailure
        let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r
          envelopeFailure
        let anchorBound := initializationHiddenZeroTaylorThreshold r envelopeFailure
        let envelope := initializationInitialCurveEnvelopeGoodEvent n r envelopeN
          nodeBound energyBound anchorBound
        let μ : Measure (InitializationCoordinate n r → ℝ) :=
          initializationProbabilitySpace n r
        μ.real
            ((initializationExactResidualL2CapEvent n r target residualCap ∩
              initializationPostKickMixedNetScoreGoodEvent target n r
                degree mesh sourceCount B B W B step epsilon expansion q) ∩ envelope)ᶜ ≤
          logarithmicTailTolerance n D := by
  have hRpos : 0 < R := by linarith
  have hDshift : 0 < D + 1 := by linarith
  have hDtail : 0 < (D + 1) + 5 := by linarith
  obtain ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho,
      hentry⟩ :=
    exists_eventually_measureReal_paperScheduledEntryIntersection_compl_le_paperRate
      target htarget (R := R) (D := D + 1) (lambda := lambda) hR hDshift.le
      K M N₀ Dnet
  have henvelope := eventually_initializationInitialCurveEnvelopeRenewalSchedule
    (R := R) (D := (D + 1) + 5) hRpos hDtail
  have hmono : ∀ᶠ n : ℕ in atTop,
      logarithmicTailTolerance n ((D + 1) + 5) ≤ logarithmicTailTolerance n (D + 1) := by
    have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
    filter_upwards [hlog] with n hlog
    change (Real.log (n : ℝ)) ^ (-((D + 1) + 5)) ≤
      (Real.log (n : ℝ)) ^ (-(D + 1))
    exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  have hbudget := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (2 : ℝ) D (by norm_num)
  refine ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho, ?_⟩
  filter_upwards [hentry, henvelope, hmono, hbudget, eventually_gt_atTop (1 : ℕ)]
    with n hentry henvelope hmono hbudget hn
  dsimp only at hentry ⊢
  let r := logarithmicHiddenRank R n
  let Dtail := (D + 1) + 5
  let δ := logarithmicTailTolerance n Dtail
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let degree := analyticCurveNetTaylorDegree (K + M + N₀ + Dnet + 2) n
  let mesh := analyticCurveNetPolynomialGridParameter (K + M + 2) n
  let sourceCount := n ^ 25 - 1
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let step := postKickMixedAnalyticCurveCanonicalStep target n r mesh B B W B expansion
  let residualCap := B + ‖target.evalL2‖ +
    Real.sqrt (2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2)
  let Kkick : ℝ := Dtail / 3 + 3 / 8
  let u := logarithmicTailTolerance n Kkick / 40
  let q := u ^ 2
  let envelopeN := n ^ 2
  let envelopeFailure := initializationInitialCurveEnvelopeFailureAllocation n Dtail
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold envelopeN r
    initializationInitialCurveEnvelopeMeshOrders.card 11 envelopeFailure
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r envelopeFailure
  let anchorBound := initializationHiddenZeroTaylorThreshold r envelopeFailure
  let envelope := initializationInitialCurveEnvelopeGoodEvent n r envelopeN
    nodeBound energyBound anchorBound
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hentry' :
      μ.real
        (initializationExactResidualL2CapEvent n r target residualCap ∩
          initializationPostKickMixedNetScoreGoodEvent target n r
            degree mesh sourceCount B B W B step epsilon expansion q)ᶜ ≤
        logarithmicTailTolerance n (D + 1) := by
    simpa only [r, Dtail, δ, B, W, degree, mesh, sourceCount, epsilon,
      expansion, step, residualCap, Kkick, u, q, μ] using hentry
  have henvelope' : μ.real envelopeᶜ ≤ logarithmicTailTolerance n Dtail := by
    have hfields :
        1 - logarithmicTailTolerance n Dtail ≤ μ.real envelope ∧
        μ.real envelopeᶜ ≤ logarithmicTailTolerance n Dtail ∧
        anchorBound + nodeBound +
          (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) *
            (1 / envelopeN) ≤ (Real.log (n : ℝ)) ^ (Dtail / 3 + 3 / 4) ∧
        2 ≤ (Real.log (n : ℝ)) ^ (Dtail / 3 + 3 / 4) := by
      simpa only [r, Dtail, envelopeN, envelopeFailure, nodeBound, energyBound,
        anchorBound, μ, envelope, Nat.cast_pow] using henvelope
    exact hfields.2.1
  have hintersection :
      μ.real
        ((initializationExactResidualL2CapEvent n r target residualCap ∩
          initializationPostKickMixedNetScoreGoodEvent target n r
            degree mesh sourceCount B B W B step epsilon expansion q) ∩ envelope)ᶜ ≤
        logarithmicTailTolerance n (D + 1) + logarithmicTailTolerance n Dtail := by
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add hentry' henvelope')
  have hfinal :
      logarithmicTailTolerance n (D + 1) + logarithmicTailTolerance n Dtail ≤
        logarithmicTailTolerance n D := by
    have hsum :
        logarithmicTailTolerance n (D + 1) + logarithmicTailTolerance n Dtail ≤
          2 * logarithmicTailTolerance n (D + 1) := by nlinarith [hmono]
    exact hsum.trans hbudget.le
  calc
    _ ≤ logarithmicTailTolerance n (D + 1) + logarithmicTailTolerance n Dtail :=
      hintersection
    _ ≤ logarithmicTailTolerance n D := hfinal

#print axioms
  exists_eventually_measureReal_paperScheduledEntryIntersection_envelope_compl_le_paperRate

set_option maxHeartbeats 800000 in
/-- The calibrated residual/net/envelope event also pays the first-update
correction sum and gives uniform old/new point separation. The degree and
grid are specialized to `41 + Dnet` and `n^25 - 1`, matching the existing
deterministic pass-off schedule. -/
theorem eventually_paperScheduledFirstUpdateCorrection_on_entryEvent
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Dtail := (D + 1) + 5
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let degree := analyticCurveNetTaylorDegree (38 + 0 + 1 + Dnet + 2) n
      let mesh := analyticCurveNetPolynomialGridParameter (38 + 0 + 2) n
      let sourceCount := n ^ 25 - 1
      let epsilon := postKickMixedRenewalHoeffdingAccuracy n
      let Ksh := Dtail / 3 + 3 / 4
      let lambda := 2 * Ksh + 2
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r mesh B B W B expansion
      let residualCap := B + ‖target.evalL2‖ +
        Real.sqrt (2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2)
      let Kkick := Dtail / 3 + 3 / 8
      let u := logarithmicTailTolerance n Kkick / 40
      let q := u ^ 2
      let envelopeN := n ^ 2
      let envelopeFailure := initializationInitialCurveEnvelopeFailureAllocation n Dtail
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold envelopeN r
        initializationInitialCurveEnvelopeMeshOrders.card 11 envelopeFailure
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r
        envelopeFailure
      let anchorBound := initializationHiddenZeroTaylorThreshold r envelopeFailure
      let envelope := initializationInitialCurveEnvelopeGoodEvent n r envelopeN
        nodeBound energyBound anchorBound
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      let entryEvent :=
        (initializationExactResidualL2CapEvent n r target residualCap ∩
          initializationPostKickMixedNetScoreGoodEvent target n r degree mesh
            sourceCount B B W B step epsilon expansion q) ∩ envelope
      μ.real entryEventᶜ ≤ logarithmicTailTolerance n D ∧
        (∀ z ∈ entryEvent,
          ‖initializationPostFirstKickOutputBiasCorrection target
              (etaKick n r expansion) z‖ +
            ‖initializationPostFirstKickOutputAmplitudeCorrection target
              (etaKick n r expansion) z‖ ≤
            Real.sqrt (logarithmicTailTolerance n D) / 96) ∧
        (∀ z ∈ entryEvent, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          (Real.log (n : ℝ)) ^ lambda /
              (2 * ((Real.log (n : ℝ)) ^ Ksh) ^ 2) ≤
            ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
                (simultaneousStep (decodeInitialization z).2
                  (populationGradient (decodeInitialization z).1
                    (decodeInitialization z).2 target.eval)
                  (etaKick n r expansion)) x -
              hiddenCurvePointEuclideanVector (decodeInitialization z).1
                (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ)) := by
  let Dtail : ℝ := (D + 1) + 5
  let Ksh : ℝ := Dtail / 3 + 3 / 4
  let Kkick : ℝ := Dtail / 3 + 3 / 8
  let lambda : ℝ := 2 * Ksh + 2
  have hRpos : 0 < R := by linarith
  have hDtail : 0 < Dtail := by dsimp [Dtail]; linarith
  have hlambda : 0 ≤ lambda := by dsimp [lambda, Ksh, Dtail]; positivity
  have hgap : 1 / 2 < lambda - 2 * (Dtail / 3 + 3 / 4) := by
    dsimp [lambda, Ksh]
    norm_num
  have htargetL2 : ‖target.evalL2‖ ≤ 1 := by
    rw [RealTrigPolynomial.norm_evalL2_eq_one_of_populationNormSq_eq_one target htarget]
  obtain ⟨_, _, _, _, _, _, _, _, _, hprob⟩ :=
    exists_eventually_measureReal_paperScheduledEntryIntersection_envelope_compl_le_paperRate
      target htarget (R := R) (D := D) (lambda := lambda) hR hD 38 0 1 Dnet
  have henvelope := eventually_initializationInitialCurveEnvelopeRenewalSchedule
    (R := R) (D := Dtail) hRpos hDtail
  have hcorrection :=
    eventually_outputCorrection_sum_le_sqrtTailTolerance_of_commonEvents_and_envelope
      target 38 0 1 Dnet htargetL2 (R := R) (D := Dtail) (lambda := lambda)
        hRpos hDtail hlambda hgap
  let expansionSequence : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ)) ^ lambda
  have hexpansion := eventually_abs_log_rpow_le_width lambda
  have hpassoff := eventually_postKickMixedAnalyticCurvePassoff_le_renewalAccuracy
    target Dnet (R := R) (Dtail := Dtail) hDtail.le expansionSequence hexpansion
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hkickPower : Tendsto (fun n : ℕ ↦
      (Real.log (n : ℝ)) ^ (3 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hlog
  filter_upwards [hprob, henvelope, hcorrection, hpassoff,
    hkickPower.eventually (eventually_ge_atTop (40 : ℝ)),
    hlog.eventually (eventually_ge_atTop (3 : ℝ)),
    eventually_ge_atTop (2 : ℕ)] with n hprobN henvelopeN hcorrectionN
      hpassoffN hkickPowerN hlogN hn
  dsimp only at hprobN henvelopeN hcorrectionN hpassoffN ⊢
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let Dtail := (D + 1) + 5
  let δ := logarithmicTailTolerance n Dtail
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let degree := analyticCurveNetTaylorDegree (38 + 0 + 1 + Dnet + 2) n
  let mesh := analyticCurveNetPolynomialGridParameter (38 + 0 + 2) n
  let sourceCount := n ^ 25 - 1
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  let Ksh := Dtail / 3 + 3 / 4
  let Kkick := Dtail / 3 + 3 / 8
  let lambda := 2 * Ksh + 2
  let expansion := ell ^ lambda
  let step := postKickMixedAnalyticCurveCanonicalStep target n r mesh B B W B expansion
  let residualCap := B + ‖target.evalL2‖ +
    Real.sqrt (2 * (Dtail + 3) * Real.log ell + 2)
  let u := logarithmicTailTolerance n Kkick / 40
  let q := u ^ 2
  let envelopeN := n ^ 2
  let envelopeFailure := initializationInitialCurveEnvelopeFailureAllocation n Dtail
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold envelopeN r
    initializationInitialCurveEnvelopeMeshOrders.card 11 envelopeFailure
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r envelopeFailure
  let anchorBound := initializationHiddenZeroTaylorThreshold r envelopeFailure
  let envelope := initializationInitialCurveEnvelopeGoodEvent n r envelopeN
    nodeBound energyBound anchorBound
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let entryEvent :=
    (initializationExactResidualL2CapEvent n r target residualCap ∩
      initializationPostKickMixedNetScoreGoodEvent target n r degree mesh
        sourceCount B B W B step epsilon expansion q) ∩ envelope
  have hprob' : μ.real entryEventᶜ ≤ logarithmicTailTolerance n D := by
    simpa only [r, Dtail, δ, B, W, degree, mesh, sourceCount, epsilon, expansion, ell,
      step, residualCap, Kkick, u, q, envelopeN, envelopeFailure, nodeBound,
      energyBound, anchorBound, envelope, μ, entryEvent] using hprobN
  have henvelope' :
      2 ≤ ell ^ Ksh ∧
        anchorBound + nodeBound +
          (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) *
            (1 / (envelopeN : ℝ)) ≤ ell ^ Ksh := by
    have hfields :
        1 - logarithmicTailTolerance n Dtail ≤ μ.real envelope ∧
          μ.real envelopeᶜ ≤ logarithmicTailTolerance n Dtail ∧
          anchorBound + nodeBound +
            (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) *
              (1 / (envelopeN : ℝ)) ≤ ell ^ Ksh ∧
          2 ≤ ell ^ Ksh := by
      simpa only [r, Dtail, envelopeN, envelopeFailure, nodeBound, energyBound,
        anchorBound, ell, Ksh, μ, envelope, Nat.cast_pow] using henvelopeN
    exact ⟨hfields.2.2.2, hfields.2.2.1⟩
  rcases henvelope' with ⟨hKsh, hEnvelopeScale⟩
  have hlogpos : 0 < ell := by linarith
  have hB : 0 ≤ B := by dsimp only [B, fullEntryGaussianTrainableThreshold]; positivity
  have hW : 0 ≤ W := by dsimp only [W, fullEntryGaussianOuterThreshold]; positivity
  have hNenv : 0 < envelopeN := by dsimp [envelopeN]; positivity
  have hnode : 0 ≤ nodeBound := by
    dsimp only [nodeBound, initializationUnitIntervalMeshEnergyNodeThreshold]
    positivity
  have henergy : 0 ≤ energyBound := by
    have hrNat : 0 < r := by
      dsimp only [r, logarithmicHiddenRank]
      exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos hlogpos R)
    have hrankOne : 1 ≤ (r : ℝ) := by exact_mod_cast hrNat
    have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hdeltaPos : 0 < envelopeFailure := by
      dsimp only [envelopeFailure, initializationInitialCurveEnvelopeFailureAllocation]
      positivity
    have hdeltaLe : envelopeFailure ≤ 1 / 2 := by
      have hpow : (n : ℝ) ^ (-(Dtail + 8)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hnReal (by linarith)
      dsimp only [envelopeFailure, initializationInitialCurveEnvelopeFailureAllocation]
      nlinarith
    have hrowArgOne :
        1 ≤ 4 * (r : ℝ) * (n : ℝ) / envelopeFailure := by
      have hprod : 1 ≤ (r : ℝ) * (n : ℝ) :=
        one_le_mul_of_one_le_of_one_le hrankOne hnReal
      apply (le_div_iff₀ hdeltaPos).2
      nlinarith [hdeltaLe, hprod]
    change 0 ≤ (2 / 3 : ℝ) *
      Real.log (4 * (r : ℝ) * (n : ℝ) / envelopeFailure)
    exact mul_nonneg (by norm_num) (Real.log_nonneg hrowArgOne)
  have hanchor : 0 ≤ anchorBound := by
    dsimp only [anchorBound, initializationHiddenZeroTaylorThreshold]
    positivity
  have hepsilonScale : epsilon ≤ (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    rfl
  have hgrid :
      ((r : ℝ) * W + postKickMixedAnalyticCurveCommonEnvelope
          target n r degree mesh B B W B step expansion / 3) *
        (2 * postKickMixedAnalyticCurveCommonApproximationError
            target n r degree B B W B step expansion +
          postKickMixedAnalyticCurveCommonLipschitz
            target n r degree mesh B B W B step expansion *
              (4 / ((n ^ 25 - 1 : ℕ) : ℝ))) ≤
        (n : ℝ) ^ (-(2 : ℝ) / 5) := by
    have hdegree : 38 + 0 + 1 + Dnet + 2 = 41 + Dnet := by omega
    have hmesh : 38 + 0 + 2 = 40 := by omega
    simpa only [r, δ, B, W, degree, mesh, step, expansion, expansionSequence,
      hdegree, hmesh, postKickMixedRenewalHoeffdingAccuracy] using hpassoffN
  have hpow8 : 8 ≤ ell ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith [sq_nonneg (ell - 3), hlogN]
  have hKshSq : (ell ^ Ksh) ^ 2 = ell ^ (2 * Ksh) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlogpos.le]
    congr 1
    ring
  have hlambdaSplit : ell ^ lambda = ell ^ (2 * Ksh) * ell ^ (2 : ℝ) := by
    rw [show lambda = 2 * Ksh + 2 by dsimp [lambda], Real.rpow_add hlogpos]
  have hLambda : 8 * (ell ^ Ksh) ^ 2 ≤ ell ^ lambda := by
    rw [hKshSq, hlambdaSplit]
    calc
      8 * ell ^ (2 * Ksh) = ell ^ (2 * Ksh) * 8 := by ring
      _ ≤ ell ^ (2 * Ksh) * ell ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow8 (Real.rpow_nonneg hlogpos.le _)
  have hKgap : Ksh - Kkick = 3 / 8 := by dsimp [Ksh, Kkick]; ring
  have hpowGap : 40 ≤ ell ^ (Ksh - Kkick) := by rw [hKgap]; exact hkickPowerN
  have hu : u = ell ^ (-Kkick) / 40 := by
    dsimp only [u, logarithmicTailTolerance]
  have hnegativePower : ell ^ (-Ksh) ≤ ell ^ (-Kkick) / 40 := by
    have hnum : 0 ≤ ell ^ (-Kkick) := Real.rpow_nonneg hlogpos.le _
    have hden : 0 < ell ^ (Ksh - Kkick) := Real.rpow_pos_of_pos hlogpos _
    have hdiv : ell ^ (-Kkick) / ell ^ (Ksh - Kkick) ≤
        ell ^ (-Kkick) / 40 := by
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 40)]
      exact mul_le_mul_of_nonneg_left hpowGap hnum
    rw [show -Ksh = -Kkick - (Ksh - Kkick) by ring, Real.rpow_sub hlogpos]
    exact hdiv
  have hcore : ell ^ lambda / ell ^ Ksh ≤ ell ^ lambda * u := by
    calc
      ell ^ lambda / ell ^ Ksh = ell ^ lambda * ell ^ (-Ksh) := by
        rw [Real.rpow_neg hlogpos.le]
        ring
      _ ≤ ell ^ lambda * (ell ^ (-Kkick) / 40) :=
        mul_le_mul_of_nonneg_left hnegativePower (Real.rpow_nonneg hlogpos.le _)
      _ = ell ^ lambda * u := by rw [hu]
  have hr : 0 < r := by
    dsimp only [r, logarithmicHiddenRank]
    exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos hlogpos R)
  have hroot :
      Real.sqrt ((r : ℝ) * (ell ^ lambda) ^ 2 * q) =
        Real.sqrt (r : ℝ) * ell ^ lambda * u := by
    have hsq :
        (Real.sqrt (r : ℝ) * ell ^ lambda * u) ^ 2 =
          (r : ℝ) * (ell ^ lambda) ^ 2 * q := by
      dsimp only [q]
      calc
        (Real.sqrt (r : ℝ) * ell ^ lambda * u) ^ 2 =
            (Real.sqrt (r : ℝ)) ^ 2 * (ell ^ lambda) ^ 2 * u ^ 2 := by ring
        _ = (r : ℝ) * (ell ^ lambda) ^ 2 * u ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg r)]
    have huNonneg : 0 ≤ u := by
      dsimp only [u, logarithmicTailTolerance]
      exact div_nonneg (Real.rpow_nonneg hlogpos.le _) (by norm_num)
    have hrootNonneg : 0 ≤ Real.sqrt (r : ℝ) * ell ^ lambda * u := by positivity
    rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg hrootNonneg]
  have hkick :
      ell ^ lambda / ell ^ Ksh ≤
        Real.sqrt ((r : ℝ) * (ell ^ lambda) ^ 2 * q) / Real.sqrt (r : ℝ) := by
    rw [hroot]
    have hsqrtR : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr)
    calc
      ell ^ lambda / ell ^ Ksh ≤ ell ^ lambda * u := hcore
      _ = (Real.sqrt (r : ℝ) * ell ^ lambda * u) / Real.sqrt (r : ℝ) := by
        field_simp [ne_of_gt hsqrtR]
  have htol : logarithmicTailTolerance n Dtail ≤ logarithmicTailTolerance n D := by
    change ell ^ (-Dtail) ≤ ell ^ (-D)
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [hlogN])
    dsimp [Dtail]
    linarith
  have hsqrtTol := Real.sqrt_le_sqrt htol
  have hcorrPointwise :
      ∀ z ∈ entryEvent,
        ‖initializationPostFirstKickOutputBiasCorrection target
            (etaKick n r expansion) z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target
            (etaKick n r expansion) z‖ ≤
          Real.sqrt (logarithmicTailTolerance n D) / 96 := by
    intro z hz
    rcases hz with ⟨⟨hzResidual, hzScore⟩, hzEnvelope⟩
    have hepsilon : 0 ≤ epsilon := by dsimp only [epsilon, postKickMixedRenewalHoeffdingAccuracy]; positivity
    have hcorrectionPoint := hcorrectionN B B W B epsilon q envelopeN
      nodeBound energyBound anchorBound z hn hB hB hW hB hepsilon hepsilonScale
      (sq_nonneg u) hgrid hKsh hLambda hkick hzResidual hzScore hNenv
      henergy hanchor hnode hzEnvelope hEnvelopeScale
    calc
      _ ≤ Real.sqrt (logarithmicTailTolerance n Dtail) / 96 := hcorrectionPoint
      _ ≤ Real.sqrt (logarithmicTailTolerance n D) / 96 := by
        exact div_le_div_of_nonneg_right hsqrtTol (by norm_num)
  have hseparationPointwise :
      ∀ z ∈ entryEvent, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        ell ^ lambda / (2 * (ell ^ Ksh) ^ 2) ≤
          ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval)
                (etaKick n r expansion)) x -
            hiddenCurvePointEuclideanVector (decodeInitialization z).1
              (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) := by
    intro z hz x hx y hy
    rcases hz with ⟨⟨hzResidual, hzScore⟩, hzEnvelope⟩
    rcases hzScore with ⟨_, hpointScore⟩
    change (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q) at hpointScore
    have hn : n ≠ 0 := by omega
    have hrne : r ≠ 0 := by omega
    have hgeometry :=
      initializationInitialCurveEnvelopeGoodEvent_uniformPointScoreEnergy_lower_oldNewSeparation_shellScale
        (n := n) (r := r) (N := envelopeN) (nodeBound := nodeBound)
        (energyBound := energyBound) (anchorBound := anchorBound)
        (z := z) (hN := hNenv) (hr := hrne) (hτ := henergy)
        (hanchor := hanchor) (hnode := hnode) (hz := hzEnvelope)
        (target := target.eval) target.continuous_eval hn expansion q
        (ell ^ lambda) (ell ^ Ksh) (sq_nonneg u) hpointScore hKsh hLambda hkick
        hEnvelopeScale
    exact hgeometry x hx y hy
  exact ⟨hprob', hcorrPointwise, hseparationPointwise⟩

set_option maxHeartbeats 800000 in
/-- The scheduled first-update event gives the paper's sharp loss cap once the
initialized post-kick field is at most `3/4`. The exact field-tail probability
is deliberately retained as the sole extra charge in this composition. -/
theorem eventually_paperScheduledFirstUpdateLoss_le_two_of_fieldTail
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (Dnet : ℕ)
    (fieldFailure : ℕ → ℝ)
    (hfieldTail : ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Dtail := (D + 1) + 5
      let Ksh := Dtail / 3 + 3 / 4
      let lambda := 2 * Ksh + 2
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      μ.real
        (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent target n r
          (etaKick n r expansion) (3 / 4)) ≤ fieldFailure n) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Dtail := (D + 1) + 5
      let δ := logarithmicTailTolerance n Dtail
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let degree := analyticCurveNetTaylorDegree (38 + 0 + 1 + Dnet + 2) n
      let mesh := analyticCurveNetPolynomialGridParameter (38 + 0 + 2) n
      let sourceCount := n ^ 25 - 1
      let epsilon := postKickMixedRenewalHoeffdingAccuracy n
      let Ksh := Dtail / 3 + 3 / 4
      let lambda := 2 * Ksh + 2
      let expansion := (Real.log (n : ℝ)) ^ lambda
      let step := postKickMixedAnalyticCurveCanonicalStep
        target n r mesh B B W B expansion
      let residualCap := B + ‖target.evalL2‖ +
        Real.sqrt (2 * (Dtail + 3) * Real.log (Real.log (n : ℝ)) + 2)
      let Kkick := Dtail / 3 + 3 / 8
      let u := logarithmicTailTolerance n Kkick / 40
      let q := u ^ 2
      let envelopeN := n ^ 2
      let envelopeFailure := initializationInitialCurveEnvelopeFailureAllocation n Dtail
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold envelopeN r
        initializationInitialCurveEnvelopeMeshOrders.card 11 envelopeFailure
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r envelopeFailure
      let anchorBound := initializationHiddenZeroTaylorThreshold r envelopeFailure
      let envelope := initializationInitialCurveEnvelopeGoodEvent n r envelopeN
        nodeBound energyBound anchorBound
      let entryEvent :=
        (initializationExactResidualL2CapEvent n r target residualCap ∩
          initializationPostKickMixedNetScoreGoodEvent target n r degree mesh
            sourceCount B B W B step epsilon expansion q) ∩ envelope
      let fieldGood :=
        (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent target n r
          (etaKick n r expansion) (3 / 4))ᶜ
      let μ : Measure (InitializationCoordinate n r → ℝ) :=
        initializationProbabilitySpace n r
      μ.real (entryEvent ∩ fieldGood)ᶜ ≤
          logarithmicTailTolerance n D + fieldFailure n ∧
        ∀ etaInfinity z, z ∈ entryEvent ∩ fieldGood →
          initializedMMNNPostEntryLoss target (etaKick n r expansion)
            etaInfinity z 0 ≤ 2 := by
  have hDtail : 0 ≤ (D + 1) + 5 := by linarith
  have hentry := eventually_paperScheduledFirstUpdateCorrection_on_entryEvent
    target htarget (R := R) (D := D) hR hD Dnet
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_one_eighth
    (R := R) (D := (D + 1) + 5) hDtail
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (3 : ℝ))
  filter_upwards [hentry, hfieldTail, hB, hlog, eventually_ge_atTop (2 : ℕ)]
    with n hentryN hfieldN hBN hlogN hn2
  dsimp only at hentryN hfieldN hBN ⊢
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let Dtail := (D + 1) + 5
  let δ := logarithmicTailTolerance n Dtail
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let degree := analyticCurveNetTaylorDegree (38 + 0 + 1 + Dnet + 2) n
  let mesh := analyticCurveNetPolynomialGridParameter (38 + 0 + 2) n
  let sourceCount := n ^ 25 - 1
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  let Ksh := Dtail / 3 + 3 / 4
  let lambda := 2 * Ksh + 2
  let expansion := ell ^ lambda
  let step := postKickMixedAnalyticCurveCanonicalStep target n r mesh B B W B expansion
  let residualCap := B + ‖target.evalL2‖ +
    Real.sqrt (2 * (Dtail + 3) * Real.log ell + 2)
  let Kkick := Dtail / 3 + 3 / 8
  let u := logarithmicTailTolerance n Kkick / 40
  let q := u ^ 2
  let envelopeN := n ^ 2
  let envelopeFailure := initializationInitialCurveEnvelopeFailureAllocation n Dtail
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold envelopeN r
    initializationInitialCurveEnvelopeMeshOrders.card 11 envelopeFailure
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r envelopeFailure
  let anchorBound := initializationHiddenZeroTaylorThreshold r envelopeFailure
  let envelope := initializationInitialCurveEnvelopeGoodEvent n r envelopeN
    nodeBound energyBound anchorBound
  let entryEvent :=
    (initializationExactResidualL2CapEvent n r target residualCap ∩
      initializationPostKickMixedNetScoreGoodEvent target n r degree mesh
        sourceCount B B W B step epsilon expansion q) ∩ envelope
  let fieldTail := initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
    target n r (etaKick n r expansion) (3 / 4)
  let fieldGood := fieldTailᶜ
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hentryProb : μ.real entryEventᶜ ≤ logarithmicTailTolerance n D := hentryN.1
  have hfieldProb : μ.real fieldTail ≤ fieldFailure n := by
    simpa only [r, Dtail, Ksh, lambda, expansion, μ, fieldTail] using hfieldN
  have hjoint : μ.real (entryEvent ∩ fieldGood)ᶜ ≤
      logarithmicTailTolerance n D + fieldFailure n := by
    rw [compl_inter, compl_compl]
    exact (measureReal_union_le _ _).trans (add_le_add hentryProb hfieldProb)
  have htargetL2 : ‖target.evalL2‖ ≤ 1 := by
    rw [RealTrigPolynomial.norm_evalL2_eq_one_of_populationNormSq_eq_one target htarget]
  have hlogN' : 3 ≤ ell := by simpa only [ell, Function.comp_apply] using hlogN
  have hellOne : 1 ≤ ell := by linarith [hlogN']
  have htailOne : logarithmicTailTolerance n D ≤ 1 := by
    change ell ^ (-D) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos hellOne (by linarith)
  have hcorrection := hentryN.2.1
  refine ⟨?_, ?_⟩
  · simpa only [fieldGood, fieldTail, μ, entryEvent, r, Dtail, δ, B, W, degree,
      mesh, sourceCount, epsilon, expansion, step, residualCap, Kkick, u, q,
      envelopeN, envelopeFailure, nodeBound, energyBound, anchorBound] using hjoint
  · intro etaInfinity z hz
    rcases hz with ⟨hzEntry, hzField⟩
    have hn : n ≠ 0 := by omega
    have hfull : z ∈ fullEntryEvent n r B B W B := by
      rcases hzEntry with ⟨⟨_, hnetScore⟩, _⟩
      rcases hnetScore with ⟨hnet, _⟩
      exact hnet.1
    have htargetBias :
        ‖initializationPostFirstKickTargetBiasResidual target z‖ ≤ 9 / 8 :=
      RealTrigPolynomial.norm_initializationPostFirstKickTargetBiasResidual_le_of_normalized
        target B B W B (by simpa only [r, Dtail, δ, B] using hBN) htargetL2 z hfull
    have hinitialized :
        ‖initializationPostFirstKickOutputInitialAmplitudeField target
            (etaKick n r expansion) z‖ ≤ 3 / 4 := by
      have hnotTail : z ∉ fieldTail := by
        simpa only [fieldGood, mem_compl_iff] using hzField
      have hnotThreshold : ¬ (3 / 4 : ℝ) <
          ‖initializationPostFirstKickOutputInitialAmplitudeField target
            (etaKick n r expansion) z‖ := by
        simpa only [r, ell, Dtail, Ksh, lambda, expansion, fieldTail,
          initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent,
          mem_ofPred_eq] using hnotTail
      exact le_of_not_gt hnotThreshold
    have hcorrectionSmall :
        ‖initializationPostFirstKickOutputBiasCorrection target
            (etaKick n r expansion) z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target
            (etaKick n r expansion) z‖ ≤ 1 / 8 := by
      have hsqrt : Real.sqrt (logarithmicTailTolerance n D) ≤ 1 := by
        calc
          _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt htailOne
          _ = 1 := Real.sqrt_one
      calc
        _ ≤ Real.sqrt (logarithmicTailTolerance n D) / 96 := hcorrection z hzEntry
        _ ≤ 1 / 96 := div_le_div_of_nonneg_right hsqrt (by norm_num)
        _ ≤ 1 / 8 := by norm_num
    exact initializedMMNNPostEntryLoss_zero_le_two_of_component_norms
      target hn (etaKick n r expansion) etaInfinity z htargetBias hinitialized
        hcorrectionSmall

#print axioms eventually_paperScheduledFirstUpdateCorrection_on_entryEvent
#print axioms eventually_paperScheduledFirstUpdateLoss_le_two_of_fieldTail

/-- One extra confidence power absorbs the calibrated prefactor. This exposes
the literal interval point-score event without auxiliary determinant parameters. -/
theorem eventually_measureReal_uniformPointScore_compl_le_logTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let u := logarithmicTailTolerance n ((D + 1) / 3 + 3 / 8) / 40
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2))ᶜ ≤
          logarithmicTailTolerance n D := by
  obtain ⟨d, delta, rho, sourceN, hd, hsourceN, hdelta, hdeltaOne, hrho, hscore⟩ :=
    exists_eventually_measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_paperRate
      hR (show 0 ≤ D + 1 by linarith) target htarget
  have hscale := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (100 * (D + 27)) D (by positivity)
  filter_upwards [hscore, hscale] with n hscore hscale
  dsimp only at hscore ⊢
  have hbound : 100 * (D + 1 + 26) * logarithmicTailTolerance n (D + 1) ≤
      logarithmicTailTolerance n D := by
    simpa only [show D + 1 + 26 = D + 27 by ring] using hscale.le
  exact hscore.trans hbound

#print axioms eventually_measureReal_uniformPointScore_compl_le_logTail

/-- The existing physical envelope gives the normalized initial-point event
needed by both sides of the frozen-high old/new geometry. -/
theorem eventually_measureReal_initialPointEnvelope_compl_le_logTail
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let s := (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ∀ y ∈ Icc (-1 : ℝ) 1,
          ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
            (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) ≤ s}ᶜ ≤
        logarithmicTailTolerance n D := by
  have hschedule := eventually_initializationInitialCurveEnvelopeRenewalSchedule hR hD
  have hrank := (tendsto_logarithmicHiddenRank_atTop hR).eventually (eventually_ge_atTop 1)
  filter_upwards [hschedule, hrank, eventually_ge_atTop 2] with n hschedule hrank hn
  dsimp only at hschedule ⊢
  let r := logarithmicHiddenRank R n
  let N := n ^ 2
  let delta := initializationInitialCurveEnvelopeFailureAllocation n D
  let node := initializationUnitIntervalMeshEnergyNodeThreshold N r
    initializationInitialCurveEnvelopeMeshOrders.card 11 delta
  let energy := initializationUnitIntervalMeshEnergyRowThreshold n r delta
  let anchor := initializationHiddenZeroTaylorThreshold r delta
  let envelope := initializationInitialCurveEnvelopeGoodEvent n r N node energy anchor
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hrreal : 1 ≤ (r : ℝ) := by exact_mod_cast hrank
  have hdelta : 0 < delta := by
    dsimp [delta, initializationInitialCurveEnvelopeFailureAllocation]; positivity
  have hdeltaOne : delta ≤ 1 := by
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hnreal
      (show -(D + 8) ≤ 0 by linarith)
    dsimp [delta, initializationInitialCurveEnvelopeFailureAllocation]
    linarith
  have henergy : 0 ≤ energy :=
    initializationUnitIntervalMeshEnergy_rowThreshold_nonneg n r
      (by omega) (by dsimp [r]; omega) hdelta (hdeltaOne.trans (by nlinarith))
  have hbad : {z | ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) ≤
          (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4)}ᶜ ⊆ envelopeᶜ := by
    intro z hz henv
    apply hz
    intro y hy
    have hpoint := initializationInitialCurveEnvelopeGoodEvent_norm_hiddenCurvePointEuclideanVector_le
      (by dsimp [N]; positivity) (by dsimp [r]; omega) henergy
      (show 0 ≤ anchor by dsimp [anchor, initializationHiddenZeroTaylorThreshold]; positivity)
      (show 0 ≤ node by
        dsimp [node, initializationUnitIntervalMeshEnergyNodeThreshold]; positivity)
      henv hy
    have hroot : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 (by linarith)
    apply (div_le_iff₀ hroot).2
    exact hpoint.trans (by
      simpa only [mul_comm, N, Nat.cast_pow] using
        mul_le_mul_of_nonneg_left hschedule.2.2.1 (Real.sqrt_nonneg (r : ℝ)))
  exact (measureReal_mono hbad).trans hschedule.2.1

#print axioms eventually_measureReal_initialPointEnvelope_compl_le_logTail

/-- The literal sample events supplying frozen-high renewal geometry. The
definition contains no abstract geometric or probabilistic certificate. -/
noncomputable def initializationFrozenHighRenewalGeometrySampleGoodEvent
    (target : RealTrigPolynomial) (R D : ℝ) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let Ksh := (D + 1) / 3 + 3 / 4
  let u := logarithmicTailTolerance n ((D + 1) / 3 + 3 / 8) / 40
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
    ((n : ℝ) ^ (-(D + 5)))
  ((initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2) ∩
    {z | ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) ≤
          (Real.log (n : ℝ)) ^ Ksh}) ∩
    ((fullEntryEvent n r B B W B ∩
      (initializationActualStrictHighSourceTailEvent n r M tau H)ᶜ) ∩
      (initializationActualStrictComplementSourceTailEvent n r M tau C)ᶜ)) ∩
    (exactKickPointH10ScheduledChordFailureEvent n r threshold Ksh target)ᶜ

/-- The point-score, initialized envelope, source-radius and H10 events have
a single unconditional inverse-logarithmic failure budget. -/
theorem eventually_measureReal_frozenHighRenewalGeometrySampleGood_compl_le_logTail
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
        (initializationFrozenHighRenewalGeometrySampleGoodEvent target R D n)ᶜ ≤
        100 * (D + 26) * logarithmicTailTolerance n D := by
  have hscore := eventually_measureReal_uniformPointScore_compl_le_logTail hR hD target htarget
  have hinitial := eventually_measureReal_initialPointEnvelope_compl_le_logTail
    (R := R) (D := D + 1) (by linarith) (by linarith)
  have hsource := eventually_measure_strictReferenceSourceGood_compl_le_canonicalLedger hR hD
  have hH10 := eventually_measureReal_exactKickPointH10ScheduledChordFailureEvent_le
    (R := R) (D := D + 5) (K := (D + 1) / 3 + 3 / 4)
    hR (by linarith) (by linarith) target htarget
  have hpoly := eventually_const_div_width_lt_logarithmicTailTolerance 2 D
  have hmarkov := eventually_renewalScaleCutoffMarkovCharge_le_half_logTail D
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hscore, hinitial, hsource, hH10, hpoly, hmarkov, hlog,
    eventually_ge_atTop 2] with n hscore hinitial hsource hH10 hpoly hmarkov hlog hn
  dsimp only at hscore hinitial hsource hH10 ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let t := logarithmicTailTolerance n D
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let Ksh := (D + 1) / 3 + 3 / 4
  let u := logarithmicTailTolerance n ((D + 1) / 3 + 3 / 8) / 40
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
    ((n : ℝ) ^ (-(D + 5)))
  let scoreGood := initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2)
  let initialGood : Set (InitializationCoordinate n r → ℝ) := {z | ∀ y ∈ Icc (-1 : ℝ) 1,
    ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
      (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ) ≤ (Real.log (n : ℝ)) ^ Ksh}
  let sourceGood := (fullEntryEvent n r B B W B ∩
    (initializationActualStrictHighSourceTailEvent n r M tau H)ᶜ) ∩
    (initializationActualStrictComplementSourceTailEvent n r M tau C)ᶜ
  let upperGood := (exactKickPointH10ScheduledChordFailureEvent n r threshold Ksh target)ᶜ
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let p := (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20)
  have hq : 0 < q := logarithmicTailTolerance_pos (by omega) (D + 5)
  have ht : 0 ≤ t := (logarithmicTailTolerance_pos (by omega) D).le
  have hqle : q ≤ t :=
    logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
  have hinitial' : μ.real initialGoodᶜ ≤ t :=
    hinitial.trans (logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith))
  have hsource' : μ.real sourceGoodᶜ ≤ 3 * q + p := by
    simpa only [Measure.real, μ, sourceGood, r, q, B, W, M, tau, H, C, p,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * q + p)] using
        ENNReal.toReal_mono (by finiteness) hsource
  have hH10' : μ.real upperGoodᶜ ≤
      100 * (D + 25) * q + 2 * ((n : ℝ) ^ (D + 5))⁻¹ + q := by
    simpa only [μ, upperGood, r, threshold, Ksh, q, compl_compl,
      show D + 5 + 20 = D + 25 by ring] using hH10
  have hpoly' : 2 * ((n : ℝ) ^ (D + 5))⁻¹ ≤ t := by
    calc
      _ = 2 * (n : ℝ) ^ (-(D + 5)) := by rw [Real.rpow_neg (Nat.cast_nonneg n)]
      _ ≤ 2 * (n : ℝ) ^ (-1 : ℝ) := by
        gcongr
        · exact_mod_cast (show 1 ≤ n by omega)
        · linarith
      _ = 2 / (n : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ t := hpoly.le
  have hp : p ≤ t / 2 := hmarkov
  have hweighted : 100 * (D + 25) * q ≤ 100 * (D + 25) * t :=
    mul_le_mul_of_nonneg_left hqle (by positivity)
  change μ.real (((scoreGood ∩ initialGood) ∩ sourceGood) ∩ upperGood)ᶜ ≤ _
  rw [compl_inter, compl_inter, compl_inter]
  calc
    _ ≤ ((μ.real scoreGoodᶜ + μ.real initialGoodᶜ) + μ.real sourceGoodᶜ) +
        μ.real upperGoodᶜ :=
      (measureReal_union_le _ _).trans
        (add_le_add ((measureReal_union_le _ _).trans
          (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)
    _ ≤ ((t + t) + (3 * q + p)) +
        (100 * (D + 25) * q + 2 * ((n : ℝ) ^ (D + 5))⁻¹ + q) :=
      add_le_add (add_le_add (add_le_add hscore hinitial') hsource') hH10'
    _ ≤ 100 * (D + 26) * t := by nlinarith

#print axioms eventually_measureReal_frozenHighRenewalGeometrySampleGood_compl_le_logTail

/-- The concrete geometric event uses a quadratic-log separation margin.
Its shell, kick, population-margin and renewal-prefactor inequalities are
all eventual scalar consequences, not additional geometric assumptions. -/
theorem eventually_frozenHighRenewalGeometry_shellScalars
    {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let Ksh := (D + 1) / 3 + 3 / 4
      let lambda := 2 * Ksh + 2
      let s := ell ^ Ksh
      let Lambda := ell ^ lambda
      let u := logarithmicTailTolerance n ((D + 1) / 3 + 3 / 8) / 40
      let c := Lambda / (4 * s ^ 2)
      let U := 2 * s + Lambda * (3 * s) + 2
      2 ≤ s ∧ 8 * s ^ 2 ≤ Lambda ∧
        Lambda / s ≤ Real.sqrt ((r : ℝ) * Lambda ^ 2 * u ^ 2) /
          Real.sqrt (r : ℝ) ∧
        0 < c ∧ 5000 * ell ≤ 36 * c ^ 2 ∧
        U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2 := by
  let Ksh := (D + 1) / 3 + 3 / 4
  let Kkick := (D + 1) / 3 + 3 / 8
  let lambda := 2 * Ksh + 2
  have hKsh : 0 < Ksh := by dsimp [Ksh]; linarith
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hslarge := ((tendsto_rpow_atTop hKsh).comp hlog).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hgaplarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
    hlog).eventually (eventually_ge_atTop (40 : ℝ))
  have hswidth := eventually_abs_log_rpow_le_width Ksh
  have hprodwidth := eventually_abs_log_rpow_le_width (lambda + Ksh)
  have hrank := (tendsto_logarithmicHiddenRank_atTop hR).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hslarge, hgaplarge, hswidth, hprodwidth, hrank,
    hlog.eventually (eventually_ge_atTop (20 : ℝ)), eventually_ge_atTop (2 : ℕ)]
    with n hs hgap hsw hpw hr hnlog hn
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let s := ell ^ Ksh
  let Lambda := ell ^ lambda
  let u := logarithmicTailTolerance n Kkick / 40
  have hell : 0 < ell := by dsimp [ell]; linarith
  have hspos : 0 < s := Real.rpow_pos_of_pos hell _
  have hLpos : 0 < Lambda := Real.rpow_pos_of_pos hell _
  have hu : 0 ≤ u := by dsimp [u, logarithmicTailTolerance]; positivity
  have hsplit : Lambda = s ^ 2 * ell ^ 2 := by
    have hsq : s ^ 2 = ell ^ (2 * Ksh) := by
      dsimp only [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hell.le]
      congr 1
      ring
    rw [hsq, ← Real.rpow_two, ← Real.rpow_add hell]
  have hL : 8 * s ^ 2 ≤ Lambda := by
    rw [hsplit]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (by nlinarith : (8 : ℝ) ≤ ell ^ 2) (sq_nonneg s)
  have hus : 1 ≤ u * s := by
    have heq : u * s = ell ^ (3 / 8 : ℝ) / 40 := by
      dsimp [u, logarithmicTailTolerance, s]
      rw [div_mul_eq_mul_div, ← Real.rpow_add hell]
      congr 2
      dsimp [Kkick, Ksh]
      ring
    rw [heq]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 40)).2 (by simpa using hgap)
  have hcore : Lambda / s ≤ Lambda * u := by
    apply (div_le_iff₀ hspos).2
    nlinarith [mul_le_mul_of_nonneg_left hus hLpos.le]
  have hroot : Real.sqrt ((r : ℝ) * Lambda ^ 2 * u ^ 2) =
      Real.sqrt (r : ℝ) * Lambda * u := by
    have heq : (r : ℝ) * Lambda ^ 2 * u ^ 2 =
        (Real.sqrt (r : ℝ) * Lambda * u) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    rw [heq, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hrroot : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr)
  have hkick : Lambda / s ≤ Real.sqrt ((r : ℝ) * Lambda ^ 2 * u ^ 2) /
      Real.sqrt (r : ℝ) := by
    rw [hroot, mul_assoc, mul_div_cancel_left₀ _ hrroot.ne']
    exact hcore
  have hc : Lambda / (4 * s ^ 2) = ell ^ 2 / 4 := by
    rw [hsplit]
    field_simp
  have hmargin : 5000 * ell ≤ 36 * (Lambda / (4 * s ^ 2)) ^ 2 := by
    rw [hc]
    have hcube : (20 : ℝ) ^ 3 ≤ ell ^ 3 := pow_le_pow_left₀ (by norm_num) hnlog 3
    have hfour : ell * ell ^ 3 = ell ^ 4 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hcube hell.le]
  have hswidth' : s ≤ (n : ℝ) := le_trans (le_abs_self s) hsw
  have hprodwidth' : Lambda * s ≤ (n : ℝ) := by
    rw [show Lambda * s = ell ^ (lambda + Ksh) by
      exact (Real.rpow_add hell lambda Ksh).symm]
    exact le_trans (le_abs_self _) hpw
  have hrootOne : 1 ≤ Real.sqrt (r : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r by exact_mod_cast hr)
  have hprefactor : (2 * s + Lambda * (3 * s) + 2) /
      (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 6 * Real.sqrt (r : ℝ))).2
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_left hrootOne (sq_nonneg (n : ℝ))]
  exact ⟨hs, hL, hkick, by rw [hc]; positivity, hmargin, hprefactor⟩

#print axioms eventually_frozenHighRenewalGeometry_shellScalars

/-- The literal frozen-high candidate tail on the selected kick schedule.
All geometry and sample-event failure inputs of the renewal theorem are
discharged by the concrete point-score, H10, envelope and source events. -/
theorem eventually_measure_frozenHighCandidateField_bad_le_concreteGeometryBudget
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let lambda := 2 * ((D + 1) / 3 + 3 / 4) + 2
      let expansion := (Real.log (n : ℝ)) ^ lambda
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | (n : ℝ) ^ (-(1 : ℝ) / 400) <
          ‖initializationPostKickFrozenHighCandidateField target (n := n) (r := r) (M := M)
            (etaKick n r expansion) tau z‖} ≤
        ENNReal.ofReal (100 * (D + 26) * logarithmicTailTolerance n D +
          (q + ((n : ℝ) ^ (20 : ℝ))⁻¹ +
            Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) + ENNReal.ofReal (q / 4) := by
  let Ksh := (D + 1) / 3 + 3 / 4
  let lambda := 2 * Ksh + 2
  have hprob := eventually_measureReal_frozenHighRenewalGeometrySampleGood_compl_le_logTail
    hR hD target htarget
  have hscalar := eventually_frozenHighRenewalGeometry_shellScalars (by linarith : 0 < R) hD
  have hlower := eventually_frozenHigh_oldNewSeparation_of_pointScore_and_sourceBounds
    target lambda hR hD
  have hupper := eventually_frozenHigh_oldNewDistance_upper_of_H10_and_sourceBounds
    target htarget lambda Ksh hR hD
  have hcandidate := eventually_measure_frozenHighCandidateField_bad_le_fixedAmbientBudget
    target Dnet (lambda := lambda) hR hD
  filter_upwards [hprob, hscalar, hlower, hupper, hcandidate,
    eventually_ge_atTop (2 : ℕ)] with n hprob hscalar hlower hupper hcandidate hn
  dsimp only at hscalar hlower hupper hcandidate ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let ell := Real.log (n : ℝ)
  let s := ell ^ Ksh
  let Lambda := ell ^ lambda
  let u := logarithmicTailTolerance n ((D + 1) / 3 + 3 / 8) / 40
  let c := Lambda / (4 * s ^ 2)
  let U := 2 * s + Lambda * (3 * s) + 2
  let good := initializationFrozenHighRenewalGeometrySampleGoodEvent target R D n
  let failure := 100 * (D + 26) * logarithmicTailTolerance n D
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hfailure : 0 ≤ failure := by
    dsimp [failure]
    exact mul_nonneg (by positivity) (logarithmicTailTolerance_pos (by omega) D).le
  have hledger : μ goodᶜ ≤ ENNReal.ofReal failure := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hprob
  rcases hscalar with ⟨hs, hLambda, hkick, hc, hmargin, hprefactor⟩
  have htail := hcandidate Set.univ MeasurableSet.univ good failure hfailure hledger
    c U hc hprefactor hmargin
  apply le_trans (b := μ {z | nonAmplitudeEnvironmentTuple n r z ∈ Set.univ ∧
    (n : ℝ) ^ (-(1 : ℝ) / 400) <
      ‖initializationPostKickFrozenHighCandidateField target (n := n) (r := r) (M := M)
        (etaKick n r Lambda) tau z‖})
  · exact measure_mono (by intro z hz; exact ⟨Set.mem_univ _, hz⟩)
  · apply htail
    intro z _ hz _ _
    change z ∈ initializationFrozenHighRenewalGeometrySampleGoodEvent target R D n at hz
    rcases hz with ⟨⟨⟨hscore, hinitial⟩, ⟨⟨hentry, hhigh⟩, hcomplement⟩⟩, hH10⟩
    have hhigh' : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ H := by
      apply le_of_lt
      apply lt_of_not_ge
      exact hhigh
    have hcomplement' : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ C := by
      apply le_of_lt
      apply lt_of_not_ge
      exact hcomplement
    have hlo := hlower z hentry (u ^ 2) Lambda s (sq_nonneg u)
      hscore hs hLambda hkick hinitial hhigh' hcomplement'
    have hup := hupper z hentry s hinitial hhigh' hcomplement' hH10
    let high := (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
    let frozen := initializationPostFirstKickStrictFrozenHighSample
      (nonAmplitudeEnvironmentTuple n r z) high
    have hnorm (x y : ℝ) :
        ‖hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
            (initializationPostFirstKickStrictFrozenHighParameters target (etaKick n r Lambda)
              (nonAmplitudeEnvironmentTuple n r z) high) x -
          hiddenCurvePointEuclideanVector (decodeInitialization frozen).1
            (decodeInitialization frozen).2 y‖ =
        Real.sqrt (∑ i,
          (initializationPostFirstKickHiddenCurveContinuousMap target Lambda frozen x i -
            initializationInitialHiddenCurveContinuousMap frozen y i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [hiddenCurvePointEuclideanVector, Real.norm_eq_abs, sq_abs,
        initializationPostFirstKickStrictFrozenHighParameters,
        initializationPostFirstKickHiddenCurveContinuousMap,
        initializationInitialHiddenCurveContinuousMap, hiddenCurve, frozen]
    change (∀ xy : deterministicTubeRenewalSourceSquare,
      c ≤ Real.sqrt (∑ i,
        (initializationPostFirstKickHiddenCurveContinuousMap target Lambda frozen xy.1.1 i -
          initializationInitialHiddenCurveContinuousMap frozen xy.2.1 i) ^ 2) / Real.sqrt (r : ℝ)) ∧
      (∀ xy : deterministicTubeRenewalSourceSquare,
        Real.sqrt (∑ i,
          (initializationPostFirstKickHiddenCurveContinuousMap target Lambda frozen xy.1.1 i -
            initializationInitialHiddenCurveContinuousMap frozen xy.2.1 i) ^ 2) /
          Real.sqrt (r : ℝ) ≤ U)
    constructor
    · intro xy
      rw [← hnorm]
      exact hlo xy.1.1 xy.1.2 xy.2.1 xy.2.2
    · intro xy
      rw [← hnorm]
      have hLambda0 : 0 ≤ (Real.log (n : ℝ)) ^ lambda :=
        Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) _
      simpa only [abs_of_nonneg hLambda0] using hup xy.1.1 xy.1.2 xy.2.1 xy.2.2

#print axioms eventually_measure_frozenHighCandidateField_bad_le_concreteGeometryBudget

/-- The candidate estimate transfers to the actual strict-high field with
one scheduled comparison charge and twice the candidate radius. -/
theorem eventually_measure_actualStrictHighField_bad_le_concreteGeometryBudget
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let lambda := 2 * ((D + 1) / 3 + 3 / 4) + 2
      let expansion := (Real.log (n : ℝ)) ^ lambda
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | 2 * (n : ℝ) ^ (-(1 : ℝ) / 400) <
          ‖initializationPostFirstKickOutputStrictHighField target (n := n) (r := r) (M := M)
            (etaKick n r expansion) tau z‖} ≤
        ENNReal.ofReal (100 * (D + 26) * logarithmicTailTolerance n D +
          (q + ((n : ℝ) ^ (20 : ℝ))⁻¹ +
            Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) +
          ENNReal.ofReal (q / 4) + ENNReal.ofReal (logarithmicTailTolerance n D) := by
  let lambda := 2 * ((D + 1) / 3 + 3 / 4) + 2
  have hcandidate := eventually_measure_frozenHighCandidateField_bad_le_concreteGeometryBudget
    target htarget Dnet hR hD
  have htransfer := eventually_strictHighField_tail_le_candidate_add_logTail
    target lambda hR hD
  filter_upwards [hcandidate, htransfer] with n hcandidate htransfer
  dsimp only at hcandidate htransfer ⊢
  have htail := htransfer Set.univ Set.univ ((n : ℝ) ^ (-(1 : ℝ) / 400)) _
    (by intro z _; exact Set.mem_univ _) (by
      simpa only [Set.mem_univ, true_and] using hcandidate)
  simpa only [Set.inter_univ, ← two_mul] using htail

#print axioms eventually_measure_actualStrictHighField_bad_le_concreteGeometryBudget

/-- The polynomial and Bernstein width charges in fixed-ambient renewal
are eventually no larger than two elementary inverse-width charges. -/
theorem eventually_fixedAmbientRenewal_widthCharges_le_two_div_width :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ (20 : ℝ))⁻¹ +
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) ≤ 2 / (n : ℝ) := by
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 1
    (by norm_num : (0 : ℝ) < 1 / 5)).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left (4 : ℝ)
  filter_upwards [hsmall.eventuallyLE, eventually_ge_atTop (2 : ℕ)] with n hs hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hscale : 4 * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_one,
        abs_of_nonneg (Real.rpow_nonneg hnpos.le _)] using hs)
  have hexp : Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) ≤ 1 / (n : ℝ) := by
    calc
      _ ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hnpos, one_div]
  have hpoly : ((n : ℝ) ^ (20 : ℝ))⁻¹ ≤ 1 / (n : ℝ) := by
    rw [← one_div]
    apply one_div_le_one_div_of_le hnpos
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hnreal (by norm_num : (1 : ℝ) ≤ 20)
  calc
    _ ≤ 1 / (n : ℝ) + 1 / (n : ℝ) := add_le_add hpoly hexp
    _ = 2 / (n : ℝ) := by ring

#print axioms eventually_fixedAmbientRenewal_widthCharges_le_two_div_width

/-- A single inverse-logarithmic failure rate for the literal strict-high
field, with all geometric and renewal charges discharged. -/
theorem eventually_measure_actualStrictHighField_bad_le_logTail
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let lambda := 2 * ((D + 1) / 3 + 3 / 4) + 2
      let expansion := (Real.log (n : ℝ)) ^ lambda
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | 2 * (n : ℝ) ^ (-(1 : ℝ) / 400) <
          ‖initializationPostFirstKickOutputStrictHighField target (n := n) (r := r) (M := M)
            (etaKick n r expansion) tau z‖} ≤
        ENNReal.ofReal ((100 * (D + 26) + 4) * logarithmicTailTolerance n D) := by
  have htail := eventually_measure_actualStrictHighField_bad_le_concreteGeometryBudget
    target htarget Dnet hR hD
  have hwidth := eventually_fixedAmbientRenewal_widthCharges_le_two_div_width
  have hpoly := eventually_const_div_width_lt_logarithmicTailTolerance 2 D
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [htail, hwidth, hpoly, hlog, eventually_ge_atTop (2 : ℕ)]
    with n htail hwidth hpoly hlog hn
  dsimp only at htail ⊢
  let t := logarithmicTailTolerance n D
  let q := logarithmicTailTolerance n (D + 5)
  have ht : 0 ≤ t := (logarithmicTailTolerance_pos (by omega) D).le
  have hq : 0 ≤ q := (logarithmicTailTolerance_pos (by omega) (D + 5)).le
  have hqle : q ≤ t :=
    logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
  have hwidth' := hwidth.trans hpoly.le
  calc
    _ ≤ _ := htail
    _ ≤ ENNReal.ofReal ((100 * (D + 26) + 2) * t) +
        ENNReal.ofReal t + ENNReal.ofReal t :=
      add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (by nlinarith))
        (ENNReal.ofReal_le_ofReal (by linarith))) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) ht,
        ← ENNReal.ofReal_add (by positivity) ht]
      congr 1
      ring

#print axioms eventually_measure_actualStrictHighField_bad_le_logTail

/-- The literal frozen-high reference is installed on the concrete geometric
event. Its harmless enlarged source cap matches the already scheduled
Hilbert covariance error. The global inverse-ridge bound supplies only the
record's structural dimension field; readable local trace is still separate. -/
noncomputable def frozenHighRenewalGeometryReferenceCondition
    (target : RealTrigPolynomial) (R D : ℝ) (n : ℕ) (hn : n ≠ 0)
    (mu : ℝ) (hmu : 0 < mu) :
    let r := logarithmicHiddenRank R n
    let q := logarithmicTailTolerance n (D + 5)
    let B := fullEntryGaussianTrainableThreshold n r q
    let W := fullEntryGaussianOuterThreshold n r q
    let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
    let tau := renewalScalePositiveStrictCutoff n r M
    let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
    let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
    let expansion := (Real.log (n : ℝ)) ^ (2 * ((D + 1) / 3 + 3 / 4) + 2)
    InitializationPostFirstKickStrictReferenceCondition target (etaKick n r expansion) M tau
      mu hmu (initializationFrozenHighRenewalGeometrySampleGoodEvent target R D n) mu⁻¹
      (2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * C * (B + target.coefficientSum + 2 * ((H + C) + C) + C))))) := by
  dsimp only
  apply initializationPostFirstKickStrictReferenceConditionOfCandidate_of_sourceL2Bounds
    target hn _ _ mu hmu _ _ _ _ _ mu⁻¹
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  · intro z hz
    exact target.norm_initialResidualOffsetL2_le_fullEntry _ _ _ _ z hz.1.2.1.1
  · intro z hz
    have hhigh := hz.1.2.1.2
    simp only [Set.mem_compl_iff, initializationActualStrictHighSourceTailEvent,
      Set.mem_setOf_eq] at hhigh
    linarith [lt_of_not_ge hhigh,
      Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 : ℝ) / 10)]
  · intro z hz
    apply le_of_lt
    apply lt_of_not_ge
    exact hz.1.2.2
  · intro z hz k
    exact fullEntryEvent_decoded_outerWeight_row_sum_le _ _ _ _ z hz.1.2.1.1 k
  · intro e high
    exact initializationPostFirstKickStrictReferenceCandidate_effectiveDimension_le_inv
      target hn _ mu hmu e high

/-- The constructed reference makes no abstract feature-map choice. -/
theorem frozenHighRenewalGeometryReferenceCondition_referenceFeatureMap
    (target : RealTrigPolynomial) (R D : ℝ) (n : ℕ) (hn : n ≠ 0)
    (mu : ℝ) (hmu : 0 < mu) :
    (frozenHighRenewalGeometryReferenceCondition target R D n hn mu hmu).referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n (logarithmicHiddenRank R n)
          ((Real.log (n : ℝ)) ^ (2 * ((D + 1) / 3 + 3 / 4) + 2))) := by
  rfl

#print axioms frozenHighRenewalGeometryReferenceCondition
#print axioms frozenHighRenewalGeometryReferenceCondition_referenceFeatureMap

set_option maxHeartbeats 800000 in
/-- The actual smooth low-filter field has an unconditional inverse-log tail
on the selected kick schedule. Confidence and accuracy are independent; the
only extra scalar requirement is the paper's strict ridge-accuracy margin. -/
theorem eventually_measureReal_actualLowFilterField_bad_le_logTail
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) {R D Q zeta : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hQ : 0 < Q)
    (hmargin : zeta + ((D + 1) / 3 + 3 / 4) < (2 / 3 : ℝ) * Q) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let lambda := 2 * ((D + 1) / 3 + 3 / 4) + 2
      let Lambda := (Real.log (n : ℝ)) ^ lambda
      let mu := logarithmicTailTolerance n Q / Lambda
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | Real.sqrt (logarithmicTailTolerance n zeta) / 96 <
            ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval) (etaKick n r Lambda))
              chi mu (initializationPostFirstKickOutputInitialAmplitudeField
                target (etaKick n r Lambda) z)‖} ≤
          1000 * (D + 26) * logarithmicTailTolerance n D := by
  let Ksh := (D + 1) / 3 + 3 / 4
  let lambda := 2 * Ksh + 2
  have hKsh : 0 < Ksh := by dsimp [Ksh]; linarith
  have hprob := eventually_measureReal_frozenHighRenewalGeometrySampleGood_compl_le_logTail
    hR hD.le target htarget
  have hhigh := eventually_measure_actualStrictHighField_bad_le_logTail
    target htarget Dnet hR hD.le
  have hupper := eventually_measureReal_exactKickPointH10_finiteNetReferenceUpper_compl_le
    (K := Ksh / 2) (Ksh := Ksh) (lambda := lambda)
    hR hD (by positivity) (by linarith) (by dsimp [lambda]; linarith) target htarget
  have hcov := eventually_strictReferenceHilbertCovarianceError_le_half_logTail
    target lambda (Q + lambda) hR hD.le
  have hbudget :=
    eventually_initializationPostFirstKickSmoothLowFilter_component_budget_of_accuracy_margin_with_highFactor
      2 Q Ksh zeta hmargin
  have herror := eventually_measureReal_zeroCutoffStrictComplementFieldError_le_threeLogTail
    target hR hD.le lambda
  have hthreshold := eventually_projectedRowNet_threshold_le_half_div_power_failure
    R D (by linarith) hD
  have hgauss := eventually_exp_neg_mul_log_rpow_le_logTail (65 / 112)
    (lambda + Ksh + Q / 3) D (by norm_num) (by dsimp [lambda]; linarith)
  have hwidth := eventually_const_mul_width_neg_rpow_le_half_logTail 8 D D hD
  have hrank := (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
    (eventually_ge_atTop 25)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hprob, hhigh, hupper, hcov, hbudget, herror, hthreshold,
    hgauss, hwidth, hrank, hlog, eventually_ge_atTop (2 : ℕ)] with
    n hprob hhigh hupper hcov hbudget herror hthreshold hgauss hwidth hr hlog hn
  dsimp only at hhigh hupper hcov hbudget herror hthreshold ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let H := initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4)
  let C := (n : ℝ) ^ (-(1 : ℝ) / 10)
  let L := Real.log (n : ℝ)
  let Lambda := L ^ lambda
  let ell := L ^ Ksh
  let qRidge := logarithmicTailTolerance n Q
  let qThird := qRidge ^ ((1 : ℝ) / 3)
  let mu := qRidge / Lambda
  let eps := logarithmicTailTolerance n zeta
  let t := logarithmicTailTolerance n D
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r ((n : ℝ) ^ (-D))
  let referenceShell := initializationPostKickFiniteNetUpperReferenceShell (n := n) (r := r)
    target Lambda threshold
    (3 * Real.sqrt (r : ℝ) * Lambda * ell)
  let good := initializationFrozenHighRenewalGeometrySampleGoodEvent target R D n
  let shell := good ∩ (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau) ⁻¹'
    referenceShell
  let covarianceError := 2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |Lambda| *
    (2 * C * (B + target.coefficientSum + 2 * ((H + C) + C) + C))))
  let highFailure := (100 * (D + 26) + 4) * t
  let S := 5 * Lambda * ell / qThird
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hn0 : n ≠ 0 := by omega
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hLambda : 0 < Lambda := Real.rpow_pos_of_pos hL _
  have hqRidge : 0 < qRidge := logarithmicTailTolerance_pos (by omega) Q
  have hmu : 0 < mu := div_pos hqRidge hLambda
  have heps : 0 < eps := logarithmicTailTolerance_pos (by omega) zeta
  have ht : 0 ≤ t := (logarithmicTailTolerance_pos (by omega) D).le
  have hqThird : 0 < qThird := Real.rpow_pos_of_pos hqRidge _
  have hmuEq : mu = logarithmicTailTolerance n (Q + lambda) := by
    dsimp only [mu, qRidge, Lambda, L, logarithmicTailTolerance]
    rw [← Real.rpow_sub hL]
    congr 1
    ring
  have hsmall : covarianceError ≤ mu / 2 := by rw [hmuEq]; exact hcov
  let original := frozenHighRenewalGeometryReferenceCondition target R D n hn0 mu hmu
  let condition : InitializationPostFirstKickStrictReferenceCondition target (etaKick n r Lambda)
      M tau mu hmu shell mu⁻¹ covarianceError := {
    referenceFeatureMap := original.referenceFeatureMap
    measurable_referenceFeatureMap_apply := original.measurable_referenceFeatureMap_apply
    covarianceApproximation := fun z hz ↦ original.covarianceApproximation z hz.1
    effectiveDimension := original.effectiveDimension }
  have hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r Lambda) := rfl
  have hcube : qThird ^ 3 = qRidge := by
    dsimp only [qThird]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqRidge.le]
    norm_num
  have hell : 1 ≤ ell := Real.one_le_rpow hlog hKsh.le
  have hbalance : qThird ≤ Lambda * ell := by
    have hqOne : qRidge ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog (by linarith)
    have hthirdOne : qThird ≤ 1 := Real.rpow_le_one hqRidge.le hqOne (by norm_num)
    have hLambdaOne : 1 ≤ Lambda := Real.one_le_rpow hlog (by dsimp [lambda]; linarith)
    nlinarith
  have henergy := condition.measureReal_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_trace_exp
    (S := S) hn0 referenceShell
    (measurableSet_initializationPostKickFiniteNetUpperReferenceShell target Lambda threshold _)
    (fun z hz ↦ hz.2) (by
      intro e high heh
      rw [hreference]
      exact strictReferenceCandidate_complementTrace_half_le_five_scale_on_finiteNetShell
        hn0 hr target Lambda tau qRidge qThird Lambda ell threshold
        heh hthreshold hqRidge hqThird hcube hLambda hell hbalance)
  have hqInv : qRidge ^ (-(1 : ℝ) / 3) = qThird⁻¹ := by
    dsimp only [qThird]
    rw [show -(1 : ℝ) / 3 = -(1 / 3 : ℝ) by ring, Real.rpow_neg hqRidge.le]
  have hSrepr : 5 * Lambda * qRidge ^ (-(1 : ℝ) / 3) * ell = S := by
    rw [hqInv]
    dsimp only [S]
    ring
  have hscalar : 24 * (2 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
      6 * mu * S + 24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 ≤ eps / 96 ^ 2 := by
    have hb := hbudget mu Lambda (div_mul_cancel₀ qRidge hLambda.ne')
    change 24 * (2 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
      6 * mu * (5 * Lambda * qRidge ^ (-(1 : ℝ) / 3) * ell) +
        24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 ≤ eps / 96 ^ 2 at hb
    rw [hSrepr] at hb
    exact hb
  have hhighJoint : P ({z | 2 * (n : ℝ) ^ (-(1 : ℝ) / 400) <
      ‖initializationPostFirstKickOutputStrictHighField target (M := M)
        (etaKick n r Lambda) tau z‖} ∩ shell) ≤ ENNReal.ofReal highFailure :=
    (measure_mono Set.inter_subset_left).trans hhigh
  have herrorGlobal := herror mu hmu shell mu⁻¹ covarianceError condition hreference
  have herrorJoint : P.real (shell ∩ {z | 22 * (n : ℝ) ^ (-(1 : ℝ) / 400) <
      ‖initializationPostFirstKickStrictComplementFieldError condition z‖}) ≤ 3 * t :=
    (measureReal_mono Set.inter_subset_right).trans herrorGlobal
  intro chi hcut
  have hjoint := measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le_of_energy_charge
    condition hn0 hsmall heps chi hcut (2 * (n : ℝ) ^ (-(1 : ℝ) / 400))
    (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) S hscalar
    highFailure (3 * t) (Real.exp (-(13 / 112 : ℝ) * S))
    (by dsimp [highFailure]; positivity) hhighJoint herrorJoint henergy
  have hThirdEq : qThird = L ^ (-Q / 3) := by
    dsimp only [qThird, qRidge, logarithmicTailTolerance, L]
    rw [← Real.rpow_mul hL.le]
    congr 1
    ring
  have hS : S = 5 * L ^ (lambda + Ksh + Q / 3) := by
    dsimp only [S, Lambda, ell]
    rw [hThirdEq]
    calc
      _ = 5 * ((L ^ lambda * L ^ Ksh) / L ^ (-Q / 3)) := by ring
      _ = _ := by rw [← Real.rpow_add hL, ← Real.rpow_sub hL]; congr 2; ring
  have hgauss' : Real.exp (-(13 / 112 : ℝ) * S) ≤ t := by
    rw [hS, show -(13 / 112 : ℝ) * (5 * L ^ (lambda + Ksh + Q / 3)) =
      -(65 / 112 * L ^ (lambda + Ksh + Q / 3)) by ring]
    exact hgauss
  have hwidth' : 4 * (n : ℝ) ^ (-D) ≤ t := by linarith [hwidth]
  have hupper' : P.real ((initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau) ⁻¹'
      referenceShell)ᶜ ≤ (100 * (D + 20) + 4) * t := by
    rw [← Real.rpow_neg (Nat.cast_nonneg n)] at hupper
    exact hupper.trans (by nlinarith)
  have hshell : P.real shellᶜ ≤ (100 * (D + 26) + (100 * (D + 20) + 4)) * t := by
    dsimp only [shell]
    rw [compl_inter]
    exact ((measureReal_union_le _ _).trans (add_le_add hprob hupper')).trans_eq (by ring)
  let E : Set (InitializationCoordinate n r → ℝ) := {z | Real.sqrt eps / 96 <
    ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        (etaKick n r Lambda)) chi mu
      (initializationPostFirstKickOutputInitialAmplitudeField target (etaKick n r Lambda) z)‖}
  have hsub : E ⊆ shellᶜ ∪ (shell ∩ E) := by
    intro z hz
    by_cases hs : z ∈ shell
    · exact Or.inr ⟨hs, hz⟩
    · exact Or.inl hs
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hshell hjoint).trans (by dsimp [highFailure]; nlinarith))

#print axioms eventually_measureReal_actualLowFilterField_bad_le_logTail

/-- The physical kick exponent is aligned with the sharp first-update paper
schedule. A shifted confidence allocation absorbs the whole low-filter ledger
into one requested inverse-logarithmic charge. -/
theorem eventually_measureReal_actualLowFilterField_bad_le_paperRate
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) {R D Q zeta : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (hQ : 0 < Q)
    (hmargin : zeta + (((D + 1) + 5) / 3 + 3 / 4) < (2 / 3 : ℝ) * Q) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let lambda := 2 * (((D + 1) + 5) / 3 + 3 / 4) + 2
      let Lambda := (Real.log (n : ℝ)) ^ lambda
      let mu := logarithmicTailTolerance n Q / Lambda
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | Real.sqrt (logarithmicTailTolerance n zeta) / 96 <
            ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval) (etaKick n r Lambda))
              chi mu (initializationPostFirstKickOutputInitialAmplitudeField
                target (etaKick n r Lambda) z)‖} ≤ logarithmicTailTolerance n D := by
  have htail := eventually_measureReal_actualLowFilterField_bad_le_logTail
    target htarget Dnet (D := D + 5) (Q := Q) (zeta := zeta)
    hR (show 0 < D + 5 by linarith) hQ (by
      convert hmargin using 1 <;> ring)
  have hcharge := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (1000 * (D + 31)) D (by positivity)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [htail, hcharge, hlog] with n htail hcharge hlog
  dsimp only at htail ⊢
  simp only [show (D + 5) + 1 = (D + 1) + 5 by ring,
    show (D + 5) + 26 = D + 31 by ring] at htail
  intro chi hcut
  have hmono : logarithmicTailTolerance n (D + 5) ≤ logarithmicTailTolerance n (D + 1) :=
    logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
  have hbound := (htail chi hcut).trans
    (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1000 * (D + 31)))
  exact hbound.trans hcharge.le

#print axioms eventually_measureReal_actualLowFilterField_bad_le_paperRate

/-- Confidence reallocation gives the actual filtered initialized-output tail
at any larger kick exponent, without repeating the conditional Gaussian proof. -/
theorem eventually_measureReal_actualLowFilterField_bad_le_paperRate_of_largeKickExponent
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) {R D Q zeta lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (hQ : 0 < Q)
    (hlambda : 2 * (((D + 1) + 5) / 3 + 3 / 4) + 2 ≤ lambda)
    (hmargin : zeta + (lambda - 2) / 2 < (2 / 3 : ℝ) * Q) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Lambda := (Real.log (n : ℝ)) ^ lambda
      let mu := logarithmicTailTolerance n Q / Lambda
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | Real.sqrt (logarithmicTailTolerance n zeta) / 96 <
            ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval) (etaKick n r Lambda))
              chi mu (initializationPostFirstKickOutputInitialAmplitudeField
                target (etaKick n r Lambda) z)‖} ≤ logarithmicTailTolerance n D := by
  let confidence := D + (3 / 2 : ℝ) *
    (lambda - (2 * (((D + 1) + 5) / 3 + 3 / 4) + 2))
  have hconfidence : D ≤ confidence := by dsimp only [confidence]; linarith
  have hkick : 2 * (((confidence + 1) + 5) / 3 + 3 / 4) + 2 = lambda := by
    dsimp only [confidence]
    ring
  have hbase := eventually_measureReal_actualLowFilterField_bad_le_paperRate
    target htarget Dnet (D := confidence) (Q := Q) (zeta := zeta)
    hR (hD.trans hconfidence) hQ (by
      linarith [hkick])
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hbase, hlog] with n hn hell
  change 1 ≤ Real.log (n : ℝ) at hell
  dsimp only at hn ⊢
  rw [hkick] at hn
  intro chi hcut
  exact (hn chi hcut).trans
    (logarithmicTailTolerance_antitone_of_log_ge_one hell hconfidence)

#print axioms eventually_measureReal_actualLowFilterField_bad_le_paperRate_of_largeKickExponent

/-- The initialized-output tail at the same logarithmic ridge as the
all-target physical-shell estimate. The ridge identity is supplied internally. -/
theorem eventually_measureReal_actualLowFilterField_bad_le_normalizedShellRate
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) {R D K zeta lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hlambda : 2 * (((D + 1) + 5) / 3 + 3 / 4) + 2 ≤ lambda)
    (hmargin : zeta + (lambda - 2) / 2 < (2 / 3 : ℝ) * (lambda + 4 * K + 1)) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Lambda := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | Real.sqrt (logarithmicTailTolerance n zeta) / 96 <
            ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval) (etaKick n r Lambda))
              chi rho (initializationPostFirstKickOutputInitialAmplitudeField
                target (etaKick n r Lambda) z)‖} ≤ logarithmicTailTolerance n D := by
  have hbase := eventually_measureReal_actualLowFilterField_bad_le_paperRate_of_largeKickExponent
    target htarget Dnet (Q := lambda + 4 * K + 1) (zeta := zeta)
    hR hD (by linarith) hlambda hmargin
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hbase, hlog] with n hn hell
  change 1 ≤ Real.log (n : ℝ) at hell
  have hridge : logarithmicTailTolerance n (lambda + 4 * K + 1) /
      (Real.log (n : ℝ)) ^ lambda =
      (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1)) := by
    rw [logarithmicTailTolerance, ← Real.rpow_sub (by linarith : 0 < Real.log (n : ℝ))]
    congr 1
    ring
  dsimp only at hn ⊢
  simpa only [hridge] using hn

#print axioms eventually_measureReal_actualLowFilterField_bad_le_normalizedShellRate

/-- At the explicit shrinking covariance radius the canonical Gaussian
charge decays faster than every fixed inverse-logarithmic tolerance. -/
theorem eventually_sharpEntryGaussianCharge_inverseLogSq_le_logTail (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-(1 / (200 * Real.sqrt (11 * logarithmicTailTolerance n 2)))) ≤
        logarithmicTailTolerance n D := by
  have hcharge := eventually_exp_neg_mul_log_rpow_le_logTail
    (1 / (200 * Real.sqrt 11)) 1 D (by positivity) (by norm_num)
  filter_upwards [hcharge, eventually_gt_atTop (1 : ℕ)] with n hcharge hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hroot : Real.sqrt (11 * logarithmicTailTolerance n 2) =
      Real.sqrt 11 / Real.log (n : ℝ) := by
    unfold logarithmicTailTolerance
    rw [Real.rpow_neg hlog.le, Real.rpow_two, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 11),
      Real.sqrt_inv, Real.sqrt_sq hlog.le, div_eq_mul_inv]
  have hexponent : -(1 / (200 * Real.sqrt (11 * logarithmicTailTolerance n 2))) =
      -((1 / (200 * Real.sqrt 11)) * (Real.log (n : ℝ)) ^ (1 : ℝ)) := by
    rw [hroot, Real.rpow_one]
    field_simp
  rw [hexponent]
  exact hcharge

#print axioms eventually_sharpEntryGaussianCharge_inverseLogSq_le_logTail

set_option maxHeartbeats 800000 in
/-- The literal full initial-amplitude field at the actual first kick has
the fixed `3/4` norm cap with an unconditional inverse-logarithmic tail.
The covariance shell, Gaussian remainder, high field and comparison error
are all supplied by proved schedules, not retained as hypotheses. -/
theorem eventually_measureReal_actualInitialAmplitudeField_bad_le_logTail
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let lambda := 2 * ((D + 1) / 3 + 3 / 4) + 2
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent target n r
          (etaKick n r ((Real.log (n : ℝ)) ^ lambda)) (3 / 4)) ≤
        1000 * (D + 26) * logarithmicTailTolerance n D := by
  let lambda : ℝ := 2 * ((D + 1) / 3 + 3 / 4) + 2
  have hcovariance := eventually_measureReal_frozenReferenceCovarianceNorm_bad_le
    (lambda := lambda) hR hD.le (by dsimp [lambda]; linarith) target Dnet
  have hhigh := eventually_measure_actualStrictHighField_bad_le_logTail
    target htarget Dnet hR hD.le
  have herror := eventually_measureReal_zeroCutoffStrictComplementFieldError_le_threeLogTail
    target hR hD.le lambda
  have hgauss := eventually_sharpEntryGaussianCharge_inverseLogSq_le_logTail D
  have hcomponent := eventually_const_mul_width_neg_rpow_le_half_logTail
    288 (1 / 400) 0 (by norm_num)
  have hwidth := eventually_const_mul_width_neg_rpow_le_half_logTail
    (4 / 3) (1 / 20) D (by norm_num)
  have hrenewal := eventually_fixedAmbientRenewal_widthCharges_le_two_div_width
  have hwidth2 := eventually_const_mul_width_neg_rpow_le_half_logTail 2 1 D (by norm_num)
  have hrank := (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
    (eventually_gt_atTop 0)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (32 : ℝ))
  filter_upwards [hcovariance, hhigh, herror, hgauss, hcomponent, hwidth, hrenewal,
    hwidth2, hrank, hlog, eventually_ge_atTop (2 : ℕ)] with
    n hcovariance hhigh herror hgauss hcomponent hwidth hrenewal hwidth2 hrank hlog hn
  dsimp only at hcovariance hhigh herror ⊢
  change 32 ≤ Real.log (n : ℝ) at hlog
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let Lambda := (Real.log (n : ℝ)) ^ lambda
  let covBound := 11 * logarithmicTailTolerance n 2
  let mu := sharpEntryReferenceRidge covBound
  let t := logarithmicTailTolerance n D
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let environmentShell : Set (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) :=
    {eh | ‖finiteSourceFeatureCovariance
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r Lambda) eh.1 eh.2)‖ ≤ covBound}
  let environmentFailure := 10 * logarithmicTailTolerance n (D + 1) + 4 * q +
    (4 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 20) +
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))
  let highFailure := (100 * (D + 26) + 4) * t
  have hn0 : n ≠ 0 := by omega
  have hn1 : 1 < n := by omega
  have ht : 0 ≤ t := (logarithmicTailTolerance_pos hn1 D).le
  have hcovBound : 0 < covBound := by
    dsimp [covBound]
    exact mul_pos (by norm_num) (logarithmicTailTolerance_pos hn1 2)
  have hmu : 0 < mu := Real.sqrt_pos.mpr hcovBound
  let condition := frozenHighRenewalGeometryReferenceCondition target R D n hn0 mu hmu
  have hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r Lambda) := rfl
  have hsmall : covBound ≤ 1 / 64 := by
    have hlogPos : 0 < Real.log (n : ℝ) := by linarith
    dsimp [covBound, logarithmicTailTolerance]
    rw [Real.rpow_neg hlogPos.le, Real.rpow_two, ← one_div, mul_one_div]
    apply (div_le_iff₀ (sq_pos_of_pos hlogPos)).2
    nlinarith
  have hmeasurable : MeasurableSet environmentShell :=
    measurableSet_le
      (continuous_finiteSourceFeatureCovariance_strictReferenceCandidate
        target (etaKick n r Lambda)).norm.measurable measurable_const
  have hcoefficient : 2 * Real.sqrt (6 * Real.pi) + 1 ≤ (11 : ℝ) := by
    have hsqrt : Real.sqrt (6 * Real.pi) ≤ 5 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    linarith
  have henvironment : P {z | initializationActualStrictEnvironmentHigh (n := n) (r := r)
      M tau z ∉ environmentShell} ≤ ENNReal.ofReal environmentFailure := by
    have hsub : {z | initializationActualStrictEnvironmentHigh (n := n) (r := r)
        M tau z ∉ environmentShell} ⊆ {z | let eh :=
          initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z
        (2 * Real.sqrt (6 * Real.pi) + 1) * logarithmicTailTolerance n 2 <
          ‖finiteSourceFeatureCovariance
            (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
              (etaKick n r Lambda) eh.1 eh.2)‖} := by
      intro z hz
      have hlt : covBound < ‖finiteSourceFeatureCovariance
          (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
            (etaKick n r Lambda)
            (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
            (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)‖ :=
        lt_of_not_ge hz
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcoefficient
        (logarithmicTailTolerance_pos hn1 2).le) hlt
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans hcovariance)
  have hhighJoint : P ({z | 2 * (n : ℝ) ^ (-(1 : ℝ) / 400) <
      ‖initializationPostFirstKickOutputStrictHighField target (M := M)
        (etaKick n r Lambda) tau z‖} ∩
      {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
        environmentShell}) ≤ ENNReal.ofReal highFailure :=
    (measure_mono inter_subset_left).trans hhigh
  have herrorGlobal := herror mu hmu _ _ _ condition hreference
  have herrorJoint : P ({z | 22 * (n : ℝ) ^ (-(1 : ℝ) / 400) <
      ‖initializationPostFirstKickStrictComplementFieldError condition z‖} ∩
      {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
        environmentShell}) ≤ ENNReal.ofReal (3 * t) := by
    apply (measure_mono inter_subset_left).trans
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal herrorGlobal
  have hbudget : 2 * (n : ℝ) ^ (-(1 : ℝ) / 400) + (2 / 3 : ℝ) +
      22 * (n : ℝ) ^ (-(1 : ℝ) / 400) ≤ 3 / 4 := by
    simp only [logarithmicTailTolerance, neg_zero, Real.rpow_zero] at hcomponent
    nlinarith
  have hheadline :=
    target.measureReal_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent_le_canonicalGaussian
      covBound hcovBound hsmall condition hreference hn0
      (2 * (n : ℝ) ^ (-(1 : ℝ) / 400)) (22 * (n : ℝ) ^ (-(1 : ℝ) / 400))
      hbudget environmentShell hmeasurable (fun _ _ heh ↦ heh)
      environmentFailure highFailure (3 * t)
      (by
        have hq := (logarithmicTailTolerance_pos hn1 (D + 5)).le
        have hq1 := (logarithmicTailTolerance_pos hn1 (D + 1)).le
        dsimp [environmentFailure, q]
        positivity)
      (by dsimp [highFailure]; positivity) (by positivity)
      henvironment hhighJoint herrorJoint
  have hlogOne : 1 ≤ Real.log (n : ℝ) := by linarith
  have hq1 : logarithmicTailTolerance n (D + 1) ≤ t :=
    logarithmicTailTolerance_antitone_of_log_ge_one hlogOne (by linarith)
  have hq5 : q ≤ t := logarithmicTailTolerance_antitone_of_log_ge_one hlogOne (by linarith)
  have hexp : Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) ≤ t := by
    have hpow : 0 ≤ ((n : ℝ) ^ (20 : ℝ))⁻¹ :=
      inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hwidth2' : 2 / (n : ℝ) ≤ t / 2 := by
      simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hwidth2
    have hexpWidth := (le_add_of_nonneg_left hpow).trans hrenewal
    exact (hexpWidth.trans hwidth2').trans (by linarith)
  apply hheadline.trans
  dsimp only [RealTrigPolynomial.initializationCanonicalGaussianFieldFailureCharge,
    environmentFailure, highFailure, covBound]
  dsimp only [t, q] at hgauss hwidth hq1 hq5 hexp ht
  nlinarith

#print axioms eventually_measureReal_actualInitialAmplitudeField_bad_le_logTail

/-- Shift the internal confidence allocation to the physical first-update
schedule and absorb the full-field tail prefactor into the requested charge. -/
theorem eventually_measureReal_actualInitialAmplitudeField_bad_le_paperRate
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let lambda := 2 * (((D + 1) + 5) / 3 + 3 / 4) + 2
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent target n r
          (etaKick n r ((Real.log (n : ℝ)) ^ lambda)) (3 / 4)) ≤
        logarithmicTailTolerance n D := by
  have htail := eventually_measureReal_actualInitialAmplitudeField_bad_le_logTail
    target htarget Dnet (D := D + 5) hR (by linarith)
  have hcharge := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (1000 * (D + 31)) D (by positivity)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [htail, hcharge, hlog] with n htail hcharge hlog
  dsimp only at htail ⊢
  simp only [show (D + 5) + 1 = (D + 1) + 5 by ring,
    show (D + 5) + 26 = D + 31 by ring] at htail
  have hmono : logarithmicTailTolerance n (D + 5) ≤ logarithmicTailTolerance n (D + 1) :=
    logarithmicTailTolerance_antitone_of_log_ge_one hlog (by linarith)
  exact (htail.trans (mul_le_mul_of_nonneg_left hmono
    (by positivity : 0 ≤ 1000 * (D + 31)))).trans hcharge.le

#print axioms eventually_measureReal_actualInitialAmplitudeField_bad_le_paperRate

/-- The actual scheduled first update has loss at most two off an
inverse-logarithmic bad event, with no initialized-field-tail premise. -/
theorem eventually_exists_paperScheduledFirstUpdateLoss_le_two_event
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let lambda := 2 * (((D + 1) + 5) / 3 + 3 / 4) + 2
      let expansion := (Real.log (n : ℝ)) ^ lambda
      ∃ goodEvent : Set (InitializationCoordinate n r → ℝ),
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          goodEventᶜ ≤ 2 * logarithmicTailTolerance n D ∧
        ∀ etaInfinity z, z ∈ goodEvent →
          initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ 2 := by
  have hfield := eventually_measureReal_actualInitialAmplitudeField_bad_le_paperRate
    target htarget Dnet hR hD
  have hloss := eventually_paperScheduledFirstUpdateLoss_le_two_of_fieldTail
    target htarget hR hD Dnet (fun n ↦ logarithmicTailTolerance n D) hfield
  filter_upwards [hloss] with n hloss
  dsimp only at hloss ⊢
  refine ⟨_, ?_, hloss.2⟩
  simpa only [two_mul] using hloss.1

#print axioms eventually_exists_paperScheduledFirstUpdateLoss_le_two_event

/-- Raising the confidence allocation realizes any larger logarithmic kick
exponent in the existing unconditional first-loss theorem. Its stronger
failure charge is then weakened back to the caller's requested confidence. -/
theorem eventually_exists_paperScheduledFirstUpdateLoss_le_two_event_of_largeKickExponent
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    {R D lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (Dnet : ℕ)
    (hlambda : 2 * (((D + 1) + 5) / 3 + 3 / 4) + 2 ≤ lambda) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let expansion := (Real.log (n : ℝ)) ^ lambda
      ∃ goodEvent : Set (InitializationCoordinate n r → ℝ),
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          goodEventᶜ ≤ 2 * logarithmicTailTolerance n D ∧
        ∀ etaInfinity z, z ∈ goodEvent →
          initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ 2 := by
  let confidence := D + (3 / 2 : ℝ) *
    (lambda - (2 * (((D + 1) + 5) / 3 + 3 / 4) + 2))
  have hconfidence : D ≤ confidence := by dsimp only [confidence]; linarith
  have hkick : 2 * (((confidence + 1) + 5) / 3 + 3 / 4) + 2 = lambda := by
    dsimp only [confidence]
    ring
  have hbase := eventually_exists_paperScheduledFirstUpdateLoss_le_two_event
    target htarget (D := confidence) hR (hD.trans hconfidence) Dnet
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hbase, hlog] with n hn hell
  change 1 ≤ Real.log (n : ℝ) at hell
  dsimp only at hn ⊢
  rw [hkick] at hn
  rcases hn with ⟨good, hprob, hloss⟩
  refine ⟨good, hprob.trans ?_, hloss⟩
  exact mul_le_mul_of_nonneg_left
    (logarithmicTailTolerance_antitone_of_log_ge_one hell hconfidence) (by norm_num)

#print axioms eventually_exists_paperScheduledFirstUpdateLoss_le_two_event_of_largeKickExponent

/-- Reallocate the existing correction-event confidence so its literal
first kick matches any sufficiently large chosen exponent. Both the requested
failure charge and the entry tolerance follow by monotonicity. -/
theorem eventually_measureReal_actualFirstUpdateCorrection_bad_le_logTail_of_largeKickExponent
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    {R D zeta lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) (Dnet : ℕ)
    (hlambda : 2 * (((max D zeta + 1) + 5) / 3 + 3 / 4) + 2 ≤ lambda) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let expansion := (Real.log (n : ℝ)) ^ lambda
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | Real.sqrt (logarithmicTailTolerance n zeta) / 96 <
          ‖initializationPostFirstKickOutputBiasCorrection target (etaKick n r expansion) z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target (etaKick n r expansion) z‖} ≤
        logarithmicTailTolerance n D := by
  let base := max D zeta
  let confidence := base + (3 / 2 : ℝ) *
    (lambda - (2 * (((base + 1) + 5) / 3 + 3 / 4) + 2))
  have hconfidence : base ≤ confidence := by dsimp only [confidence, base]; linarith
  have hDconfidence : D ≤ confidence := (le_max_left D zeta).trans hconfidence
  have hzetaconfidence : zeta ≤ confidence := (le_max_right D zeta).trans hconfidence
  have hkick : 2 * (((confidence + 1) + 5) / 3 + 3 / 4) + 2 = lambda := by
    dsimp only [confidence]
    ring
  have hbase := eventually_paperScheduledFirstUpdateCorrection_on_entryEvent
    target htarget (R := R) (D := confidence) hR (hD.trans hDconfidence) Dnet
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hbase, hlog] with n hn hell
  change 1 ≤ Real.log (n : ℝ) at hell
  dsimp only at hn ⊢
  rw [hkick] at hn
  have hprob := logarithmicTailTolerance_antitone_of_log_ge_one hell hDconfidence
  have hthreshold : Real.sqrt (logarithmicTailTolerance n confidence) / 96 ≤
      Real.sqrt (logarithmicTailTolerance n zeta) / 96 :=
    div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt
        (logarithmicTailTolerance_antitone_of_log_ge_one hell hzetaconfidence)) (by norm_num)
  refine (measureReal_mono ?_).trans (hn.1.trans hprob)
  intro z hz hgood
  exact (not_lt_of_ge ((hn.2.1 z hgood).trans hthreshold)) hz

#print axioms eventually_measureReal_actualFirstUpdateCorrection_bad_le_logTail_of_largeKickExponent

end

end MMNNTrain
