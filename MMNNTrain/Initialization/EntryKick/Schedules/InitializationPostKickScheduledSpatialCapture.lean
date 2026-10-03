import MMNNTrain.Dynamics.Schedules.ScheduledFixedFilterSpatialCapture

/-!
## Mathematical correspondence

Role: Initialized spatial-capture adapter.
Mathematical content: The scheduled net and entry-amplitude events plus explicit entry control yield
capture-or-PL, prefix half-descent, and a least-hit geometric bound.
Lean entry:
`initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent`.
Manuscript references (secondary): `lem: decay iii`, `thm: post entry closure`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Initialized post-kick capture from the paper's `T A₁` event

This wrapper specializes the stopped-region theorem to the exact initialized
population-gradient run. It constructs the spatial certificate from the
scheduled analytic-core event and the `T A₁` residual event; only the scalar
radius, kernel-motion, entry-filter, and descent budgets remain explicit.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The net/TA1 adapter also exports least-first-hit geometric decay, sharing
the original spatial construction and stopped-prefix proof. -/
theorem initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius
      etaKick etaInfinity mu eps E delta J HL Hf : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hmu : 0 < mu) (heps : 0 < eps)
    (hthreshold : eps < E) (hInfinity : 0 < etaInfinity)
    (hKick : etaInfinity < etaKick)
    (hsmall : etaInfinity * ((n : ℝ) * mu) ≤ 1 / 4)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2) (hHcap : H ≤ 2)
    (hn : 40 ≤ n)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htargetCoeff : target.coefficientSum ≤ (n : ℝ))
    (hetaKickCap : etaKick ≤ 1)
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hnet : sample ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet)
    (hTA1 : sample ∈ initializationPostKickTA1InputGoodEvent rankScale D target n)
    (hentry :
      (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryLossTrace 0 = E)
    (rhoCap : paperStoppedRadius E eps ((n : ℝ) * mu) ≤ (n : ℝ))
    (hJdef : J = scheduledTA1JacobianEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)))
    (hHfdef : Hf = scheduledTA1NetworkHessianEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)))
    (hHLdef : HL = populationLossDirectionalRegularityBound E J Hf)
    (hstableLoss : 2 * etaInfinity * HL ≤ 1)
    (hstableJacobian : 2 * etaInfinity * J ^ 2 ≤ 1)
    (hdelta : delta ≤ mu / 8)
    (hmargin : 4 * etaInfinity * Real.sqrt E * J ≤
      paperStoppedRadius E eps ((n : ℝ) * mu) / 10)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (hentryFilter :
      ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization sample).1
          ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
            0)
          chi mu
          (residualL2 (decodeInitialization sample).1
            ((initializedPopulationGradientRun target etaKick etaInfinity
              sample).postEntryTrajectory 0)
            target.continuous_eval)‖ ≤ Real.sqrt eps / 16)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E eps (etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
          etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32)
    (hTaylorBudget : 2 * Hf * etaInfinity * E ≤ Real.sqrt eps / 32)
    (hmoveBudget : scheduledTA1KernelMotionEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)) ≤ delta) :
    let run := initializedPopulationGradientRun target etaKick etaInfinity sample
    ((∀ m ≤ paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2),
      run.postEntryLossTrace m ≤ eps ∨
        (n : ℝ) * mu * run.postEntryLossTrace m ≤
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) ∧
    HitsBy run.postEntryLossTrace eps
      (paperHorizon (run.postEntryLossTrace 0) eps
        (run.etaInfinity * ((n : ℝ) * mu) / 2))) ∧
    (∃ tau : ℕ, tau ≤ paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2) ∧
      run.postEntryLossTrace tau ≤ eps ∧
      (∀ t < tau, eps < run.postEntryLossTrace t) ∧
      (∀ t ≤ tau, run.postEntryLossTrace t ≤
        Real.exp (-(run.etaInfinity * ((n : ℝ) * mu) / 2) * (t : ℝ)) * E)) := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity sample
  let rho := paperStoppedRadius E eps ((n : ℝ) * mu)
  have hn0 : n ≠ 0 := by omega
  have hE : 0 < E := lt_trans heps hthreshold
  have hE0 : 0 ≤ E := hE.le
  have hrho : 0 ≤ rho := paperStoppedRadius_nonneg E eps ((n : ℝ) * mu)
  have hJspatial : 0 ≤ scheduledTA1JacobianEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick rho := by
    dsimp [scheduledTA1JacobianEnvelope]
    positivity
  have hHfspatial : 0 ≤ scheduledTA1NetworkHessianEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick rho := by
    have hT := postKickMatrixFieldGaussianGridThreshold_nonneg n
      (logarithmicHiddenRank rankScale n) D
    dsimp [scheduledTA1NetworkHessianEnvelope]
    positivity
  have hJ : 0 ≤ J := by rw [hJdef]; exact hJspatial
  have hHf : 0 ≤ Hf := by rw [hHfdef]; exact hHfspatial
  have hHL : 0 ≤ HL := by
    rw [hHLdef]
    exact populationLossDirectionalRegularityBound_nonneg E J Hf hHf
  have hspatial := readableShellSpatialBounds_of_scheduledTA1NetGoodEvent
    target rankScale D B A W H coreRadius step epsilonNet scoreRadius
    etaKick etaInfinity rho E delta hB hA hW hH0 hetaKick hrho hn hBcap hAcap hWcap hHcap
    hrank htargetCoeff hetaKickCap rhoCap hE0 sample hnet hTA1 hmoveBudget
  have hspatial' : ReadableShellSpatialBounds run.fixed (run.postEntryTrajectory 0)
      run.target.eval rho E J HL Hf delta := by
    change ReadableShellSpatialBounds (decodeInitialization sample).1
      ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
      target.eval rho E J HL Hf delta
    simpa [rho, hJdef, hHfdef, hHLdef] using hspatial
  have hentryFilter' :
      ‖normalizedTangentSmoothSpectralLowFilter run.fixed (run.postEntryTrajectory 0)
        chi mu (residualL2 run.fixed (run.postEntryTrajectory 0) run.target.continuous_eval)‖ ≤
          Real.sqrt eps / 16 := by
    change ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization sample).1
      ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
      chi mu (residualL2 (decodeInitialization sample).1
        ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory 0)
        target.continuous_eval)‖ ≤ Real.sqrt eps / 16
    exact hentryFilter
  have hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval := by
    intro parameters
    rfl
  have hcaptured := run.captureOrPL_halfDescent_and_captureBy_paperHorizon_of_readableShell
    hn0 hgradient
    chi hcut hmu heps hthreshold hInfinity hKick hsmall (by simpa [run] using hentry)
    hJ hHL hHf hstableLoss hstableJacobian hdelta hmargin
    hentryFilter' hdriftBudget hTaylorBudget hspatial'
  have hgeo := run.firstHit_geometric_of_halfDescent_captureOrPL
    (paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2))
    ((n : ℝ) * mu) eps hInfinity hKick
    (mul_nonneg (Nat.cast_nonneg _) hmu.le) (by
      change etaInfinity * ((n : ℝ) * mu) / 2 ≤ 1
      linarith [hsmall])
    hcaptured.2 hcaptured.1.1 hcaptured.1.2
  simpa [run, hentry] using And.intro hcaptured.1 hgeo

#print axioms initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent

/-- The stopped-region capture-or-PL and hitting theorem for the exact initialized run, with
its spatial certificate derived from the paper-facing scheduled `T A₁`
event. The separate `hmoveBudget` is precisely the scalar kernel-motion fit
that the logarithmic hyperparameter ledger must discharge. -/
theorem initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius
      etaKick etaInfinity mu eps E delta J HL Hf : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hmu : 0 < mu) (heps : 0 < eps)
    (hthreshold : eps < E) (hInfinity : 0 < etaInfinity)
    (hKick : etaInfinity < etaKick)
    (hsmall : etaInfinity * ((n : ℝ) * mu) ≤ 1 / 4)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2) (hHcap : H ≤ 2)
    (hn : 40 ≤ n)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htargetCoeff : target.coefficientSum ≤ (n : ℝ))
    (hetaKickCap : etaKick ≤ 1)
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hnet : sample ∈ initializationPostKickAnalyticCurveNetGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet)
    (hTA1 : sample ∈ initializationPostKickTA1InputGoodEvent rankScale D target n)
    (hentry :
      (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryLossTrace 0 = E)
    (rhoCap : paperStoppedRadius E eps ((n : ℝ) * mu) ≤ (n : ℝ))
    (hJdef : J = scheduledTA1JacobianEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)))
    (hHfdef : Hf = scheduledTA1NetworkHessianEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)))
    (hHLdef : HL = populationLossDirectionalRegularityBound E J Hf)
    (hstableLoss : 2 * etaInfinity * HL ≤ 1)
    (hstableJacobian : 2 * etaInfinity * J ^ 2 ≤ 1)
    (hdelta : delta ≤ mu / 8)
    (hmargin : 4 * etaInfinity * Real.sqrt E * J ≤
      paperStoppedRadius E eps ((n : ℝ) * mu) / 10)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (hentryFilter :
      ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization sample).1
          ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
            0)
          chi mu
          (residualL2 (decodeInitialization sample).1
            ((initializedPopulationGradientRun target etaKick etaInfinity
              sample).postEntryTrajectory 0)
            target.continuous_eval)‖ ≤ Real.sqrt eps / 16)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E eps (etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
          etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32)
    (hTaylorBudget : 2 * Hf * etaInfinity * E ≤ Real.sqrt eps / 32)
    (hmoveBudget : scheduledTA1KernelMotionEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)) ≤ delta) :
    let run := initializedPopulationGradientRun target etaKick etaInfinity sample
    (∀ m ≤ paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2),
      run.postEntryLossTrace m ≤ eps ∨
        (n : ℝ) * mu * run.postEntryLossTrace m ≤
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) ∧
    HitsBy run.postEntryLossTrace eps
      (paperHorizon (run.postEntryLossTrace 0) eps
        (run.etaInfinity * ((n : ℝ) * mu) / 2)) := by
  exact (initializedPostEntry_captureOrPL_geometric_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent
    target rankScale D B A W H coreRadius step epsilonNet scoreRadius
    etaKick etaInfinity mu eps E delta J HL Hf hB hA hW hH0 hetaKick hmu heps
    hthreshold hInfinity hKick hsmall hBcap hAcap hWcap hHcap hn hrank
    htargetCoeff hetaKickCap sample hnet hTA1 hentry rhoCap hJdef hHfdef hHLdef
    hstableLoss hstableJacobian hdelta hmargin chi hcut hentryFilter
    hdriftBudget hTaylorBudget hmoveBudget).1

/-- Compatibility wrapper for the original core-event interface.  Its proof
uses only the analytic-net component, so the source-alignment shell is not
needed by the deterministic capture argument. -/
theorem initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_scheduledTA1SpatialEvent
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity mu eps E delta J HL Hf : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hmu : 0 < mu) (heps : 0 < eps)
    (hthreshold : eps < E) (hInfinity : 0 < etaInfinity)
    (hKick : etaInfinity < etaKick)
    (hsmall : etaInfinity * ((n : ℝ) * mu) ≤ 1 / 4)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2) (hHcap : H ≤ 2)
    (hn : 40 ≤ n)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htargetCoeff : target.coefficientSum ≤ (n : ℝ))
    (hetaKickCap : etaKick ≤ 1)
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hcore : sample ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet
      scoreRadius residualFloor sourceRadius)
    (hTA1 : sample ∈ initializationPostKickTA1InputGoodEvent rankScale D target n)
    (hentry :
      (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryLossTrace 0 = E)
    (rhoCap : paperStoppedRadius E eps ((n : ℝ) * mu) ≤ (n : ℝ))
    (hJdef : J = scheduledTA1JacobianEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)))
    (hHfdef : Hf = scheduledTA1NetworkHessianEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)))
    (hHLdef : HL = populationLossDirectionalRegularityBound E J Hf)
    (hstableLoss : 2 * etaInfinity * HL ≤ 1)
    (hstableJacobian : 2 * etaInfinity * J ^ 2 ≤ 1)
    (hdelta : delta ≤ mu / 8)
    (hmargin : 4 * etaInfinity * Real.sqrt E * J ≤
      paperStoppedRadius E eps ((n : ℝ) * mu) / 10)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (hentryFilter :
      ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization sample).1
          ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
            0)
          chi mu
          (residualL2 (decodeInitialization sample).1
            ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
              0)
            target.continuous_eval)‖ ≤ Real.sqrt eps / 16)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E eps (etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
          etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32)
    (hTaylorBudget : 2 * Hf * etaInfinity * E ≤ Real.sqrt eps / 32)
    (hmoveBudget : scheduledTA1KernelMotionEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)) ≤ delta) :
    let run := initializedPopulationGradientRun target etaKick etaInfinity sample
    (∀ m ≤ paperHorizon E eps (run.etaInfinity * ((n : ℝ) * mu) / 2),
      run.postEntryLossTrace m ≤ eps ∨
        (n : ℝ) * mu * run.postEntryLossTrace m ≤
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) ∧
    HitsBy run.postEntryLossTrace eps
      (paperHorizon (run.postEntryLossTrace 0) eps
        (run.etaInfinity * ((n : ℝ) * mu) / 2)) := by
  exact initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent
    target rankScale D B A W H coreRadius step epsilonNet scoreRadius etaKick etaInfinity
    mu eps E delta J HL Hf hB hA hW hH0 hetaKick hmu heps hthreshold hInfinity hKick hsmall
    hBcap hAcap hWcap hHcap hn hrank htargetCoeff hetaKickCap sample hcore.1.1 hTA1
    hentry rhoCap hJdef hHfdef hHLdef hstableLoss hstableJacobian hdelta hmargin chi hcut
    hentryFilter hdriftBudget hTaylorBudget hmoveBudget

/-- The original hitting-only interface is retained as a projection of the
capture-or-PL and hitting result. -/
theorem initializedPostEntry_captureBy_paperHorizon_of_scheduledTA1SpatialEvent
    (target : RealTrigPolynomial) {n d L netN : ℕ} (rankScale D : ℝ)
    (B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
      etaKick etaInfinity mu eps E delta J HL Hf : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH0 : 0 ≤ H)
    (hetaKick : 0 ≤ etaKick) (hmu : 0 < mu) (heps : 0 < eps)
    (hthreshold : eps < E) (hInfinity : 0 < etaInfinity)
    (hKick : etaInfinity < etaKick)
    (hsmall : etaInfinity * ((n : ℝ) * mu) ≤ 1 / 4)
    (hBcap : B ≤ 2) (hAcap : A ≤ 2) (hWcap : W ≤ 2) (hHcap : H ≤ 2)
    (hn : 40 ≤ n)
    (hrank : (logarithmicHiddenRank rankScale n : ℝ) ≤ 2 * (n : ℝ))
    (htargetCoeff : target.coefficientSum ≤ (n : ℝ))
    (hetaKickCap : etaKick ≤ 1)
    (sample : InitializationCoordinate n (logarithmicHiddenRank rankScale n) → ℝ)
    (hcore : sample ∈ target.initializationPostKickAnalyticCurveNetCoreGoodEvent
      n (logarithmicHiddenRank rankScale n) d L netN B A W H coreRadius step epsilonNet
      scoreRadius residualFloor sourceRadius)
    (hTA1 : sample ∈ initializationPostKickTA1InputGoodEvent rankScale D target n)
    (hentry :
      (initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryLossTrace 0 = E)
    (rhoCap : paperStoppedRadius E eps ((n : ℝ) * mu) ≤ (n : ℝ))
    (hJdef : J = scheduledTA1JacobianEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)))
    (hHfdef : Hf = scheduledTA1NetworkHessianEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)))
    (hHLdef : HL = populationLossDirectionalRegularityBound E J Hf)
    (hstableLoss : 2 * etaInfinity * HL ≤ 1)
    (hstableJacobian : 2 * etaInfinity * J ^ 2 ≤ 1)
    (hdelta : delta ≤ mu / 8)
    (hmargin : 4 * etaInfinity * Real.sqrt E * J ≤
      paperStoppedRadius E eps ((n : ℝ) * mu) / 10)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (hentryFilter :
      ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization sample).1
          ((initializedPopulationGradientRun target etaKick etaInfinity sample).postEntryTrajectory
            0)
          chi mu
          (residualL2 (decodeInitialization sample).1
            ((initializedPopulationGradientRun target etaKick etaInfinity
              sample).postEntryTrajectory 0)
            target.continuous_eval)‖ ≤ Real.sqrt eps / 16)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) *
        (paperHorizon E eps (etaInfinity * ((n : ℝ) * mu) / 2) : ℝ) *
          etaInfinity * Real.sqrt (2 * E) ≤ Real.sqrt eps / 32)
    (hTaylorBudget : 2 * Hf * etaInfinity * E ≤ Real.sqrt eps / 32)
    (hmoveBudget : scheduledTA1KernelMotionEnvelope target n
      (logarithmicHiddenRank rankScale n) D etaKick
      (paperStoppedRadius E eps ((n : ℝ) * mu)) ≤ delta) :
    let run := initializedPopulationGradientRun target etaKick etaInfinity sample
    HitsBy run.postEntryLossTrace eps
      (paperHorizon (run.postEntryLossTrace 0) eps
        (run.etaInfinity * ((n : ℝ) * mu) / 2)) := by
  exact (initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_scheduledTA1SpatialEvent
    target rankScale D B A W H coreRadius step epsilonNet scoreRadius residualFloor sourceRadius
    etaKick etaInfinity mu eps E delta J HL Hf hB hA hW hH0 hetaKick hmu heps hthreshold
    hInfinity hKick hsmall hBcap hAcap hWcap hHcap hn hrank htargetCoeff hetaKickCap
    sample hcore hTA1 hentry rhoCap hJdef hHfdef hHLdef hstableLoss hstableJacobian
    hdelta hmargin chi hcut hentryFilter hdriftBudget hTaylorBudget hmoveBudget).2

#print axioms initializedPostEntry_captureBy_paperHorizon_of_scheduledTA1SpatialEvent
#print axioms initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_scheduledTA1SpatialEvent
#print axioms initializedPostEntry_captureOrPL_and_captureBy_paperHorizon_of_scheduledTA1NetGoodEvent

end

end MMNNTrain
