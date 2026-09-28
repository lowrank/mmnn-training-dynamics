import MMNNTrain.InitializationFullEntryManuscriptBudgetPrefix
import MMNNTrain.PopulationLossTrainableBallInitializedStepMargin

/-!
Finite prefix half-descent from the scheduled Gaussian-field caps.
The existing manuscript budget keeps the accepted iterates in the ball, while
the Jacobian energy bound places each full candidate segment in its margin.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Scheduled Gaussian-field regularity and the manuscript's finite energy
budget give half descent throughout a finite stopped prefix. The weighted
gradient budget keeps accepted iterates within `3 * rho / 4`; the Jacobian
step margin then places each complete candidate line inside the radius-rho
ball, where the local first-exit argument supplies loss control and descent.
Unlike the full-entry prefix above, this route needs no global static
curvature bound. -/
theorem initializedPopulationGradientRun_halfDescent_prefix_of_gaussianFieldCaps
    (target : RealTrigPolynomial) {n r : ℕ}
    (etaKick etaInfinity E rho : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (z : InitializationCoordinate n r → ℝ) (N : ℕ)
    (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hE : 0 < E) (hrho : 0 ≤ rho)
    (hbudget : 4 * E * etaInfinity * N ≤ (3 * rho / 4) ^ 2)
    (centerOutputCap rowEnergy beta gamma matrixCap : ℝ)
    (hcenterCap : 0 ≤ centerOutputCap)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hmatrixCap : 0 ≤ matrixCap)
    (houtput : ∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤ rowEnergy)
    (hphaseSq : ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 2) ≤
        beta * trainableNormSq direction)
    (hphaseFourth : ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 4) ≤
        gamma * trainableNormSq direction ^ 2)
    (hmatrix : ∀ p, trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0) p ≤ rho →
      ∀ direction x,
        |initializedMatrixFieldQuadratic (decodeInitialization z).1.outerWeight
          (decodeInitialization z).1.outerBias (hiddenCurve (decodeInitialization z).1 p x)
          (fun i ↦ hiddenDirectionalVariation (decodeInitialization z).1 direction i x)
          p.outputAmplitude| ≤
          matrixCap * ∑ i, hiddenDirectionalVariation (decodeInitialization z).1 direction i x ^ 2)
    (hstepScalar : 4 * etaInfinity ^ 2 *
      (2 * trainableBallJacobianCap n (centerOutputCap + rho) rowEnergy ^ 2 * E) ≤
        (rho / 10) ^ 2)
    (hstable : 2 * etaInfinity * populationLossDirectionalRegularityBound E
      (trainableBallJacobianCap n (centerOutputCap + rho) rowEnergy)
      (initializedGaussianFieldBallHessianCap n beta gamma matrixCap rho) ≤ 1) :
    ∀ t < N, initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t -
        learningRate etaKick etaInfinity (t + 1) / 2 *
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  let acceptedRadius := 3 * rho / 4
  let stepRadius := rho / 10
  have hentryRun : run.postEntryLossTrace 0 ≤ E := by
    simpa only [run, initializedMMNNPostEntryLoss] using hentry
  have hsubrho : 0 ≤ acceptedRadius := by dsimp [acceptedRadius]; positivity
  have hstepRadius : 0 ≤ stepRadius := by dsimp [stepRadius]; positivity
  have hlineMargin : acceptedRadius + stepRadius ≤ rho := by
    dsimp [acceptedRadius, stepRadius]
    nlinarith [hrho]
  intro t ht
  have haux : ∀ t < N,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t -
          learningRate etaKick etaInfinity (t + 1) / 2 *
            initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t ∧
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | h t ih =>
        have hprefix : ∀ s < t,
            initializedMMNNPostEntryLoss target etaKick etaInfinity z (s + 1) ≤
              initializedMMNNPostEntryLoss target etaKick etaInfinity z s -
                learningRate etaKick etaInfinity (s + 1) / 2 *
                  initializedMMNNPostEntryGradientSq target etaKick etaInfinity z s := by
          intro s hs
          exact (ih s hs (hs.trans ht)).1
        have hloss : initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E := by
          cases t with
          | zero => exact hentry
          | succ t =>
              have hprevious := ih t (Nat.lt_succ_self t) ((Nat.lt_succ_self t).trans ht)
              have hrate : 0 ≤ learningRate etaKick etaInfinity (t + 1) / 2 := by
                exact div_nonneg
                  (lt_of_lt_of_le hInfinity
                    (etaInfinity_lt_learningRate hInfinity hKick).le).le
                  (by norm_num)
              have hgradient :
                  0 ≤ initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t := by
                unfold initializedMMNNPostEntryGradientSq
                exact trainableNormSq_nonneg _
              have hdecrease : initializedMMNNPostEntryLoss target etaKick etaInfinity z
                  (t + 1) ≤ initializedMMNNPostEntryLoss target etaKick etaInfinity z t :=
                hprevious.1.trans (sub_le_self _ (mul_nonneg hrate hgradient))
              simpa only [Nat.succ_eq_add_one] using hdecrease.trans hprevious.2
        have hprefixRun : ∀ s < t,
            run.postEntryLossTrace (s + 1) ≤ run.postEntryLossTrace s -
              learningRate etaKick etaInfinity (s + 1) / 2 *
                trainableNormSq (run.parameterGradient (run.postEntryTrajectory s)) := by
          intro s hs
          simpa only [run, initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq] using
            hprefix s hs
        have henergy : run.postEntryWeightedGradientEnergy t ≤ 2 * E :=
          run.postEntryWeightedGradientEnergy_le_of_halfDescent t E hentryRun hprefixRun
        have htime : (t : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt ht)
        have hscale : 4 * E * etaInfinity * (t : ℝ) ≤ 4 * E * etaInfinity * N :=
          mul_le_mul_of_nonneg_left htime (by positivity)
        have hbudgetSub : 4 * E * etaInfinity * t ≤ acceptedRadius ^ 2 := by
          dsimp only [acceptedRadius]
          exact hscale.trans hbudget
        have haccepted : initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤
            acceptedRadius := by
          simpa only [run, initializedMMNNPostEntryDistance, acceptedRadius] using
            run.trainableEuclideanDistance_postEntry_le_of_manuscript_budget_uniform
              t E acceptedRadius hsubrho hInfinity hKick
              (by simpa only [run] using henergy) hbudgetSub t le_rfl
        have hstep := initializedPopulationGradientRun_stepDistance_le_of_ballJacobianCap
          target etaKick etaInfinity z t E acceptedRadius stepRadius rho centerOutputCap rowEnergy
          hInfinity hKick hcenterCap hstepRadius houtput hrow hlineMargin hstepScalar haccepted
          hloss
        have hdescent :=
          initializedPopulationGradientRun_step_halfDescent_of_gaussianFieldCaps
            target etaKick etaInfinity z t E acceptedRadius stepRadius rho centerOutputCap
            rowEnergy beta gamma matrixCap hInfinity hKick hE hcenterCap hstepRadius hbeta hgamma
            hmatrixCap houtput hrow hphaseSq hphaseFourth hmatrix hlineMargin hstable hstep
            haccepted hloss
        exact ⟨hdescent.2, hloss⟩
  exact (haux t ht).1

#print axioms initializedPopulationGradientRun_halfDescent_prefix_of_gaussianFieldCaps

/-- The scheduled Gaussian-field caps fill the half-descent field of the
paper's stopped-prefix certificate. Entry, PL, and the probability ledger
remain explicit inputs, as they are independent obligations. -/
noncomputable def initializedMMNNStoppedPrefixCertificate_of_gaussianFieldCaps
    {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity nmu epsilon E rho : ℝ)
    (good : Set (InitializationCoordinate n r → ℝ)) (failure : ENNReal) (N : ℕ)
    (hepsilon : 0 < epsilon) (hInfinity : 0 < etaInfinity)
    (hKick : etaInfinity < etaKick) (hnmu : 0 < nmu)
    (hrate : etaInfinity * nmu / 2 ≤ 1)
    (hprob : 1 - failure ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) good)
    (hentryUpper : ∀ z ∈ good,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hE : 0 < E) (hrho : 0 ≤ rho)
    (hbudget : 4 * E * etaInfinity * N ≤ (3 * rho / 4) ^ 2)
    (horizonLe : ∀ z ∈ good,
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤ N)
    (hentry : ∀ z ∈ good,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (centerOutputCap rowEnergy beta gamma matrixCap : ℝ)
    (hcenterCap : 0 ≤ centerOutputCap)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hmatrixCap : 0 ≤ matrixCap)
    (houtput : ∀ z ∈ good, ∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ z ∈ good, ∀ k,
      (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤ rowEnergy)
    (hphaseSq : ∀ z ∈ good, ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 2) ≤
        beta * trainableNormSq direction)
    (hphaseFourth : ∀ z ∈ good, ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 4) ≤
        gamma * trainableNormSq direction ^ 2)
    (hmatrix : ∀ z ∈ good, ∀ p, trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0) p ≤ rho →
      ∀ direction x,
        |initializedMatrixFieldQuadratic (decodeInitialization z).1.outerWeight
          (decodeInitialization z).1.outerBias (hiddenCurve (decodeInitialization z).1 p x)
          (fun i ↦ hiddenDirectionalVariation (decodeInitialization z).1 direction i x)
          p.outputAmplitude| ≤
          matrixCap * ∑ i, hiddenDirectionalVariation (decodeInitialization z).1 direction i x ^ 2)
    (hstepScalar : 4 * etaInfinity ^ 2 *
      (2 * trainableBallJacobianCap n (centerOutputCap + rho) rowEnergy ^ 2 * E) ≤
        (rho / 10) ^ 2)
    (hstable : 2 * etaInfinity * populationLossDirectionalRegularityBound E
      (trainableBallJacobianCap n (centerOutputCap + rho) rowEnergy)
      (initializedGaussianFieldBallHessianCap n beta gamma matrixCap rho) ≤ 1)
    (hplSucc : ∀ z ∈ good, ∀ t,
      t + 1 < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z →
      initializedMMNNPostEntryDistance target etaKick etaInfinity z (t + 1) ≤ rho →
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z (t + 1)) :
    InitializedMMNNStoppedPrefixCertificate (n := n) (r := r) target
      etaKick etaInfinity nmu epsilon := by
  have hbudgetRadius : 4 * E * etaInfinity * N ≤ rho ^ 2 := by
    exact hbudget.trans (by nlinarith [sq_nonneg rho])
  refine {
    good := good
    failure := failure
    good_probability := hprob
    energy := fun _ ↦ E
    radius := fun _ ↦ rho
    epsilon_pos := hepsilon
    etaInfinity_pos := hInfinity
    etaInfinity_lt_kick := hKick
    nmu_pos := hnmu
    rate_le_one := hrate
    entry_upper := ?_
    radius_nonneg := ?_
    radius_budget := ?_
    entry := hentry
    half_descent := ?_
    pl_succ := hplSucc }
  · exact hentryUpper
  · exact fun _ _ ↦ hrho
  · intro z hz
    have htime :
        (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z : ℝ) ≤ N := by
      exact_mod_cast horizonLe z hz
    have hscale : 4 * E * etaInfinity *
        initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
          4 * E * etaInfinity * N :=
      mul_le_mul_of_nonneg_left htime (by positivity)
    exact hscale.trans hbudgetRadius
  · intro z hz t ht _
    exact initializedPopulationGradientRun_halfDescent_prefix_of_gaussianFieldCaps
      target etaKick etaInfinity E rho hInfinity hKick z N (hentryUpper z hz) hE hrho hbudget
      centerOutputCap rowEnergy beta gamma matrixCap hcenterCap hbeta hgamma hmatrixCap
      (houtput z hz) (hrow z hz) (hphaseSq z hz) (hphaseFourth z hz)
      (fun p hp direction x ↦ hmatrix z hz p hp direction x) hstepScalar hstable t
      (Nat.lt_of_lt_of_le ht (horizonLe z hz))

#print axioms initializedMMNNStoppedPrefixCertificate_of_gaussianFieldCaps

end

end MMNNTrain
