import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryManuscriptBudgetDescent
import MMNNTrain.Dynamics.StoppedPath.InitializedStoppedPrefixCertificate

/-!
Finite prefix closure for the full-entry manuscript-budget descent route.
The weighted energy needed at step `t` is derived only from earlier descent
steps, avoiding a circular full-horizon containment assumption.
-/

namespace MMNNTrain

noncomputable section

/-- Full entry, the manuscript prefix budget, and the scalar stopped-ball schedule give
one-half descent at every post-entry time strictly below the finite horizon. -/
theorem
    fullEntryEvent_initializedPopulationGradientRun_postEntry_halfDescent_prefix_of_manuscriptBudget
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity E rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (N : ℕ) (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hrho : 0 ≤ rho) (hbudget : 4 * E * etaInfinity * N ≤ (3 * rho / 4) ^ 2)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        rho * E) ≤ (rho / 10) ^ 2)
    (hstable : ∀ t < N, learningRate etaKick etaInfinity (t + 1) *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
            rho)) + target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1) :
    ∀ t < N, initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t -
        learningRate etaKick etaInfinity (t + 1) / 2 *
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  have hentryRun : run.postEntryLossTrace 0 ≤ E := by
    simpa only [run, initializedMMNNPostEntryLoss] using hentry
  have hE : 0 ≤ E := run.postEntryLossTrace_nonneg 0 |>.trans hentryRun
  have hsubrho : 0 ≤ 3 * rho / 4 := by nlinarith
  have hsubrhoSq : (3 * rho / 4) ^ 2 ≤ rho ^ 2 := by nlinarith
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
              have hdecrease : initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
                  initializedMMNNPostEntryLoss target etaKick etaInfinity z t := by
                have hgradient : 0 ≤ initializedMMNNPostEntryGradientSq
                    target etaKick etaInfinity z t := by
                  unfold initializedMMNNPostEntryGradientSq
                  exact trainableNormSq_nonneg _
                exact hprevious.1.trans
                  (sub_le_self _ (mul_nonneg hrate hgradient))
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
        have hscale : 4 * E * etaInfinity * (t : ℝ) ≤ 4 * E * etaInfinity * N := by
          exact mul_le_mul_of_nonneg_left htime (by positivity)
        have hbudgetSub : 4 * E * etaInfinity * t ≤ (3 * rho / 4) ^ 2 :=
          hscale.trans hbudget
        have hbudgetCandidate : 4 * E * etaInfinity * t ≤ rho ^ 2 :=
          hbudgetSub.trans hsubrhoSq
        have haccepted : initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤
            3 * rho / 4 := by
          simpa only [run, initializedMMNNPostEntryDistance] using
            run.trainableEuclideanDistance_postEntry_le_of_manuscript_budget_uniform
              t E (3 * rho / 4) hsubrho hInfinity hKick henergy hbudgetSub t le_rfl
        have hdescent :=
          fullEntryEvent_initializedPopulationGradientRun_postEntry_step_le_half_of_manuscriptBudget
            target B A W H etaKick etaInfinity E rho hB hA hW hInfinity hKick z hz t t hrho
            le_rfl (by simpa only [run] using henergy) hbudgetCandidate
            (by simpa only [initializedMMNNPostEntryDistance] using haccepted)
            (by simpa only [initializedMMNNPostEntryLoss] using hloss) hmargin (hstable t ht)
        refine ⟨?_, hloss⟩
        simpa only [initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
          initializedPopulationGradientRun, exactPopulationGradientRun,
          concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
          ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace,
          populationLossTrace, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using hdescent
  exact (haux t ht).1

alias fullEntryManuscriptBudgetPrefix :=
  fullEntryEvent_initializedPopulationGradientRun_postEntry_halfDescent_prefix_of_manuscriptBudget

/-- The same finite manuscript prefix also supplies literal containment of every
candidate segment needed by a stopped-ball tail.  The weighted energy is first
bounded at the current time, while the already established half-descent prefix
keeps the current loss below the entry cap. -/
theorem
    fullEntryEvent_initializedPopulationGradientRun_postEntry_candidateSegment_distance_le_of_manuscriptBudget
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity E rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (N : ℕ) (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hrho : 0 ≤ rho) (hbudget : 4 * E * etaInfinity * N ≤ (3 * rho / 4) ^ 2)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        rho * E) ≤ (rho / 10) ^ 2)
    (hstable : ∀ t < N, learningRate etaKick etaInfinity (t + 1) *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
            rho)) + target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1) :
    ∀ t < N, ∀ s ∈ Set.Icc 0 1,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryCandidateSegment
          t s) ≤ rho := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  have hentryRun : run.postEntryLossTrace 0 ≤ E := by
    simpa only [run, initializedMMNNPostEntryLoss] using hentry
  have hhalf :=
    fullEntryEvent_initializedPopulationGradientRun_postEntry_halfDescent_prefix_of_manuscriptBudget
      target B A W H etaKick etaInfinity E rho hB hA hW hInfinity hKick z hz N hentry hrho
      hbudget hmargin hstable
  have hloss : ∀ t ≤ N, run.postEntryLossTrace t ≤ E := by
    intro t ht
    induction t with
    | zero => exact hentryRun
    | succ t ih =>
        have hstep : run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
            learningRate etaKick etaInfinity (t + 1) / 2 *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
          simpa only [run, initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
            initializedPopulationGradientRun, exactPopulationGradientRun,
            concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
            ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace,
            populationLossTrace] using hhalf t (Nat.lt_of_succ_le ht)
        have hrate : 0 ≤ learningRate etaKick etaInfinity (t + 1) / 2 := by
          exact div_nonneg
            (lt_of_lt_of_le hInfinity (etaInfinity_lt_learningRate hInfinity hKick).le).le
            (by norm_num)
        have hgrad : 0 ≤ trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) :=
          trainableNormSq_nonneg _
        have hdecrease : run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t := by
          exact hstep.trans (sub_le_self _ (mul_nonneg hrate hgrad))
        exact hdecrease.trans (ih (Nat.le_of_succ_le ht))
  intro t ht s hs
  have hprefix : ∀ u < t,
      run.postEntryLossTrace (u + 1) ≤ run.postEntryLossTrace u -
        learningRate etaKick etaInfinity (u + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory u)) := by
    intro u hu
    simpa only [run, initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
      initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
      ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace,
      populationLossTrace] using hhalf u (hu.trans ht)
  have henergy : run.postEntryWeightedGradientEnergy t ≤ 2 * E :=
    run.postEntryWeightedGradientEnergy_le_of_halfDescent t E hentryRun hprefix
  have hprefixN : ∀ u < N,
      run.postEntryLossTrace (u + 1) ≤ run.postEntryLossTrace u -
        learningRate etaKick etaInfinity (u + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory u)) := by
    intro u hu
    simpa only [run, initializedMMNNPostEntryLoss, initializedMMNNPostEntryGradientSq,
      initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryLossTrace,
      ScheduledMMNNRun.postEntryTrajectory, ScheduledMMNNRun.lossTrace,
      populationLossTrace] using hhalf u hu
  have henergyN : run.postEntryWeightedGradientEnergy N ≤ 2 * E :=
    run.postEntryWeightedGradientEnergy_le_of_halfDescent N E hentryRun hprefixN
  have hE : 0 ≤ E := by
    have hnonneg := run.postEntryWeightedGradientEnergy_nonneg t hInfinity hKick
    linarith
  have htime : (t : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt ht)
  have hscale : 4 * E * etaInfinity * (t : ℝ) ≤ 4 * E * etaInfinity * N := by
    exact mul_le_mul_of_nonneg_left htime (by positivity)
  have hbudgetSub : 4 * E * etaInfinity * t ≤ (3 * rho / 4) ^ 2 :=
    hscale.trans hbudget
  have hsubrho : 0 ≤ 3 * rho / 4 := by nlinarith
  have hbudgetRho : 4 * E * etaInfinity * N ≤ rho ^ 2 := by
    exact hbudget.trans (by nlinarith)
  have haccepted : trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ 3 * rho / 4 := by
    exact run.trainableEuclideanDistance_postEntry_le_of_manuscript_budget_uniform
      t E (3 * rho / 4) hsubrho hInfinity hKick henergy hbudgetSub t le_rfl
  exact initializedPopulationGradientRun_candidate_distance_le_of_manuscript_budget
    target etaKick etaInfinity z N t E rho s hInfinity hKick hrho
    (Nat.le_of_lt ht) henergyN hbudgetRho
    haccepted (by simpa only [run] using hloss t (Nat.le_of_lt ht)) hs.1 hs.2 hmargin

end

end MMNNTrain
