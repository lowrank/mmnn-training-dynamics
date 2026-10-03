import MMNNTrain.Dynamics.StoppedPath.StoppedPathUniformBall

/-!
## Mathematical correspondence

Role: Stopped-prefix descent and least-hit scaffold.
Mathematical content: Local half-descent and PL before capture give a least epsilon hit, geometric
prefix decay, and a weighted gradient-energy bound.
Lean entry: `ScheduledMMNNRun.firstHit_geometric_of_halfDescent_captureOrPL`.
Manuscript references (secondary): `lem: decay`, `lem: decay ii`, `eq: main geometric conclusion`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
Finite stopped-trajectory closure for the concrete post-entry MMNN run.
-/

namespace MMNNTrain

noncomputable section

/-- A one-step contraction required only through a fixed finite horizon. -/
structure PrefixOneStepDescent (loss : ℕ → ℝ) (rate : ℝ) (N : ℕ) : Prop where
  entry_nonneg : 0 ≤ loss 0
  rate_nonneg : 0 ≤ rate
  rate_le_one : rate ≤ 1
  step : ∀ t < N, loss (t + 1) ≤ (1 - rate) * loss t

/-- A finite one-step contraction has the usual power bound up to its
declared horizon. -/
theorem PrefixOneStepDescent.power_bound
    {loss : ℕ → ℝ} {rate : ℝ} {N : ℕ}
    (h : PrefixOneStepDescent loss rate N) :
    ∀ t ≤ N, loss t ≤ (1 - rate) ^ t * loss 0 := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
      calc
        loss (t + 1) ≤ (1 - rate) * loss t := h.step t (Nat.lt_of_succ_le ht)
        _ ≤ (1 - rate) * ((1 - rate) ^ t * loss 0) := by
          exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht))
            (by linarith [h.rate_le_one])
        _ = (1 - rate) ^ (t + 1) * loss 0 := by ring

/-- The standard exponential comparison also needs only a finite prefix. -/
theorem PrefixOneStepDescent.exponential_bound
    {loss : ℕ → ℝ} {rate : ℝ} {N t : ℕ}
    (h : PrefixOneStepDescent loss rate N) (ht : t ≤ N) :
    loss t ≤ Real.exp (-rate * (t : ℝ)) * loss 0 := by
  calc
    loss t ≤ (1 - rate) ^ t * loss 0 := h.power_bound t ht
    _ ≤ Real.exp (-rate * (t : ℝ)) * loss 0 := by
      exact mul_le_mul_of_nonneg_right
        (one_sub_pow_le_exp_neg_mul h.rate_le_one t) h.entry_nonneg

/-- A finite contraction through the logarithmic horizon already forces the
same hitting conclusion; no information after that horizon is used. -/
theorem PrefixOneStepDescent.captureBy_paperHorizon
    {loss : ℕ → ℝ} {rate epsilon : ℝ} {N : ℕ}
    (h : PrefixOneStepDescent loss rate N)
    (hepsilon : 0 < epsilon) (hentry : epsilon < loss 0) (hrate : 0 < rate)
    (hN : N = paperHorizon (loss 0) epsilon rate) :
    HitsBy loss epsilon N := by
  refine ⟨N, le_rfl, ?_⟩
  calc
    loss N ≤ Real.exp (-rate * (N : ℝ)) * loss 0 := h.exponential_bound le_rfl
    _ = loss 0 * Real.exp (-rate * (N : ℝ)) := by ring
    _ ≤ epsilon := by
      rw [hN]
      exact paperHorizon_terminal_bound (lt_trans hepsilon hentry) hepsilon hentry hrate

/-- A half-descent inequality through a finite horizon controls the exact
weighted gradient energy by twice any upper bound for the entry loss. -/
theorem ScheduledMMNNRun.postEntryWeightedGradientEnergy_le_of_halfDescent
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E : ℝ)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ t < N, run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
      learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    run.postEntryWeightedGradientEnergy N ≤ 2 * E := by
  unfold ScheduledMMNNRun.postEntryWeightedGradientEnergy
  calc
    (∑ t ∈ Finset.range N, learningRate run.etaKick run.etaInfinity (t + 1) *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) ≤
      ∑ t ∈ Finset.range N, 2 *
        (run.postEntryLossTrace t - run.postEntryLossTrace (t + 1)) := by
        apply Finset.sum_le_sum
        intro t ht
        have h := hdescent t (Finset.mem_range.mp ht)
        nlinarith
    _ = 2 * ∑ t ∈ Finset.range N,
        (run.postEntryLossTrace t - run.postEntryLossTrace (t + 1)) := by
      rw [Finset.mul_sum]
    _ = 2 * (run.postEntryLossTrace 0 - run.postEntryLossTrace N) := by
      have htelescoping :
          (∑ t ∈ Finset.range N,
            (run.postEntryLossTrace t - run.postEntryLossTrace (t + 1))) =
            run.postEntryLossTrace 0 - run.postEntryLossTrace N := by
        calc
          (∑ t ∈ Finset.range N,
            (run.postEntryLossTrace t - run.postEntryLossTrace (t + 1))) =
              ∑ t ∈ Finset.range N,
                -(run.postEntryLossTrace (t + 1) - run.postEntryLossTrace t) := by
                apply Finset.sum_congr rfl
                intro t _
                ring
          _ = -∑ t ∈ Finset.range N,
                (run.postEntryLossTrace (t + 1) - run.postEntryLossTrace t) := by
                rw [Finset.sum_neg_distrib]
          _ = run.postEntryLossTrace 0 - run.postEntryLossTrace N := by
            rw [Finset.sum_range_sub]
            ring
      rw [htelescoping]
    _ ≤ 2 * E := by
      have hfinal := run.postEntryLossTrace_nonneg N
      nlinarith

/-- If half descent is available whenever the current iterate lies in the
stopped ball, then the manuscript energy/radius budget prevents every
post-entry iterate through that horizon from leaving the ball. -/
theorem ScheduledMMNNRun.trainableEuclideanDistance_postEntry_le_of_local_halfDescent
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E rho : ℝ)
    (hrho : 0 ≤ rho) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ rho ^ 2)
    (hdescent : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    ∀ t ≤ N, trainableEuclideanDistance (run.postEntryTrajectory 0)
      (run.postEntryTrajectory t) ≤ rho := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
      cases t with
      | zero =>
          simpa [ScheduledMMNNRun.postEntryTrajectory, trainableEuclideanDistance] using hrho
      | succ t =>
          have hprefix : ∀ s < t + 1, run.postEntryLossTrace (s + 1) ≤
              run.postEntryLossTrace s -
                learningRate run.etaKick run.etaInfinity (s + 1) / 2 *
                  trainableNormSq (run.parameterGradient (run.postEntryTrajectory s)) := by
            intro s hs
            apply hdescent s (hs.trans_le ht)
            apply ih s hs
            exact (Nat.le_of_lt_succ hs).trans ((Nat.le_succ t).trans ht)
          have henergy : run.postEntryWeightedGradientEnergy (t + 1) ≤ 2 * E :=
            run.postEntryWeightedGradientEnergy_le_of_halfDescent (t + 1) E hentry hprefix
          have htime : ((t + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast ht
          have hE : 0 ≤ E := by
            exact run.postEntryLossTrace_nonneg 0 |>.trans hentry
          have hscale : 4 * E * run.etaInfinity * ((t + 1 : ℕ) : ℝ) ≤
              4 * E * run.etaInfinity * N := by
            exact mul_le_mul_of_nonneg_left htime (by positivity)
          exact run.trainableEuclideanDistance_postEntry_le_of_manuscript_budget_uniform
            (t + 1) E rho hrho hInfinity hKick henergy (hscale.trans hbudget) (t + 1) le_rfl

/-- Local half descent and PL control on the stopped ball give a genuine
contraction through the declared prefix. -/
theorem ScheduledMMNNRun.postEntryPrefixOneStepDescent_of_local_halfDescent_pl
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E rho nmu : ℝ)
    (hrho : 0 ≤ rho) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hnmu : 0 ≤ nmu)
    (hrate : run.etaInfinity * nmu / 2 ≤ 1)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ rho ^ 2)
    (hdescent : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hpl : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      nmu * run.postEntryLossTrace t ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    PrefixOneStepDescent run.postEntryLossTrace (run.etaInfinity * nmu / 2) N := by
  have hball := run.trainableEuclideanDistance_postEntry_le_of_local_halfDescent N E rho hrho
    hInfinity hKick hentry hbudget hdescent
  refine {
    entry_nonneg := run.postEntryLossTrace_nonneg 0
    rate_nonneg := div_nonneg (mul_nonneg hInfinity.le hnmu) (by norm_num)
    rate_le_one := hrate
    step := ?_ }
  intro t ht
  have hball_t := hball t (Nat.le_of_lt ht)
  have hdescent_t := hdescent t ht hball_t
  have hpl_t := hpl t ht hball_t
  have hschedule : run.etaInfinity ≤ learningRate run.etaKick run.etaInfinity (t + 1) :=
    (learningRate_postEntry_bounds (Nat.succ_le_succ (Nat.zero_le t)) hInfinity hKick).1.le
  have hpl_scaled : (run.etaInfinity / 2) *
      (nmu * run.postEntryLossTrace t) ≤
      (run.etaInfinity / 2) *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    exact mul_le_mul_of_nonneg_left hpl_t (by positivity)
  have hgradient_scaled : (run.etaInfinity / 2) *
      trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) ≤
      learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    apply mul_le_mul_of_nonneg_right
    · linarith
    · exact trainableNormSq_nonneg _
  have hdecrease : run.etaInfinity * nmu / 2 * run.postEntryLossTrace t ≤
      learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := by
    calc
      run.etaInfinity * nmu / 2 * run.postEntryLossTrace t =
          (run.etaInfinity / 2) * (nmu * run.postEntryLossTrace t) := by ring
      _ ≤ (run.etaInfinity / 2) *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := hpl_scaled
      _ ≤ learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := hgradient_scaled
  calc
    run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)) := hdescent_t
    _ ≤ run.postEntryLossTrace t - run.etaInfinity * nmu / 2 * run.postEntryLossTrace t :=
      sub_le_sub_left hdecrease _
    _ = (1 - run.etaInfinity * nmu / 2) * run.postEntryLossTrace t := by ring

/-- The finite stopped-prefix hypotheses give the manuscript's exponential
post-entry decay through that same prefix.  This reuses the exact contraction
certificate, so route-specific arguments need not repeat the scalar descent
calculation when exporting the geometric conclusion. -/
theorem ScheduledMMNNRun.postEntry_exponential_bound_of_local_halfDescent_pl
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E rho nmu : ℝ)
    (hrho : 0 ≤ rho) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hnmu : 0 ≤ nmu)
    (hrate : run.etaInfinity * nmu / 2 ≤ 1)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ rho ^ 2)
    (hdescent : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hpl : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      nmu * run.postEntryLossTrace t ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    {t : ℕ} (ht : t ≤ N) :
    run.postEntryLossTrace t ≤
      Real.exp (-(run.etaInfinity * nmu / 2) * (t : ℝ)) * run.postEntryLossTrace 0 := by
  exact
    (run.postEntryPrefixOneStepDescent_of_local_halfDescent_pl N E rho nmu hrho hInfinity
      hKick hnmu hrate hentry hbudget hdescent hpl).exponential_bound ht

/-- The local stopped-ball hypotheses through the paper horizon imply the
post-entry hitting conclusion; estimates after that first horizon are unused. -/
theorem ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_local_halfDescent_pl
    {n r : ℕ} (run : ScheduledMMNNRun n r) (E rho nmu epsilon : ℝ)
    (hrho : 0 ≤ rho) (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick) (hnmu : 0 < nmu)
    (hrate : run.etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity *
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2) ≤ rho ^ 2)
    (hdescent : ∀ t <
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2),
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hpl : ∀ t <
      paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2),
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤ rho →
      nmu * run.postEntryLossTrace t ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t))) :
    HitsBy run.postEntryLossTrace epsilon
      (paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2)) := by
  by_cases hcaptured : run.postEntryLossTrace 0 ≤ epsilon
  · exact ⟨0, Nat.zero_le _, hcaptured⟩
  · apply PrefixOneStepDescent.captureBy_paperHorizon
      (run.postEntryPrefixOneStepDescent_of_local_halfDescent_pl
        (paperHorizon (run.postEntryLossTrace 0) epsilon (run.etaInfinity * nmu / 2))
        E rho nmu hrho hInfinity hKick hnmu.le hrate hentry hbudget hdescent hpl)
    · exact hepsilon
    · exact lt_of_not_ge hcaptured
    · exact div_pos (mul_pos hInfinity hnmu) (by norm_num)
    · rfl

end

/-- Half-descent and capture-or-PL on a finite prefix give exponential decay
up to its first capture index. The stopped-prefix exponential theorem is
reused with an auxiliary energy radius; no route-specific PL proof is repeated. -/
theorem ScheduledMMNNRun.firstHit_geometric_of_halfDescent_captureOrPL
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (nmu epsilon : ℝ)
    (hInfinity : 0 < run.etaInfinity) (hKick : run.etaInfinity < run.etaKick)
    (hnmu : 0 ≤ nmu) (hrate : run.etaInfinity * nmu / 2 ≤ 1)
    (hdescent : ∀ t < N,
      run.postEntryLossTrace (t + 1) ≤ run.postEntryLossTrace t -
        learningRate run.etaKick run.etaInfinity (t + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hchoice : ∀ t ≤ N, run.postEntryLossTrace t ≤ epsilon ∨
      nmu * run.postEntryLossTrace t ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hhit : HitsBy run.postEntryLossTrace epsilon N) :
    ∃ tau : ℕ, tau ≤ N ∧ run.postEntryLossTrace tau ≤ epsilon ∧
      (∀ t < tau, epsilon < run.postEntryLossTrace t) ∧
      (∀ t ≤ tau, run.postEntryLossTrace t ≤
        Real.exp (-(run.etaInfinity * nmu / 2) * (t : ℝ)) * run.postEntryLossTrace 0) := by
  classical
  have hex : ∃ t, run.postEntryLossTrace t ≤ epsilon := by
    obtain ⟨t, _, ht⟩ := hhit
    exact ⟨t, ht⟩
  let tau := Nat.find hex
  have htau : run.postEntryLossTrace tau ≤ epsilon := Nat.find_spec hex
  have htauN : tau ≤ N := by
    obtain ⟨t, htN, ht⟩ := hhit
    exact (Nat.find_min' hex ht).trans htN
  have hbefore : ∀ t < tau, epsilon < run.postEntryLossTrace t := by
    intro t ht
    exact lt_of_not_ge (Nat.find_min hex ht)
  let E := run.postEntryLossTrace 0
  let rho := Real.sqrt (4 * E * run.etaInfinity * tau)
  have hE : 0 ≤ E := run.postEntryLossTrace_nonneg 0
  have hbudget : 4 * E * run.etaInfinity * tau ≤ rho ^ 2 := by
    dsimp only [rho]
    rw [Real.sq_sqrt (by positivity)]
  refine ⟨tau, htauN, htau, hbefore, ?_⟩
  intro t ht
  exact run.postEntry_exponential_bound_of_local_halfDescent_pl tau E rho nmu
    (Real.sqrt_nonneg _) hInfinity hKick hnmu hrate (le_refl _) hbudget
    (fun j hj _ ↦ hdescent j (Nat.lt_of_lt_of_le hj htauN))
    (fun j hj _ ↦ (hchoice j (Nat.le_trans hj.le htauN)).resolve_left
      (not_le_of_gt (hbefore j hj))) ht

#print axioms ScheduledMMNNRun.firstHit_geometric_of_halfDescent_captureOrPL

end MMNNTrain
