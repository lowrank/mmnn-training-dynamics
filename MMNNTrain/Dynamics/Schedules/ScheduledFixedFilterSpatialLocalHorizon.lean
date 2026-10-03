import MMNNTrain.Dynamics.Schedules.ScheduledFixedFilterStoppedPathClosure
import MMNNTrain.Model.Operators.PositiveRidgeLowFilterContraction

/-!
# Spatially local fixed-filter horizon inputs

The older residual-recursion interface requests tangent-step contraction at
all natural-number times.  Its finite-horizon use only needs that property
before the horizon; this module provides the finite-prefix form needed to
replace trajectory-wide stability by a stopped-ball spatial condition.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite-prefix form of the exact filtered residual recursion. -/
theorem fixedEntryFilter_residual_bound_prefix
    (P : E →L[ℝ] E) (K : ℕ → E →L[ℝ] E)
    (e remainder : ℕ → E) (eta : ℕ → ℝ) (j : ℕ)
    (hupdate : ∀ m < j,
      e (m + 1) = e m - eta m • K m (e m) + remainder m)
    (hcontract : ∀ m < j, ∀ v : E, ‖v - eta m • K m v‖ ≤ ‖v‖) :
    ‖P (e j)‖ ≤ ‖P (e 0)‖ +
      ∑ m ∈ Finset.range j,
        (‖eta m • fixedEntryFilterCommutator P (K m) (e m)‖ +
          ‖P (remainder m)‖) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hprev : ∀ m < j,
          e (m + 1) = e m - eta m • K m (e m) + remainder m := by
        intro m hm
        exact hupdate m (Nat.lt_trans hm (Nat.lt_succ_self j))
      have hcontractPrev : ∀ m < j, ∀ v : E,
          ‖v - eta m • K m v‖ ≤ ‖v‖ := by
        intro m hm v
        exact hcontract m (Nat.lt_trans hm (Nat.lt_succ_self j)) v
      have hstep := fixedEntryFilter_step_bound P (K j) (e j) (e (j + 1))
        (remainder j) (eta j) (hupdate j (Nat.lt_succ_self j))
          (hcontract j (Nat.lt_succ_self j))
      rw [Finset.sum_range_succ]
      linarith [ih hprev hcontractPrev]

variable [CompleteSpace E]

/-- Only contractions and exact updates through the stated prefix are used
by the rational-filter drift budget. -/
theorem positiveRidgeLowFilter_residual_bound_of_drift_prefix
    (K : ℕ → E →L[ℝ] E)
    (hpositive : ∀ f : E, 0 ≤ inner ℝ (K 0 f) f)
    {mu : ℝ} (hmu : 0 < mu)
    (e remainder : ℕ → E) (eta : ℕ → ℝ) (j : ℕ)
    (hupdate : ∀ m < j,
      e (m + 1) = e m - eta m • K m (e m) + remainder m)
    (hcontract : ∀ m < j, ∀ v : E, ‖v - eta m • K m v‖ ≤ ‖v‖) :
    ‖positiveRidgeLowFilter (K 0) hpositive hmu (e j)‖ ≤
      ‖positiveRidgeLowFilter (K 0) hpositive hmu (e 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖) := by
  let P := positiveRidgeLowFilter (K 0) hpositive hmu
  have hP : ‖P‖ ≤ 1 := positiveRidgeLowFilter_opNorm_le_one (K 0) hpositive hmu
  have hbase := fixedEntryFilter_residual_bound_prefix P K e remainder eta j
    hupdate hcontract
  calc
    ‖P (e j)‖ ≤ ‖P (e 0)‖ +
      ∑ m ∈ Finset.range j,
        (‖eta m • fixedEntryFilterCommutator P (K m) (e m)‖ +
          ‖P (remainder m)‖) := hbase
    _ ≤ ‖P (e 0)‖ +
      ∑ m ∈ Finset.range j,
        (|eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖) := by
      apply add_le_add (le_refl _)
      apply Finset.sum_le_sum
      intro m hm
      have hcomm := norm_positiveRidgeLowFilter_commutator_le_two_opNorm_drift
        (K 0) (K m) hpositive hmu (e m)
      have hrem : ‖P (remainder m)‖ ≤ ‖remainder m‖ := by
        calc
          ‖P (remainder m)‖ ≤ ‖P‖ * ‖remainder m‖ := P.le_opNorm _
          _ ≤ 1 * ‖remainder m‖ :=
            mul_le_mul_of_nonneg_right hP (norm_nonneg _)
          _ = ‖remainder m‖ := one_mul _
      calc
        _ = |eta m| * ‖fixedEntryFilterCommutator P (K m) (e m)‖ +
            ‖P (remainder m)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |eta m| * (2 * ‖K m - K 0‖ * ‖e m‖) + ‖remainder m‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hcomm (abs_nonneg _)) hrem

/-- The actual GD residual recursion needs the step-norm condition only on
the prefix being estimated. -/
theorem simultaneousGD_positiveRidgeLowFilter_residual_bound_of_stepNorm_prefix
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (trajectory : ℕ → TrainableParameters n r) (eta : ℕ → ℝ)
    (hn : n ≠ 0)
    (hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient fixed parameters target.eval) eta trajectory)
    {mu : ℝ} (hmu : 0 < mu) (j : ℕ)
    (hstep : ∀ m < j, 0 ≤ eta m ∧
      eta m * ‖simultaneousGDTangentOperator fixed trajectory m‖ ≤ 2) :
    ‖positiveRidgeLowFilter (simultaneousGDTangentOperator fixed trajectory 0)
        (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
        (simultaneousGDResidualL2 fixed target trajectory j)‖ ≤
      ‖positiveRidgeLowFilter (simultaneousGDTangentOperator fixed trajectory 0)
        (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
        (simultaneousGDResidualL2 fixed target trajectory 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| *
            (2 * ‖simultaneousGDTangentOperator fixed trajectory m -
              simultaneousGDTangentOperator fixed trajectory 0‖ *
                ‖simultaneousGDResidualL2 fixed target trajectory m‖) +
              ‖simultaneousGDTaylorRemainderL2 fixed target trajectory eta m‖) := by
  apply positiveRidgeLowFilter_residual_bound_of_drift_prefix
    (simultaneousGDTangentOperator fixed trajectory)
    (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
    (simultaneousGDResidualL2 fixed target trajectory)
    (simultaneousGDTaylorRemainderL2 fixed target trajectory eta) eta j
  · intro m hm
    exact simultaneousGDResidualL2_update fixed target trajectory eta hn hGD m
  · intro m hm v
    exact positiveSelfAdjoint_step_contract
      (simultaneousGDTangentOperator fixed trajectory m)
      (populationL2TangentOperator_isSelfAdjoint fixed (trajectory m))
      (populationL2TangentOperator_quadratic_nonneg fixed (trajectory m))
      (eta m) (hstep m hm).1 (hstep m hm).2 v

/-- The quadratic Taylor forcing also needs only finite-prefix stability. -/
theorem simultaneousGD_positiveRidgeLowFilter_residual_bound_of_quadraticTaylor_prefix
    {n r : ℕ} (fixed : FixedParameters n r) (target : RealTrigPolynomial)
    (trajectory : ℕ → TrainableParameters n r) (eta : ℕ → ℝ)
    (hn : n ≠ 0)
    (hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient fixed parameters target.eval) eta trajectory)
    {mu : ℝ} (hmu : 0 < mu) (j : ℕ)
    (hstep : ∀ m < j, 0 ≤ eta m ∧
      eta m * ‖simultaneousGDTangentOperator fixed trajectory m‖ ≤ 2)
    (Hf : ℝ) (hHf : 0 ≤ Hf)
    (hsecond : ∀ m < j, ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      |networkSecondVariationAlong fixed (trajectory m)
        (populationGradient fixed (trajectory m) target.eval) (-eta m * t) x| ≤
          Hf * trainableNormSq
            (populationGradient fixed (trajectory m) target.eval)) :
    ‖positiveRidgeLowFilter (simultaneousGDTangentOperator fixed trajectory 0)
        (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
        (simultaneousGDResidualL2 fixed target trajectory j)‖ ≤
      ‖positiveRidgeLowFilter (simultaneousGDTangentOperator fixed trajectory 0)
        (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
        (simultaneousGDResidualL2 fixed target trajectory 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| *
            (2 * ‖simultaneousGDTangentOperator fixed trajectory m -
              simultaneousGDTangentOperator fixed trajectory 0‖ *
                ‖simultaneousGDResidualL2 fixed target trajectory m‖) +
            (Hf * trainableNormSq
              (populationGradient fixed (trajectory m) target.eval)) * eta m ^ 2 / 2) := by
  have hbase := simultaneousGD_positiveRidgeLowFilter_residual_bound_of_stepNorm_prefix
    fixed target trajectory eta hn hGD hmu j hstep
  calc
    _ ≤ ‖positiveRidgeLowFilter (simultaneousGDTangentOperator fixed trajectory 0)
          (populationL2TangentOperator_quadratic_nonneg fixed (trajectory 0)) hmu
          (simultaneousGDResidualL2 fixed target trajectory 0)‖ +
        ∑ m ∈ Finset.range j,
          (|eta m| *
            (2 * ‖simultaneousGDTangentOperator fixed trajectory m -
              simultaneousGDTangentOperator fixed trajectory 0‖ *
                ‖simultaneousGDResidualL2 fixed target trajectory m‖) +
              ‖simultaneousGDTaylorRemainderL2 fixed target trajectory eta m‖) := hbase
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      apply Finset.sum_le_sum
      intro m hm
      apply add_le_add (le_refl _)
      unfold simultaneousGDTaylorRemainderL2
      exact norm_simultaneousStepNetworkTaylorRemainderL2_le_of_secondVariation
        fixed (trajectory m) (populationGradient fixed (trajectory m) target.eval)
        (eta m) (Hf * trainableNormSq
          (populationGradient fixed (trajectory m) target.eval))
        (mul_nonneg hHf (trainableNormSq_nonneg _))
        (hsecond m (Finset.mem_range.mp hm))

/-- The three-source fixed-filter estimate with every dynamical assumption
restricted to the prefix.  A spatial Hessian envelope can supply `hsecond`
after stopped-path closure. -/
theorem ScheduledMMNNRun.positiveRidgeLowFilter_residual_localPrefixBudget
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu : ℝ} (hmu : 0 < mu)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (j : ℕ) (E Hf delta : ℝ) (hHf : 0 ≤ Hf) (hdelta : 0 ≤ delta)
    (hstepNorm : ∀ m < j,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖populationL2TangentOperator run.fixed (run.postEntryTrajectory m)‖ ≤ 2)
    (hsecond : ∀ m < j, ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      |networkSecondVariationAlong run.fixed (run.postEntryTrajectory m)
        (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
        (-learningRate run.etaKick run.etaInfinity (m + 1) * t) x| ≤
          Hf * trainableNormSq
            (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval))
    (hmove : ∀ m < j,
      ‖normalizedL2TangentOperator run.fixed (run.postEntryTrajectory m) -
        normalizedL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤ delta)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ m < j,
      run.postEntryLossTrace (m + 1) ≤ run.postEntryLossTrace m -
        learningRate run.etaKick run.etaInfinity (m + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) :
    ‖positiveRidgeLowFilter
        (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0)) hmu
        (residualL2 run.fixed (run.postEntryTrajectory j)
          run.target.continuous_eval)‖ ≤
      ‖positiveRidgeLowFilter
        (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0)) hmu
        (residualL2 run.fixed (run.postEntryTrajectory 0)
          run.target.continuous_eval)‖ +
        4 * ((n : ℝ) * delta) * (j : ℝ) * run.etaInfinity * Real.sqrt (2 * E) +
          2 * Hf * run.etaInfinity * E := by
  let eta : ℕ → ℝ := fun m ↦ learningRate run.etaKick run.etaInfinity (m + 1)
  let theta := run.postEntryTrajectory
  let gradSq : ℕ → ℝ := fun m ↦
    trainableNormSq (populationGradient run.fixed (theta m) run.target.eval)
  let drift : ℕ → ℝ := fun m ↦
    ‖populationL2TangentOperator run.fixed (theta m) -
      populationL2TangentOperator run.fixed (theta 0)‖
  let residual : ℕ → ℝ := fun m ↦
    ‖residualL2 run.fixed (theta m) run.target.continuous_eval‖
  have hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient run.fixed parameters run.target.eval)
      eta theta := by
    intro m
    simpa only [eta, theta, hgradient] using run.postEntry_exact_update m
  have hstep (m : ℕ) (hm : m < j) :
      0 ≤ eta m ∧
        eta m * ‖simultaneousGDTangentOperator run.fixed theta m‖ ≤ 2 := by
    have hb := learningRate_postEntry_bounds
      (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
    exact ⟨(lt_trans hInfinity hb.1).le, hstepNorm m hm⟩
  have hbase := simultaneousGD_positiveRidgeLowFilter_residual_bound_of_quadraticTaylor_prefix
    run.fixed run.target theta eta hn hGD hmu j hstep Hf hHf hsecond
  have hquad :
      (∑ m ∈ Finset.range j, (Hf * gradSq m) * eta m ^ 2 / 2) ≤
        2 * Hf * run.etaInfinity * E := by
    have hq := sum_quadraticTaylorPrefix_le_weightedGradientEnergy
      j eta gradSq Hf run.etaInfinity hHf
      (fun m hm ↦ by
        have hb := learningRate_postEntry_bounds
          (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
        exact ⟨(lt_trans hInfinity hb.1).le, hb.2.le⟩)
      (fun m hm ↦ trainableNormSq_nonneg _)
    have henergy : (∑ m ∈ Finset.range j, eta m * gradSq m) ≤ 2 * E := by
      simpa only [eta, gradSq, theta, ScheduledMMNNRun.postEntryWeightedGradientEnergy,
        hgradient] using run.postEntryWeightedGradientEnergy_le_of_halfDescent
          j E hentry hdescent
    calc
      _ ≤ Hf * run.etaInfinity *
          (∑ m ∈ Finset.range j, eta m * gradSq m) := hq
      _ ≤ Hf * run.etaInfinity * (2 * E) :=
        mul_le_mul_of_nonneg_left henergy (mul_nonneg hHf hInfinity.le)
      _ = 2 * Hf * run.etaInfinity * E := by ring
  have hdrift (m : ℕ) (hm : m < j) :
      0 ≤ drift m ∧ drift m ≤ (n : ℝ) * delta := by
    constructor
    · exact norm_nonneg _
    · calc
        drift m = (n : ℝ) * ‖normalizedL2TangentOperator run.fixed (theta m) -
            normalizedL2TangentOperator run.fixed (theta 0)‖ := by
          simp only [drift, populationL2TangentOperator, ← smul_sub,
            norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        _ ≤ (n : ℝ) * delta :=
          mul_le_mul_of_nonneg_left (hmove m hm) (Nat.cast_nonneg n)
  have hresidual (m : ℕ) (hm : m < j) :
      0 ≤ residual m ∧ residual m ≤ Real.sqrt (2 * E) :=
    ⟨norm_nonneg _,
      run.norm_postEntryResidualL2_le_of_halfDescent j E hInfinity hKick
        hentry hdescent m hm.le⟩
  have hstepScalar (m : ℕ) (hm : m < j) :
      0 ≤ eta m ∧ eta m ≤ 2 * run.etaInfinity := by
    have hb := learningRate_postEntry_bounds
      (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
    exact ⟨(lt_trans hInfinity hb.1).le, hb.2.le⟩
  have hsum := sum_movingOperatorForcing_le j eta drift residual
    ((n : ℝ) * delta) run.etaInfinity E
    (mul_nonneg (Nat.cast_nonneg n) hdelta) hInfinity.le
    hstepScalar hdrift hresidual
  calc
    _ ≤ ‖positiveRidgeLowFilter
          (populationL2TangentOperator run.fixed (theta 0))
          (populationL2TangentOperator_quadratic_nonneg run.fixed (theta 0)) hmu
          (residualL2 run.fixed (theta 0) run.target.continuous_eval)‖ +
        (∑ m ∈ Finset.range j,
          |eta m| * (2 * drift m * residual m)) +
        (∑ m ∈ Finset.range j, (Hf * gradSq m) * eta m ^ 2 / 2) := by
      simpa only [eta, theta, gradSq, drift, residual,
        simultaneousGDTangentOperator, simultaneousGDResidualL2,
        Finset.sum_add_distrib, add_assoc] using hbase
    _ ≤ _ := by
      exact add_le_add (add_le_add (le_refl _) hsum) hquad

/-- A spatially controlled moving operator and a uniform low-filter prefix
bound imply the actual capture-or-PL alternative, independently of how the
low-filter bound was obtained. -/
theorem ScheduledMMNNRun.capture_or_populationGradient_pl_of_lowFilterPrefix
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 ≤ eps)
    (N : ℕ)
    (hmove : ∀ m ≤ N,
      ‖populationL2TangentOperator run.fixed (run.postEntryTrajectory m) -
        populationL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤
          (n : ℝ) * mu / 8)
    (hlow : ∀ m ≤ N,
      ‖positiveRidgeLowFilter
        (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
        (residualL2 run.fixed (run.postEntryTrajectory m)
          run.target.continuous_eval)‖ ≤ Real.sqrt eps / 8) :
    ∀ m ≤ N, run.postEntryLossTrace m ≤ eps ∨
      (n : ℝ) * mu * run.postEntryLossTrace m ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory m)) := by
  intro m hm
  by_cases hcap : run.postEntryLossTrace m ≤ eps
  · exact Or.inl hcap
  · right
    have habove : eps < populationLoss run.fixed (run.postEntryTrajectory m)
        run.target.eval := by
      have hh : eps < run.postEntryLossTrace m := lt_of_not_ge hcap
      change eps < populationLoss run.fixed (run.postEntryTrajectory m)
        run.target.eval at hh
      exact hh
    have hpl := populationGradient_pl_above_threshold_of_positiveRidgeLowFilter
      run.fixed run.target (run.postEntryTrajectory 0) (run.postEntryTrajectory m)
      hn hmu heps habove (hmove m hm) (hlow m hm)
    change (n : ℝ) * mu * populationLoss run.fixed (run.postEntryTrajectory m)
      run.target.eval ≤
        trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))
    simpa only [hgradient] using hpl

/-- A genuinely spatial stopped-ball formulation of finite-horizon capture.
Neither tangent-step stability nor moving-kernel drift is assumed globally
along the trajectory: both are evaluated on points certified to lie in the
accepted ball by `postEntry_fixedFilter_stoppedPathClosure`. -/
theorem ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_spatialFixedFilterBudgets
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu eps : ℝ} (hmu : 0 < mu) (heps : 0 < eps)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hrate : run.etaInfinity * ((n : ℝ) * mu) / 2 ≤ 1)
    (N : ℕ)
    (hN : N = paperHorizon (run.postEntryLossTrace 0) eps
      (run.etaInfinity * ((n : ℝ) * mu) / 2))
    (E acceptedRadius stepRadius radius H Hf delta Kcap : ℝ)
    (hacceptedRadius : 0 ≤ acceptedRadius) (hstepRadius : 0 ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hH : 0 ≤ H) (hstable : 2 * run.etaInfinity * H ≤ 1)
    (hHf : 0 ≤ Hf) (hdelta : 0 ≤ delta)
    (hoperatorStab : 2 * run.etaInfinity * Kcap ≤ 2)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hpathBudget : 4 * E * run.etaInfinity * N ≤ acceptedRadius ^ 2)
    (hstepLocal : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory t) ≤ acceptedRadius →
      trainableEuclideanDistance (run.postEntryTrajectory t)
        (run.postEntryTrajectory (t + 1)) ≤ stepRadius)
    (hTaylor : ∀ t < N,
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t s) ≤ radius) →
      populationLoss run.fixed (run.postEntryCandidateSegment t 1) run.target.eval ≤
        populationLoss run.fixed (run.postEntryTrajectory t) run.target.eval -
          learningRate run.etaKick run.etaInfinity (t + 1) *
            (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (hoperatorSpatial : ∀ parameters,
      trainableEuclideanDistance (run.postEntryTrajectory 0) parameters ≤ acceptedRadius →
      ‖populationL2TangentOperator run.fixed parameters‖ ≤ Kcap)
    (hsecondSpatial : ∀ parameters,
      trainableEuclideanDistance (run.postEntryTrajectory 0) parameters ≤ acceptedRadius →
      ∀ eta, 0 ≤ eta → eta ≤ 2 * run.etaInfinity → ∀ x t,
        t ∈ Icc (0 : ℝ) 1 →
        |networkSecondVariationAlong run.fixed parameters
          (populationGradient run.fixed parameters run.target.eval) (-eta * t) x| ≤
            Hf * trainableNormSq
              (populationGradient run.fixed parameters run.target.eval))
    (hmoveSpatial : ∀ parameters,
      trainableEuclideanDistance (run.postEntryTrajectory 0) parameters ≤ acceptedRadius →
      ‖normalizedL2TangentOperator run.fixed parameters -
        normalizedL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤ delta)
    (hentryFilter : ‖positiveRidgeLowFilter
        (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu)
        (residualL2 run.fixed (run.postEntryTrajectory 0)
          run.target.continuous_eval)‖ ≤ Real.sqrt eps / 32)
    (hdriftBudget :
      4 * ((n : ℝ) * delta) * (N : ℝ) * run.etaInfinity * Real.sqrt (2 * E) ≤
        Real.sqrt eps / 32)
    (hTaylorBudget : 2 * Hf * run.etaInfinity * E ≤ Real.sqrt eps / 32)
    (hdeltaSmall : delta ≤ mu / 8) :
    HitsBy run.postEntryLossTrace eps
      (paperHorizon (run.postEntryLossTrace 0) eps
        (run.etaInfinity * ((n : ℝ) * mu) / 2)) := by
  obtain ⟨haccepted, hstep, hdescent⟩ :=
    run.postEntry_fixedFilter_stoppedPathClosure N E acceptedRadius stepRadius
      radius H hacceptedRadius hstepRadius hmargin hH hInfinity hKick
      hstable hentry hpathBudget hstepLocal hTaylor
  have hstepNorm : ∀ m < N,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖populationL2TangentOperator run.fixed (run.postEntryTrajectory m)‖ ≤ 2 := by
    intro m hm
    have hrateUpper :=
      (learningRate_postEntry_bounds
        (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick).2.le
    calc
      _ ≤ (2 * run.etaInfinity) *
          ‖populationL2TangentOperator run.fixed (run.postEntryTrajectory m)‖ :=
        mul_le_mul_of_nonneg_right hrateUpper (norm_nonneg _)
      _ ≤ (2 * run.etaInfinity) * Kcap :=
        mul_le_mul_of_nonneg_left
          (hoperatorSpatial _ (haccepted m hm.le)) (by positivity)
      _ ≤ 2 := hoperatorStab
  have hmove : ∀ m ≤ N,
      ‖normalizedL2TangentOperator run.fixed (run.postEntryTrajectory m) -
        normalizedL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤ delta := by
    intro m hm
    exact hmoveSpatial _ (haccepted m hm)
  have hsecond : ∀ m < N, ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      |networkSecondVariationAlong run.fixed (run.postEntryTrajectory m)
        (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
        (-learningRate run.etaKick run.etaInfinity (m + 1) * t) x| ≤
          Hf * trainableNormSq
            (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval) := by
    intro m hm x t ht
    have hb := learningRate_postEntry_bounds
      (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
    exact hsecondSpatial _ (haccepted m hm.le) _
      (lt_trans hInfinity hb.1).le hb.2.le x t ht
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hmu' : 0 < (n : ℝ) * mu := mul_pos hnpos hmu
  have hlow : ∀ m ≤ N,
      ‖positiveRidgeLowFilter
        (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0))
        (mul_pos hnpos hmu)
        (residualL2 run.fixed (run.postEntryTrajectory m)
          run.target.continuous_eval)‖ ≤ Real.sqrt eps / 8 := by
    intro m hm
    have hbase := run.positiveRidgeLowFilter_residual_localPrefixBudget
      hn hgradient hmu' hInfinity hKick m E Hf delta hHf hdelta
      (fun t ht ↦ hstepNorm t (Nat.lt_of_lt_of_le ht hm))
      (fun t ht ↦ hsecond t (Nat.lt_of_lt_of_le ht hm))
      (fun t ht ↦ hmove t (Nat.le_trans ht.le hm)) hentry
      (fun t ht ↦ hdescent t (Nat.lt_of_lt_of_le ht hm))
    have hdriftPrefix :
        4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) ≤
          Real.sqrt eps / 32 := by
      have hcoeff :
          0 ≤ 4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E) := by
        positivity
      have hmreal : (m : ℝ) ≤ N := by exact_mod_cast hm
      calc
        4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) =
            (4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E)) * m := by ring
        _ ≤ (4 * ((n : ℝ) * delta) * run.etaInfinity * Real.sqrt (2 * E)) * N :=
          mul_le_mul_of_nonneg_left hmreal hcoeff
        _ = 4 * ((n : ℝ) * delta) * (N : ℝ) * run.etaInfinity * Real.sqrt (2 * E) := by ring
        _ ≤ Real.sqrt eps / 32 := hdriftBudget
    calc
      _ ≤ ‖positiveRidgeLowFilter
            (populationL2TangentOperator run.fixed (run.postEntryTrajectory 0))
            (populationL2TangentOperator_quadratic_nonneg run.fixed
              (run.postEntryTrajectory 0))
            (mul_pos hnpos hmu)
            (residualL2 run.fixed (run.postEntryTrajectory 0)
              run.target.continuous_eval)‖ +
          4 * ((n : ℝ) * delta) * (m : ℝ) * run.etaInfinity * Real.sqrt (2 * E) +
          2 * Hf * run.etaInfinity * E := hbase
      _ ≤ Real.sqrt eps / 32 + Real.sqrt eps / 32 + Real.sqrt eps / 32 := by
        gcongr
      _ ≤ Real.sqrt eps / 8 := by
        have hsqrt := Real.sqrt_nonneg eps
        linarith
  have hmovePL : ∀ m ≤ N,
      ‖populationL2TangentOperator run.fixed (run.postEntryTrajectory m) -
        populationL2TangentOperator run.fixed (run.postEntryTrajectory 0)‖ ≤
          (n : ℝ) * mu / 8 := by
    intro m hm
    calc
      _ = (n : ℝ) * ‖normalizedL2TangentOperator run.fixed
            (run.postEntryTrajectory m) - normalizedL2TangentOperator run.fixed
              (run.postEntryTrajectory 0)‖ := by
        rw [populationL2TangentOperator, populationL2TangentOperator, ← smul_sub,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ (n : ℝ) * delta :=
        mul_le_mul_of_nonneg_left (hmove m hm) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * mu / 8 := by
        have hh := mul_le_mul_of_nonneg_left hdeltaSmall (Nat.cast_nonneg n)
        nlinarith
  have hchoice := run.capture_or_populationGradient_pl_of_lowFilterPrefix
    hn hgradient hmu heps.le N hmovePL hlow
  exact run.postEntry_captureBy_paperHorizon_of_captureOrPL
    hn hmu heps hInfinity hKick hrate N hN hdescent hchoice

#print axioms ScheduledMMNNRun.postEntry_captureBy_paperHorizon_of_spatialFixedFilterBudgets

end

end MMNNTrain
