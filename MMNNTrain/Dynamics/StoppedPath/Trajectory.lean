import MMNNTrain.Dynamics.Descent.Descent
import MMNNTrain.Dynamics.Schedules.Schedule
import Mathlib.Tactic

/-!
## Mathematical correspondence

Role: Trajectory-to-capture scaffold.
Mathematical content: A trajectory satisfying the descent, stability, and PL conditions captures
epsilon by the explicit paper horizon.
Lean entry: `TrajectoryConditions.captureBy_paperHorizon`.
Manuscript references (secondary): `lem: decay`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
The deterministic ``capture from trajectory conditions'' reduction from
`lem: decay` in `MMNN_GD.tex`.

This module starts after Taylor's theorem has supplied a one-step descent
inequality.  It proves, without assuming a contraction as a field, that the
paper's Hessian stability, step-size bounds, and PL inequality imply the
`OneStepDescent` interface used by the first-hitting theorem.
-/

namespace MMNNTrain

/-- Trajectory-level hypotheses in the first reduction of the manuscript.

`gradientSq t` represents `‖∇ L(θ_t)‖²`; `nmu` represents `n * μ`.  The
`taylor_descent` field is precisely the scalar consequence of the integral
Taylor formula and the loss-Hessian bound. -/
structure TrajectoryConditions
    (loss gradientSq step : ℕ → ℝ)
    (etaInfinity hessianBound nmu : ℝ) : Prop where
  loss_nonneg : ∀ t, 0 ≤ loss t
  gradientSq_nonneg : ∀ t, 0 ≤ gradientSq t
  etaInfinity_nonneg : 0 ≤ etaInfinity
  hessian_nonneg : 0 ≤ hessianBound
  nmu_nonneg : 0 ≤ nmu
  step_lower : ∀ t, etaInfinity ≤ step t
  step_upper : ∀ t, step t ≤ 2 * etaInfinity
  stability : 2 * etaInfinity * hessianBound ≤ 1
  rate_le_one : etaInfinity * nmu / 2 ≤ 1
  taylor_descent : ∀ t,
    loss (t + 1) ≤ loss t -
      step t * (1 - hessianBound * step t / 2) * gradientSq t
  pl : ∀ t, nmu * loss t ≤ gradientSq t

/-- The post-entry contraction rate appearing in `main geometric conclusion`.
-/
noncomputable def TrajectoryConditions.rate
    {loss gradientSq step : ℕ → ℝ}
    {etaInfinity hessianBound nmu : ℝ}
    (_conditions : TrajectoryConditions loss gradientSq step etaInfinity hessianBound nmu) :
    ℝ := etaInfinity * nmu / 2

/-- A Taylor/PL trajectory satisfies the scalar one-step contraction used by
the first-hitting core. -/
theorem TrajectoryConditions.toOneStepDescent
    {loss gradientSq step : ℕ → ℝ}
    {etaInfinity hessianBound nmu : ℝ}
    (conditions :
      TrajectoryConditions loss gradientSq step etaInfinity hessianBound nmu) :
    OneStepDescent loss (conditions.rate) := by
  refine ⟨conditions.loss_nonneg 0, ?_, conditions.rate_le_one, ?_⟩
  · exact div_nonneg (mul_nonneg conditions.etaInfinity_nonneg conditions.nmu_nonneg)
      (by norm_num)
  · intro t
    have hstep_nonneg : 0 ≤ step t :=
      conditions.etaInfinity_nonneg.trans (conditions.step_lower t)
    have hcurvature : hessianBound * step t ≤ 1 := by
      calc
        hessianBound * step t ≤ hessianBound * (2 * etaInfinity) := by
          exact mul_le_mul_of_nonneg_left (conditions.step_upper t)
            conditions.hessian_nonneg
        _ = 2 * etaInfinity * hessianBound := by ring
        _ ≤ 1 := conditions.stability
    have hfactor_half : (1 : ℝ) / 2 ≤ 1 - hessianBound * step t / 2 := by
      linarith
    have hfirst : etaInfinity / 2 ≤
        step t * (1 - hessianBound * step t / 2) := by
      calc
        etaInfinity / 2 ≤ step t / 2 := by linarith [conditions.step_lower t]
        _ = step t * ((1 : ℝ) / 2) := by ring
        _ ≤ step t * (1 - hessianBound * step t / 2) :=
          mul_le_mul_of_nonneg_left hfactor_half hstep_nonneg
    have hgradient : etaInfinity / 2 * gradientSq t ≤
        step t * (1 - hessianBound * step t / 2) * gradientSq t := by
      exact mul_le_mul_of_nonneg_right hfirst (conditions.gradientSq_nonneg t)
    have hpl_scaled : (etaInfinity / 2) * (nmu * loss t) ≤
        (etaInfinity / 2) * gradientSq t := by
      exact mul_le_mul_of_nonneg_left (conditions.pl t)
        (div_nonneg conditions.etaInfinity_nonneg (by norm_num))
    have hdecrease : conditions.rate * loss t ≤
        step t * (1 - hessianBound * step t / 2) * gradientSq t := by
      calc
        conditions.rate * loss t = (etaInfinity / 2) * (nmu * loss t) := by
          simp only [TrajectoryConditions.rate]
          ring
        _ ≤ (etaInfinity / 2) * gradientSq t := hpl_scaled
        _ ≤ step t * (1 - hessianBound * step t / 2) * gradientSq t := hgradient
    calc
      loss (t + 1) ≤ loss t -
          step t * (1 - hessianBound * step t / 2) * gradientSq t :=
        conditions.taylor_descent t
      _ ≤ loss t - conditions.rate * loss t := sub_le_sub_left hdecrease _
      _ = (1 - conditions.rate) * loss t := by ring

/-- The trajectory conditions specialized to the post-entry portion of the
two-stage schedule.  This removes the schedule sandwich from the analytic
event: it is supplied by `learningRate_postEntry_bounds`. -/
structure ScheduledTrajectoryConditions
    (loss gradientSq : ℕ → ℝ)
    (etaKick etaInfinity hessianBound nmu : ℝ) : Prop where
  loss_nonneg : ∀ t, 0 ≤ loss t
  gradientSq_nonneg : ∀ t, 0 ≤ gradientSq t
  etaInfinity_pos : 0 < etaInfinity
  etaInfinity_lt_kick : etaInfinity < etaKick
  hessian_nonneg : 0 ≤ hessianBound
  nmu_nonneg : 0 ≤ nmu
  stability : 2 * etaInfinity * hessianBound ≤ 1
  rate_le_one : etaInfinity * nmu / 2 ≤ 1
  taylor_descent : ∀ t,
    loss (t + 1) ≤ loss t -
      learningRate etaKick etaInfinity (t + 1) *
        (1 - hessianBound * learningRate etaKick etaInfinity (t + 1) / 2) *
          gradientSq t
  pl : ∀ t, nmu * loss t ≤ gradientSq t

/-- Specialize the generic trajectory reduction to the exact post-entry
schedule from the manuscript. -/
theorem ScheduledTrajectoryConditions.toTrajectoryConditions
    {loss gradientSq : ℕ → ℝ}
    {etaKick etaInfinity hessianBound nmu : ℝ}
    (conditions :
      ScheduledTrajectoryConditions loss gradientSq etaKick etaInfinity hessianBound nmu) :
    TrajectoryConditions loss gradientSq
      (fun t => learningRate etaKick etaInfinity (t + 1))
      etaInfinity hessianBound nmu := by
  refine {
    loss_nonneg := conditions.loss_nonneg
    gradientSq_nonneg := conditions.gradientSq_nonneg
    etaInfinity_nonneg := conditions.etaInfinity_pos.le
    hessian_nonneg := conditions.hessian_nonneg
    nmu_nonneg := conditions.nmu_nonneg
    step_lower := ?_
    step_upper := ?_
    stability := conditions.stability
    rate_le_one := conditions.rate_le_one
    taylor_descent := conditions.taylor_descent
    pl := conditions.pl }
  · intro t
    exact (learningRate_postEntry_bounds
      (Nat.succ_le_succ (Nat.zero_le t))
      conditions.etaInfinity_pos conditions.etaInfinity_lt_kick).1.le
  · intro t
    exact (learningRate_postEntry_bounds
      (Nat.succ_le_succ (Nat.zero_le t))
      conditions.etaInfinity_pos conditions.etaInfinity_lt_kick).2.le

/-- The deterministic first reduction, including the manuscript's explicit
logarithmic horizon. -/
theorem TrajectoryConditions.captureBy_paperHorizon
    {loss gradientSq step : ℕ → ℝ}
    {etaInfinity hessianBound nmu ε : ℝ}
    (conditions :
      TrajectoryConditions loss gradientSq step etaInfinity hessianBound nmu)
    (hε : 0 < ε) (hεE : ε < loss 0)
    (hetaInfinity : 0 < etaInfinity) (hnmu : 0 < nmu) :
    HitsBy loss ε (paperHorizon (loss 0) ε (etaInfinity * nmu / 2)) := by
  exact hitsBy_paperHorizon conditions.toOneStepDescent hε hεE
    (div_pos (mul_pos hetaInfinity hnmu) (by norm_num))

/-- The first-hitting conclusion for a trajectory using the prescribed
post-entry schedule. -/
theorem ScheduledTrajectoryConditions.captureBy_paperHorizon
    {loss gradientSq : ℕ → ℝ}
    {etaKick etaInfinity hessianBound nmu ε : ℝ}
    (conditions :
      ScheduledTrajectoryConditions loss gradientSq etaKick etaInfinity hessianBound nmu)
    (hε : 0 < ε) (hεE : ε < loss 0) (hnmu : 0 < nmu) :
    HitsBy loss ε (paperHorizon (loss 0) ε (etaInfinity * nmu / 2)) := by
  exact conditions.toTrajectoryConditions.captureBy_paperHorizon hε hεE
    conditions.etaInfinity_pos hnmu

end MMNNTrain
