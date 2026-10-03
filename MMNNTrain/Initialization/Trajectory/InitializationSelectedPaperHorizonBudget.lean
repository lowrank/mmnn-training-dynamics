import MMNNTrain.Initialization.Trajectory.InitializationHorizonBudgetAsymptotics
import MMNNTrain.Dynamics.Schedules.HorizonComparison
import MMNNTrain.Dynamics.Descent.ManuscriptScalarCandidate

/-!
The concrete selected-parameter version of the paper-horizon comparison.

The asymptotic budget is not used as an assumption: it is supplied by the
selected exponents.  The additional positivity of `zeta` is exactly what is
needed to make the inverse-log tolerance eventually smaller than a fixed
positive energy cap.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The selected inverse-log tolerance eventually gives the full scalar
paper-horizon bound, including the one-step source-index offset. -/
theorem eventually_selected_paperHorizon_succ_le_selectedLogarithmicHorizon
    (Kanc Q lambda deltaExp zeta energyCap : ℝ)
    (hKanc : 0 ≤ Kanc) (hQ : 0 < Q) (hlambda : 0 < lambda)
    (hdelta : 0 < deltaExp) (hzeta : 0 < zeta) (henergyCap : 0 < energyCap) :
    ∀ᶠ n : ℕ in atTop,
      0 < logarithmicTailTolerance n zeta ∧
      logarithmicTailTolerance n zeta < energyCap ∧
      1 ≤ (Real.log (n : ℝ)) ^ selectedTimeExponent Kanc Q lambda deltaExp ∧
      paperHorizon energyCap (logarithmicTailTolerance n zeta)
          (etaInfinity n (selectedStepExponent Kanc deltaExp) *
            ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 2) + 1 ≤
        logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp) := by
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogOne : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
    hlogAtTop.eventually (eventually_gt_atTop 1)
  have htimePos : 0 < selectedTimeExponent Kanc Q lambda deltaExp :=
    selectedTimeExponent_pos hKanc hQ hlambda hdelta
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlogOne,
    eventually_logarithmicTailTolerance_lt hzeta henergyCap,
    eventually_selected_horizon_budget_parameters
      Kanc Q lambda deltaExp zeta energyCap hKanc hQ hlambda hdelta henergyCap]
      with n hn hlog htol hbudget
  have hepsilon : 0 < logarithmicTailTolerance n zeta :=
    logarithmicTailTolerance_pos hn zeta
  have henergy : logarithmicTailTolerance n zeta < energyCap := htol
  have hhorizonNontrivial :
      1 ≤ (Real.log (n : ℝ)) ^ selectedTimeExponent Kanc Q lambda deltaExp := by
    exact Real.one_le_rpow hlog.le htimePos.le
  have hrate : 0 <
      etaInfinity n (selectedStepExponent Kanc deltaExp) *
        ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 2 := by
    apply div_pos
    · apply mul_pos
      · exact etaInfinity_pos hn
      · apply mul_pos
        · exact_mod_cast (Nat.zero_lt_of_lt hn)
        · exact Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hn)) _
    · norm_num
  have hpaper := paperHorizon_succ_le_selectedLogarithmicHorizon
    (E := energyCap) (ε := logarithmicTailTolerance n zeta)
    (rate := etaInfinity n (selectedStepExponent Kanc deltaExp) *
      ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 2)
    (Kanc := Kanc) (Q := Q) (lambda := lambda) (deltaExp := deltaExp)
    (n := n) hepsilon henergy hrate hbudget
  exact ⟨hepsilon, henergy, hhorizonNontrivial, hpaper⟩

/-- The same horizon bound expressed with the literal manuscript ridge scale
`mu = q / Lambda`, rather than its inverse-power normal form. -/
theorem eventually_selected_paperHorizon_succ_le_selectedLogarithmicHorizon_of_ridgeScale
    (Kanc Q lambda deltaExp zeta energyCap : ℝ)
    (hKanc : 0 ≤ Kanc) (hQ : 0 < Q) (hlambda : 0 < lambda)
    (hdelta : 0 < deltaExp) (hzeta : 0 < zeta) (henergyCap : 0 < energyCap) :
    ∀ᶠ n : ℕ in atTop,
      0 < logarithmicTailTolerance n zeta ∧
      logarithmicTailTolerance n zeta < energyCap ∧
      1 ≤ (Real.log (n : ℝ)) ^ selectedTimeExponent Kanc Q lambda deltaExp ∧
      paperHorizon energyCap (logarithmicTailTolerance n zeta)
          (etaInfinity n (selectedStepExponent Kanc deltaExp) *
            ((n : ℝ) * manuscriptRidgeScale n Q lambda) / 2) + 1 ≤
        logarithmicHorizon n (selectedTimeExponent Kanc Q lambda deltaExp) := by
  have hbase := eventually_selected_paperHorizon_succ_le_selectedLogarithmicHorizon
    Kanc Q lambda deltaExp zeta energyCap hKanc hQ hlambda hdelta hzeta henergyCap
  have hlog : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) := by
    have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact hlogAtTop.eventually (eventually_gt_atTop 1)
  filter_upwards [hbase, hlog] with n hbase hlog
  rcases hbase with ⟨heps, hlt, hnontriv, hpaper⟩
  refine ⟨heps, hlt, hnontriv, ?_⟩
  have heq := manuscriptRidgeScale_eq_inverseLogPower
    (n := n) (Q := Q) (lambda := lambda) (lt_trans zero_lt_one hlog)
  rw [heq]
  exact hpaper

end

end MMNNTrain
