import MMNNTrain.Dynamics.Descent.CandidateRadiusBudget
import MMNNTrain.Dynamics.StoppedPath.InitializedStoppedPrefixCertificate

/-!
The finite stopped-prefix energy budget at a deterministic entry-energy cap.

This is deliberately separate from any covariance or probability argument:
once a run has not already hit the target, its actual paper horizon is
monotone in the entry loss and is bounded by the horizon at the fixed energy
cap.  The existing scalar radius calculation then supplies the stopping
budget without a sample-dependent numerical premise.
-/

namespace MMNNTrain

noncomputable section

/-- Above the target threshold, increasing the entry-energy argument can only
increase the explicit paper horizon. -/
theorem paperHorizon_mono_of_target_lt
    {E E' epsilon rate : ℝ}
    (hepsilon : 0 < epsilon) (hentry : epsilon < E) (henergy : E ≤ E')
    (hrate : 0 < rate) :
    paperHorizon E epsilon rate ≤ paperHorizon E' epsilon rate := by
  have hE : 0 < E := lt_trans hepsilon hentry
  have hlog_arg : 0 < 2 * E / epsilon := by positivity
  unfold paperHorizon
  apply Nat.ceil_le_ceil
  apply mul_le_mul_of_nonneg_left
  · apply Real.log_le_log
    · exact hlog_arg
    · exact (div_le_div_iff_of_pos_right hepsilon).2
        (mul_le_mul_of_nonneg_left henergy (by norm_num))
  · exact (div_pos (by norm_num) hrate).le

/-- The same horizon monotonicity remains valid when the lower entry energy is
zero or already below the target.  This keeps the finite stopped-prefix budget
uniform across the time-zero captured branch. -/
theorem paperHorizon_mono_of_nonneg_of_le
    {E E' epsilon rate : ℝ} (hE : 0 ≤ E) (henergy : E ≤ E')
    (hepsilon : 0 < epsilon) (hrate : 0 < rate) :
    paperHorizon E epsilon rate ≤ paperHorizon E' epsilon rate := by
  by_cases hzero : E = 0
  · simp [paperHorizon, hzero]
  · have hEpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hzero)
    unfold paperHorizon
    apply Nat.ceil_le_ceil
    apply mul_le_mul_of_nonneg_left
    · apply Real.log_le_log
      · exact div_pos (mul_pos (by norm_num) hEpos) hepsilon
      · exact (div_le_div_iff_of_pos_right hepsilon).2
          (mul_le_mul_of_nonneg_left henergy (by norm_num))
    · exact (div_pos (by norm_num) hrate).le

/-- A deterministic entry-energy cap and the manuscript stopped radius imply
the finite candidate-path budget for every run that has not already hit the
target. -/
theorem initializedMMNNPaperHorizon_budget_of_entry_le_and_paperStoppedRadius
    (target : RealTrigPolynomial) {n r : ℕ}
    (etaKick etaInfinity E nmu epsilon : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hentry_upper : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hentry_above : epsilon < initializedMMNNPostEntryLoss target etaKick etaInfinity z 0)
    (hE : 0 < E) (hepsilon : 0 < epsilon) (hetaInfinity : 0 < etaInfinity) (hnmu : 0 < nmu)
    (hstep : etaInfinity * nmu ≤ 1 / 4)
    (hlog : 1 / 2 ≤ Real.log (2 * E / epsilon)) :
    4 * E * etaInfinity *
        initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
      (3 * paperStoppedRadius E epsilon nmu / 4) ^ 2 := by
  have hrate : 0 < etaInfinity * nmu / 2 := by positivity
  have hhorizon : initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
      paperHorizon E epsilon (etaInfinity * nmu / 2) := by
    unfold initializedMMNNPaperHorizon
    apply paperHorizon_mono_of_target_lt
    · exact hepsilon
    · exact hentry_above
    · exact hentry_upper
    · exact hrate
  have hhorizon_real :
      (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z : ℝ) ≤
        paperHorizon E epsilon (etaInfinity * nmu / 2) := by
    exact_mod_cast hhorizon
  have hfactor : 0 ≤ 4 * E * etaInfinity := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hhorizon_real hfactor
  exact hscaled.trans (manuscript_strict_candidate_radius_budget hE hetaInfinity hnmu hstep hlog)

/-- The deterministic stopped-radius budget also holds on the time-zero
captured branch, using only nonnegativity of the actual entry loss. -/
theorem initializedMMNNPaperHorizon_budget_of_nonneg_entry_le_and_paperStoppedRadius
    (target : RealTrigPolynomial) {n r : ℕ}
    (etaKick etaInfinity E nmu epsilon : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hentry_nonneg : 0 ≤ initializedMMNNPostEntryLoss target etaKick etaInfinity z 0)
    (hentry_upper : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hE : 0 < E) (hepsilon : 0 < epsilon) (hetaInfinity : 0 < etaInfinity)
    (hnmu : 0 < nmu) (hstep : etaInfinity * nmu ≤ 1 / 4)
    (hlog : 1 / 2 ≤ Real.log (2 * E / epsilon)) :
    4 * E * etaInfinity *
        initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
      (3 * paperStoppedRadius E epsilon nmu / 4) ^ 2 := by
  have hrate : 0 < etaInfinity * nmu / 2 := by positivity
  have hhorizon : initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
      paperHorizon E epsilon (etaInfinity * nmu / 2) := by
    unfold initializedMMNNPaperHorizon
    exact paperHorizon_mono_of_nonneg_of_le hentry_nonneg hentry_upper hepsilon hrate
  have hhorizon_real :
      (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z : ℝ) ≤
        paperHorizon E epsilon (etaInfinity * nmu / 2) := by
    exact_mod_cast hhorizon
  have hfactor : 0 ≤ 4 * E * etaInfinity := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hhorizon_real hfactor
  exact hscaled.trans (manuscript_strict_candidate_radius_budget hE hetaInfinity hnmu hstep hlog)

end

end MMNNTrain
