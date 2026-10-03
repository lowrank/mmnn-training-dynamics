import MMNNTrain.Dynamics.Schedules.HorizonComparison

/-!
The scalar radius budget used by the candidate-segment stopped-region
argument.  This discharges the ceiling arithmetic behind the manuscript's
strict `3 rho / 4` accepted-path reserve.
-/

namespace MMNNTrain

noncomputable section

/-- The manuscript's stopped-ball radius at entry energy `E`, target
threshold `epsilon`, and PL scale `nmu`. -/
def paperStoppedRadius (E epsilon nmu : ℝ) : ℝ :=
  4 * Real.sqrt (2 * E / nmu * Real.log (2 * E / epsilon))

/-- The stopped radius is nonnegative. -/
theorem paperStoppedRadius_nonneg (E epsilon nmu : ℝ) :
    0 ≤ paperStoppedRadius E epsilon nmu := by
  unfold paperStoppedRadius
  positivity

/-- Squaring the stopped radius gives the exact scalar quantity used in the
manuscript's path budget. -/
theorem paperStoppedRadius_sq
    {E epsilon nmu : ℝ} (hE : 0 ≤ E) (hnmu : 0 < nmu)
    (hlog : 0 ≤ Real.log (2 * E / epsilon)) :
    paperStoppedRadius E epsilon nmu ^ 2 =
      32 * E / nmu * Real.log (2 * E / epsilon) := by
  have hinside : 0 ≤ 2 * E / nmu * Real.log (2 * E / epsilon) := by positivity
  unfold paperStoppedRadius
  rw [mul_pow, Real.sq_sqrt hinside]
  ring

/-- A direct threshold comparison supplies the logarithmic budget used by the
manuscript radius selector. -/
theorem logarithmic_budget_of_exp_half_mul_epsilon_le
    {E epsilon : ℝ} (hE : 0 < E) (hepsilon : 0 < epsilon)
    (hthreshold : Real.exp (1 / 2 : ℝ) * epsilon ≤ 2 * E) :
    1 / 2 ≤ Real.log (2 * E / epsilon) := by
  have harg : 0 < 2 * E / epsilon := by positivity
  rw [Real.le_log_iff_exp_le harg]
  exact (le_div_iff₀ hepsilon).2 hthreshold

/-- The explicit threshold comparison also makes the manuscript stopped
radius strictly positive. -/
theorem paperStoppedRadius_pos_of_exp_half_mul_epsilon_le
    {E epsilon nmu : ℝ} (hE : 0 < E) (hepsilon : 0 < epsilon)
    (hnmu : 0 < nmu)
    (hthreshold : Real.exp (1 / 2 : ℝ) * epsilon ≤ 2 * E) :
    0 < paperStoppedRadius E epsilon nmu := by
  have hlog := logarithmic_budget_of_exp_half_mul_epsilon_le hE hepsilon hthreshold
  unfold paperStoppedRadius
  apply mul_pos (by norm_num)
  apply Real.sqrt_pos.2
  positivity

/-- The manuscript's step-size and logarithmic lower bounds absorb the
ceiling term in the exact paper horizon and leave the strict three-quarter
accepted-path radius reserve. -/
theorem manuscript_strict_candidate_radius_budget
    {E epsilon etaInfinity nmu : ℝ}
    (hE : 0 < E) (hetaInfinity : 0 < etaInfinity) (hnmu : 0 < nmu)
    (hstep : etaInfinity * nmu ≤ 1 / 4)
    (hlog : 1 / 2 ≤ Real.log (2 * E / epsilon)) :
    4 * E * etaInfinity *
        paperHorizon E epsilon (etaInfinity * nmu / 2) ≤
      (3 * paperStoppedRadius E epsilon nmu / 4) ^ 2 := by
  let L : ℝ := Real.log (2 * E / epsilon)
  have hLnonneg : 0 ≤ L := by linarith
  have hetaNmu : 0 < etaInfinity * nmu := mul_pos hetaInfinity hnmu
  have hsource : 0 ≤ (2 / (etaInfinity * nmu / 2)) * L := by positivity
  have hceil : (paperHorizon E epsilon (etaInfinity * nmu / 2) : ℝ) <
      (2 / (etaInfinity * nmu / 2)) * L + 1 :=
    Nat.ceil_lt_add_one hsource
  have hceil_rewrite : (2 / (etaInfinity * nmu / 2)) * L =
      4 / (etaInfinity * nmu) * L := by
    field_simp
    ring
  rw [hceil_rewrite] at hceil
  have hsmallLog : 2 * etaInfinity * nmu ≤ L := by
    change 2 * etaInfinity * nmu ≤ Real.log (2 * E / epsilon)
    nlinarith
  have hrounding : 4 * E * etaInfinity ≤ 2 * E / nmu * L := by
    calc
      4 * E * etaInfinity = (2 * E / nmu) * (2 * etaInfinity * nmu) := by
        field_simp
        ring
      _ ≤ (2 * E / nmu) * L :=
        mul_le_mul_of_nonneg_left hsmallLog (by positivity)
  have hceilingBudget : 4 * E * etaInfinity *
      (4 / (etaInfinity * nmu) * L + 1) ≤ 18 * E / nmu * L := by
    calc
      4 * E * etaInfinity * (4 / (etaInfinity * nmu) * L + 1) =
          16 * E / nmu * L + 4 * E * etaInfinity := by
        field_simp
        ring
      _ ≤ 16 * E / nmu * L + 2 * E / nmu * L :=
        add_le_add_right hrounding _
      _ = 18 * E / nmu * L := by ring
  have hscaledCeil : 4 * E * etaInfinity *
      (paperHorizon E epsilon (etaInfinity * nmu / 2) : ℝ) ≤
      4 * E * etaInfinity * (4 / (etaInfinity * nmu) * L + 1) :=
    mul_le_mul_of_nonneg_left hceil.le (by positivity)
  have hradiusSq := paperStoppedRadius_sq hE.le hnmu hLnonneg
  calc
    4 * E * etaInfinity * paperHorizon E epsilon (etaInfinity * nmu / 2) ≤
        18 * E / nmu * L := hscaledCeil.trans hceilingBudget
    _ = (9 / 16 : ℝ) * (32 * E / nmu * L) := by ring
    _ = (9 / 16 : ℝ) * paperStoppedRadius E epsilon nmu ^ 2 := by
      rw [hradiusSq]
    _ = (3 * paperStoppedRadius E epsilon nmu / 4) ^ 2 := by ring

end

end MMNNTrain
