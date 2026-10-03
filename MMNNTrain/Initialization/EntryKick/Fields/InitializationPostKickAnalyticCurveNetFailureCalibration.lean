import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCurveNetCalibration
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetGoodEvent
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank

/-!
# Scalar calibration of the analytic-curve-net failure budget

We choose the manuscript Taylor degree, a polynomial coefficient grid with
`n^P` sites per coordinate, the `n`-point source grid, and unit Hoeffding
accuracy.  The analytic-net entropy estimate then reduces the complete
finite-net failure charge to one explicit large-width scalar inequality.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A grid parameter whose number of sites is exactly `n^P`. -/
def analyticCurveNetPolynomialGridParameter (P n : ℕ) : ℕ :=
  n ^ P - 1

theorem analyticCurveNetPolynomialGridParameter_add_one
    (P n : ℕ) (hn : 1 ≤ n) :
    analyticCurveNetPolynomialGridParameter P n + 1 = n ^ P := by
  unfold analyticCurveNetPolynomialGridParameter
  have hpow : 1 ≤ n ^ P := one_le_pow₀ hn
  omega

/-- The remaining scalar inequality after the Taylor-degree entropy bound.
It is an explicit large-width condition with leading entropy
`O((log n)^2 / log log n)`, against the linear Hoeffding exponent. -/
def AnalyticCurveNetHoeffdingCalibrationReady
    (K M N₀ D n : ℕ) : Prop :=
  Real.log 2 +
      40 * (K + M + N₀ + D + 2 : ℕ) ^ 2 *
        (Real.log n) ^ 2 / Real.log (Real.log n) +
      2 * Real.log n ≤
    (n : ℝ) / 4

/-- Rank-dependent calibration condition.  The coefficient-grid entropy is
linear in the hidden rank, exactly as dictated by its `r * (d + 1)` scalar
Taylor coordinates. -/
def AnalyticCurveNetHoeffdingCalibrationReadyAtRank
    (K M N₀ D r n : ℕ) : Prop :=
  Real.log 2 +
      (r : ℝ) *
        (40 * (K + M + N₀ + D + 2 : ℕ) ^ 2 *
          (Real.log n) ^ 2 / Real.log (Real.log n)) +
      2 * Real.log n ≤
    (n : ℝ) / 4

/-- For arbitrary hidden rank, the manuscript degree and polynomial grid have
an exponentially small Hoeffding failure charge once the explicit
rank-weighted entropy lies below one quarter of the width exponent. -/
theorem postKickAnalyticCurveNetFailureBudget_manuscriptSchedule_le_atRank
    (K M N₀ D r n : ℕ) (hn : 2 ≤ n)
    (hell : 0 < Real.log (Real.log n))
    (hready : AnalyticCurveNetHoeffdingCalibrationReadyAtRank
      K M N₀ D r n) :
    postKickAnalyticCurveNetFailureBudget n r
        (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
        (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
        (n - 1) 1 ≤
      Real.exp (-(n : ℝ) / 4) := by
  let A : ℕ := K + M + N₀ + D + 2
  let P : ℕ := K + M + 2
  let d : ℕ := analyticCurveNetTaylorDegree A n
  let L : ℕ := analyticCurveNetPolynomialGridParameter P n
  let S : ℝ := 40 * (A : ℝ) ^ 2 * (Real.log n) ^ 2 /
    Real.log (Real.log n)
  have hn1 : 1 ≤ n := by omega
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : L + 1 = n ^ P :=
    analyticCurveNetPolynomialGridParameter_add_one P n hn1
  have hN : n - 1 + 1 = n := by omega
  have hentropy : ((d + 1 : ℕ) : ℝ) * (P : ℝ) * Real.log n ≤ S := by
    simpa only [A, P, d, S] using
      analyticCurveNetTaylorDegree_entropy_scale K M N₀ D n hn hell
  have hentropyRank :
      (r : ℝ) * (((d + 1 : ℕ) : ℝ) * (P : ℝ) * Real.log n) ≤
        (r : ℝ) * S :=
    mul_le_mul_of_nonneg_left hentropy (Nat.cast_nonneg r)
  have hscalar : Real.log 2 + (r : ℝ) * S + 2 * Real.log n ≤
      (n : ℝ) / 4 := by
    simpa only [AnalyticCurveNetHoeffdingCalibrationReadyAtRank, A, S] using hready
  have hexponent :
      Real.log 2 +
          (r : ℝ) * (((d + 1 : ℕ) : ℝ) * (P : ℝ) * Real.log n) +
          2 * Real.log n - (n : ℝ) / 2 ≤
        -(n : ℝ) / 4 := by
    linarith
  have hpowCurve :
      (((n : ℝ) ^ P) ^ (r * (d + 1))) =
        Real.exp ((r : ℝ) *
          (((d + 1 : ℕ) : ℝ) * (P : ℝ) * Real.log n)) := by
    calc
      (((n : ℝ) ^ P) ^ (r * (d + 1))) =
          (n : ℝ) ^ (P * (r * (d + 1))) := by rw [← pow_mul]
      _ = Real.exp (((P * (r * (d + 1)) : ℕ) : ℝ) * Real.log n) := by
        rw [Real.exp_nat_mul, Real.exp_log hnpos]
      _ = _ := by
        congr 1
        push_cast
        ring
  have hpowGrid : (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
    calc
      (n : ℝ) ^ 2 = Real.exp (Real.log n) ^ 2 := by
        rw [Real.exp_log hnpos]
      _ = Real.exp ((2 : ℕ) * Real.log n) :=
        (Real.exp_nat_mul (Real.log n) 2).symm
      _ = Real.exp (2 * Real.log n) := by norm_num
  change postKickAnalyticCurveNetFailureBudget n r d L (n - 1) 1 ≤ _
  unfold postKickAnalyticCurveNetFailureBudget
  simp only [hL, hN, one_pow, Nat.cast_pow]
  rw [hpowCurve, hpowGrid]
  simp only [one_mul]
  rw [show 2 * Real.exp (-((n : ℝ) / 2)) =
      Real.exp (Real.log 2 + (-((n : ℝ) / 2))) by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  convert hexponent using 1
  ring

/-- The rank-dependent failure calibration transfers directly to the
analytic-net good-event probability estimate. -/
theorem measureReal_initializationPostKickAnalyticCurveNetGoodEvent_manuscriptSchedule_lower_atRank
    (K M N₀ D r n : ℕ) (hn : 2 ≤ n) (hr : r ≠ 0)
    (hell : 0 < Real.log (Real.log n))
    (hready : AnalyticCurveNetHoeffdingCalibrationReadyAtRank
      K M N₀ D r n)
    {B A₀ W H R step : ℝ}
    (hB : 0 ≤ B) (hA₀ : 0 ≤ A₀) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    1 - (fullEntryGaussianFailureBudget n r B A₀ W H +
        Real.exp (-(n : ℝ) / 4)) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickAnalyticCurveNetGoodEvent n r
          (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n - 1) B A₀ W H R step 1) := by
  have hn0 : n ≠ 0 := by omega
  have hN : 0 < n - 1 := by omega
  have hbase := measureReal_initializationPostKickAnalyticCurveNetGoodEvent_lower
    hn0 hr hN hB hA₀ hW hH (by norm_num : (0 : ℝ) ≤ 1)
    (R := R) (step := step)
    (d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
    (L := analyticCurveNetPolynomialGridParameter (K + M + 2) n)
  have hnet := postKickAnalyticCurveNetFailureBudget_manuscriptSchedule_le_atRank
    K M N₀ D r n hn hell hready
  calc
    1 - (fullEntryGaussianFailureBudget n r B A₀ W H +
        Real.exp (-(n : ℝ) / 4)) ≤
      1 - (fullEntryGaussianFailureBudget n r B A₀ W H +
        postKickAnalyticCurveNetFailureBudget n r
          (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n - 1) 1) := by linarith
    _ ≤ _ := hbase

/-- At every fixed nonnegative logarithmic-rank exponent, the rank-weighted
polylogarithmic curve-net entropy is eventually dominated by the linear
Hoeffding exponent.  Thus the scalar calibration condition is automatic at
the manuscript rank `ceil((log n)^R)`. -/
theorem eventually_analyticCurveNetHoeffdingCalibrationReadyAtRank_logarithmicHiddenRank
    (K M N₀ D : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in Filter.atTop,
      AnalyticCurveNetHoeffdingCalibrationReadyAtRank K M N₀ D
        (logarithmicHiddenRank R n) n := by
  let C : ℝ := 40 * (K + M + N₀ + D + 2 : ℕ) ^ 2
  let Q : ℝ := 2 * C + Real.log 2 + 2
  let L : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hlogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hsmallBase : (fun n : ℕ ↦ (L n) ^ (R + 2)) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) := by
    simpa [L, Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop (R + 2) (by norm_num : (0 : ℝ) < 1)).comp_tendsto
        tendsto_natCast_atTop_atTop
  have hsmall : (fun n : ℕ ↦ (4 * Q) * (L n) ^ (R + 2)) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) := by
    simpa only [L, Function.comp_apply] using hsmallBase.const_mul_left (4 * Q)
  have hL : Filter.Tendsto L Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.eventuallyLE,
    hL.eventually (Filter.eventually_ge_atTop (Real.exp 1))] with n hsmall hLlarge
  have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hLpos : 0 < L n := (Real.exp_pos 1).trans_le hLlarge
  have hLone : 1 ≤ L n := (Real.one_le_exp (by norm_num)).trans hLlarge
  have hellone : 1 ≤ Real.log (L n) := by
    exact (Real.le_log_iff_exp_le hLpos).2 hLlarge
  have hpowNonneg : 0 ≤ (L n) ^ (R + 2) := Real.rpow_nonneg hLpos.le _
  have hQpow : Q * (L n) ^ (R + 2) ≤ (n : ℝ) / 4 := by
    have habs : |(4 * Q) * (L n) ^ (R + 2)| ≤ |(n : ℝ)| := by
      simpa only [Real.norm_eq_abs] using hsmall
    rw [abs_of_nonneg hnnonneg] at habs
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hQ) hpowNonneg)] at habs
    linarith
  have hRank : (logarithmicHiddenRank R n : ℝ) ≤ 2 * (L n) ^ R := by
    have hceil : (logarithmicHiddenRank R n : ℝ) < (L n) ^ R + 1 := by
      unfold logarithmicHiddenRank
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg hLpos.le _)
    have hpone : 1 ≤ (L n) ^ R := Real.one_le_rpow hLone hR
    linarith
  have hS : C * (L n) ^ 2 / Real.log (L n) ≤ C * (L n) ^ 2 := by
    exact div_le_self (mul_nonneg hC (sq_nonneg _)) hellone
  have hRankEntropy :
      (logarithmicHiddenRank R n : ℝ) *
          (C * (L n) ^ 2 / Real.log (L n)) ≤
        2 * C * (L n) ^ (R + 2) := by
    calc
      _ ≤ (2 * (L n) ^ R) * (C * (L n) ^ 2) := by
        exact mul_le_mul hRank hS
          (div_nonneg (mul_nonneg hC (sq_nonneg _)) (by positivity))
          (mul_nonneg (by positivity) (Real.rpow_nonneg hLpos.le _))
      _ = 2 * C * ((L n) ^ R * (L n) ^ 2) := by ring
      _ = 2 * C * (L n) ^ (R + 2) := by
        rw [show (L n) ^ 2 = (L n) ^ (2 : ℝ) by
          exact (Real.rpow_two _).symm, ← Real.rpow_add hLpos]
  have hLlePow : L n ≤ (L n) ^ (R + 2) := by
    calc
      L n = (L n) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (L n) ^ (R + 2) :=
        Real.rpow_le_rpow_of_exponent_le hLone (by linarith)
  have honelePow : 1 ≤ (L n) ^ (R + 2) :=
    Real.one_le_rpow hLone (by linarith)
  unfold AnalyticCurveNetHoeffdingCalibrationReadyAtRank
  change Real.log 2 + (logarithmicHiddenRank R n : ℝ) *
      (C * (L n) ^ 2 / Real.log (L n)) + 2 * L n ≤ (n : ℝ) / 4
  calc
    Real.log 2 + (logarithmicHiddenRank R n : ℝ) *
        (C * (L n) ^ 2 / Real.log (L n)) + 2 * L n ≤
      Q * (L n) ^ (R + 2) := by
        dsimp only [Q]
        nlinarith
    _ ≤ (n : ℝ) / 4 := hQpow

/-- The scalar closure in its directly usable form: at logarithmic hidden
rank, the scheduled analytic-net failure budget is eventually at most
`exp (-n/4)` with no residual numerical premise. -/
theorem eventually_postKickAnalyticCurveNetFailureBudget_manuscriptSchedule_logarithmicHiddenRank_le
    (K M N₀ D : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in Filter.atTop,
      postKickAnalyticCurveNetFailureBudget n (logarithmicHiddenRank R n)
          (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n - 1) 1 ≤
        Real.exp (-(n : ℝ) / 4) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp hlog
  filter_upwards [Filter.eventually_ge_atTop 2,
    hloglog.eventually (Filter.eventually_gt_atTop 0),
    eventually_analyticCurveNetHoeffdingCalibrationReadyAtRank_logarithmicHiddenRank
      K M N₀ D hR] with n hn hell hready
  exact postKickAnalyticCurveNetFailureBudget_manuscriptSchedule_le_atRank
    K M N₀ D (logarithmicHiddenRank R n) n hn hell hready

/-- At the explicit polynomial-grid/manuscript-degree schedule, the entire
analytic-net Hoeffding failure budget is exponentially small in width. -/
theorem postKickAnalyticCurveNetFailureBudget_manuscriptSchedule_le
    (K M N₀ D n : ℕ) (hn : 2 ≤ n)
    (hell : 0 < Real.log (Real.log n))
    (hready : AnalyticCurveNetHoeffdingCalibrationReady K M N₀ D n) :
    postKickAnalyticCurveNetFailureBudget n 1
        (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
        (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
        (n - 1) 1 ≤
      Real.exp (-(n : ℝ) / 4) := by
  let A : ℕ := K + M + N₀ + D + 2
  let P : ℕ := K + M + 2
  let d : ℕ := analyticCurveNetTaylorDegree A n
  let L : ℕ := analyticCurveNetPolynomialGridParameter P n
  let S : ℝ := 40 * (A : ℝ) ^ 2 * (Real.log n) ^ 2 /
    Real.log (Real.log n)
  have hn1 : 1 ≤ n := by omega
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : L + 1 = n ^ P := by
    exact analyticCurveNetPolynomialGridParameter_add_one P n hn1
  have hN : n - 1 + 1 = n := by omega
  have hentropy : ((d + 1 : ℕ) : ℝ) * (P : ℝ) * Real.log n ≤ S := by
    simpa only [A, P, d, S] using
      analyticCurveNetTaylorDegree_entropy_scale K M N₀ D n hn hell
  have hscalar : Real.log 2 + S + 2 * Real.log n ≤ (n : ℝ) / 4 := by
    simpa only [AnalyticCurveNetHoeffdingCalibrationReady, A, S] using hready
  have hexponent :
      Real.log 2 + (((d + 1 : ℕ) : ℝ) * (P : ℝ) * Real.log n) +
          2 * Real.log n - (n : ℝ) / 2 ≤
        -(n : ℝ) / 4 := by
    linarith
  have hpowCurve :
      (((n : ℝ) ^ P) ^ (d + 1)) =
        Real.exp ((((d + 1 : ℕ) : ℝ) * (P : ℝ)) * Real.log n) := by
    calc
      (((n : ℝ) ^ P) ^ (d + 1)) =
          (n : ℝ) ^ (P * (d + 1)) := by rw [pow_mul]
      _ = Real.exp (((P * (d + 1) : ℕ) : ℝ) * Real.log n) := by
        rw [Real.exp_nat_mul, Real.exp_log hnpos]
      _ = _ := by
        congr 1
        push_cast
        ring
  have hpowGrid : (n : ℝ) ^ 2 =
      Real.exp (2 * Real.log n) := by
    calc
      (n : ℝ) ^ 2 = Real.exp (Real.log n) ^ 2 := by
        rw [Real.exp_log hnpos]
      _ = Real.exp ((2 : ℕ) * Real.log n) :=
        (Real.exp_nat_mul (Real.log n) 2).symm
      _ = Real.exp (2 * Real.log n) := by norm_num
  change postKickAnalyticCurveNetFailureBudget n 1 d L (n - 1) 1 ≤ _
  unfold postKickAnalyticCurveNetFailureBudget
  simp only [one_mul, hL, hN, one_pow, Nat.cast_pow]
  rw [hpowCurve, hpowGrid]
  rw [show 2 * Real.exp (-((n : ℝ) / 2)) =
      Real.exp (Real.log 2 + (-((n : ℝ) / 2))) by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  convert hexponent using 1
  ring

/-- Consequently the analytic-net good event has its exact full-entry charge
plus only an `exp (-n/4)` net charge at the explicit schedule. -/
theorem measureReal_initializationPostKickAnalyticCurveNetGoodEvent_manuscriptSchedule_lower
    (K M N₀ D n : ℕ) (hn : 2 ≤ n)
    (hell : 0 < Real.log (Real.log n))
    (hready : AnalyticCurveNetHoeffdingCalibrationReady K M N₀ D n)
    {B A₀ W H R step : ℝ}
    (hB : 0 ≤ B) (hA₀ : 0 ≤ A₀) (hW : 0 ≤ W) (hH : 0 ≤ H) :
    1 - (fullEntryGaussianFailureBudget n 1 B A₀ W H +
        Real.exp (-(n : ℝ) / 4)) ≤
      (initializationProbabilitySpace n 1 :
        Measure (InitializationCoordinate n 1 → ℝ)).real
        (initializationPostKickAnalyticCurveNetGoodEvent n 1
          (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n - 1) B A₀ W H R step 1) := by
  have hn0 : n ≠ 0 := by omega
  have hN : 0 < n - 1 := by omega
  have hbase := measureReal_initializationPostKickAnalyticCurveNetGoodEvent_lower
    hn0 one_ne_zero hN hB hA₀ hW hH (by norm_num : (0 : ℝ) ≤ 1)
    (R := R) (step := step)
    (d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
    (L := analyticCurveNetPolynomialGridParameter (K + M + 2) n)
  have hnet := postKickAnalyticCurveNetFailureBudget_manuscriptSchedule_le
    K M N₀ D n hn hell hready
  calc
    1 - (fullEntryGaussianFailureBudget n 1 B A₀ W H +
        Real.exp (-(n : ℝ) / 4)) ≤
      1 - (fullEntryGaussianFailureBudget n 1 B A₀ W H +
        postKickAnalyticCurveNetFailureBudget n 1
          (analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n)
          (analyticCurveNetPolynomialGridParameter (K + M + 2) n)
          (n - 1) 1) := by linarith
    _ ≤ _ := hbase

end

end MMNNTrain
