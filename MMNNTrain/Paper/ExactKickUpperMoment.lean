import MMNNTrain.Paper.ExactKick
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: Converts exponential scalar tails to real-power moments and applies that
conversion to fixed-section exact-kick coordinates.
Lean entry: `lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_rowCovariance_rowFourth`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Layer-cake moments for the exact-kick score tails

The fixed-section exact-score theorem in `Paper/ExactKick` gives a Gaussian
tail for its linear part and an exponential tail for its centered quadratic
part.  This file isolates the reusable layer-cake conversion from a scalar
exponential tail to an explicit `L^p` moment.  The chart-uniform Sobolev lift
is intentionally not claimed here.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem lintegral_rpow_eq_lintegral_meas_lt_mul_local
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ}
    (hnonneg : 0 ≤ᵐ[μ] f) (hmeas : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0,
        μ {ω | t < f ω} * ENNReal.ofReal (t ^ (p - 1)) := by
  have hprimitive : ∀ x : ℝ, (∫ t : ℝ in 0..x, t ^ (p - 1)) = x ^ p / p := by
    intro x
    rw [integral_rpow (Or.inl (by linarith : -1 < p - 1))]
    simp [Real.zero_rpow hp.ne']
  let g : ℝ → ℝ := fun t ↦ t ^ (p - 1)
  let G : Ω → ℝ := fun ω ↦ ∫ t : ℝ in 0..f ω, g t
  have hG_eq : G = fun ω ↦ f ω ^ p / p := by
    funext ω
    exact hprimitive (f ω)
  have hGmeas : AEMeasurable G μ := by
    rw [hG_eq]
    exact (hmeas.pow ((measurable_const (a := p)).aemeasurable (μ := μ))).div_const p
  have hg_nonneg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (mem_Ioi.mp ht).le _
  have hg_interval : ∀ t > 0, IntervalIntegrable g volume 0 t := by
    intro t ht
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ hnonneg hmeas
    hg_interval hg_nonneg
  calc
    ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ =
        ∫⁻ ω, ENNReal.ofReal p * ENNReal.ofReal (G ω) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards with ω
      rw [← ENNReal.ofReal_mul hp.le, hG_eq]
      congr 1
      field_simp [hp.ne']
    _ = ENNReal.ofReal p * ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ :=
      lintegral_const_mul'' _ (ENNReal.measurable_ofReal.comp_aemeasurable hGmeas)
    _ = ENNReal.ofReal p *
        (∫⁻ t in Ioi 0, μ {ω | t < f ω} * ENNReal.ofReal (t ^ (p - 1))) := by
      rw [← hlayer]

/-- Layer cake converts an exponential scalar tail into the corresponding
power moment.  The factorial-scale bound is what yields an `O(p)` norm after
taking the `p`th root. -/
theorem lintegral_abs_rpow_le_of_exponential_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : AEMeasurable f μ) {p rate C : ℝ}
    (hp : 0 < p) (hrate : 0 < rate) (hC : 0 ≤ C)
    (htail : ∀ t, 0 < t → μ.real {ω | t < |f ω|} ≤ C * Real.exp (-(rate * t))) :
    ∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂μ ≤
      ENNReal.ofReal (C * p * (1 / rate) ^ p * Real.Gamma p) := by
  have hnonneg : 0 ≤ᵐ[μ] fun ω ↦ |f ω| := Filter.Eventually.of_forall fun ω ↦ abs_nonneg _
  have htailMeasure (t : ℝ) (ht : 0 < t) :
      μ {ω | t < |f ω|} ≤ ENNReal.ofReal (C * Real.exp (-(rate * t))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (htail t ht)
  have hbase : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(rate * t)))
      (Ioi 0) volume := by
    refine .of_integral_ne_zero ?_
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp hrate]
    positivity
  have hmajorant : IntegrableOn (fun t : ℝ ↦
      C * (t ^ (p - 1) * Real.exp (-(rate * t)))) (Ioi 0) volume := hbase.const_mul C
  have hmajorant_nonneg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ C * (t ^ (p - 1) * Real.exp (-(rate * t))) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg hC (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
  have htailIntegral :
      (∫⁻ t in Ioi (0 : ℝ), μ {ω | t < |f ω|} *
        ENNReal.ofReal (t ^ (p - 1))) ≤
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ),
        C * (t ^ (p - 1) * Real.exp (-(rate * t)))) := by
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (C * (t ^ (p - 1) * Real.exp (-(rate * t)))) := by
        apply lintegral_mono_ae
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        have hfactor : 0 ≤ C * Real.exp (-(rate * t)) := mul_nonneg hC (Real.exp_nonneg _)
        have hpower : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg ht.le _
        calc
          μ {ω | t < |f ω|} * ENNReal.ofReal (t ^ (p - 1)) ≤
              ENNReal.ofReal (C * Real.exp (-(rate * t))) *
                ENNReal.ofReal (t ^ (p - 1)) :=
            mul_le_mul_of_nonneg_right (htailMeasure t ht) (by positivity)
          _ = ENNReal.ofReal (C * (t ^ (p - 1) * Real.exp (-(rate * t)))) := by
            rw [← ENNReal.ofReal_mul hfactor]
            congr 1
            ring
      _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ),
          C * (t ^ (p - 1) * Real.exp (-(rate * t)))) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal hmajorant hmajorant_nonneg
  have habs : AEMeasurable (fun ω ↦ |f ω|) μ :=
    _root_.continuous_abs.measurable.comp_aemeasurable hf
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul_local μ hnonneg habs hp
  calc
    ∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂μ =
        ENNReal.ofReal p *
          (∫⁻ t in Ioi (0 : ℝ), μ {ω | t < |f ω|} *
            ENNReal.ofReal (t ^ (p - 1))) := hlayer
    _ ≤ ENNReal.ofReal p * ENNReal.ofReal
        (∫ t in Ioi (0 : ℝ), C * (t ^ (p - 1) * Real.exp (-(rate * t)))) := by
      exact mul_le_mul_of_nonneg_left htailIntegral (by positivity)
    _ = ENNReal.ofReal (C * p * (1 / rate) ^ p * Real.Gamma p) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hp hrate]
      congr 1
      ring

end

def exactKickCoordinateProjectionVector {r : ℕ} (i : Fin r) : Fin r → ℝ :=
  fun j ↦ if j = i then 1 else 0

theorem sum_sq_exactKickCoordinateProjectionVector
    {r : ℕ} (i : Fin r) :
    ∑ j, (exactKickCoordinateProjectionVector i j) ^ 2 = 1 := by
  classical
  simp [exactKickCoordinateProjectionVector]

/-- The one-hot projected score is the literal score in that hidden coordinate. -/
theorem exactScoreProjectedAtInitialization_eq_initialHiddenKickScore_coordinate
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (i : Fin r) (z : InitializationCoordinate n r → ℝ) :
    exactScoreProjectedAtInitialization e target v
        (exactKickCoordinateProjectionVector i) z =
      initialHiddenKickScore e target (initializationOutputAmplitudeVector n r z) v i := by
  classical
  unfold exactScoreProjectedAtInitialization exactKickCoordinateProjectionVector
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

private theorem measurable_initialHiddenKickScore_fixedEnvironment
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (i : Fin r) (htarget : Continuous target) (hv : Continuous v) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initialHiddenKickScore e target (initializationOutputAmplitudeVector n r z) v i) := by
  let a : (InitializationCoordinate n r → ℝ) → Fin n → ℝ :=
    initializationOutputAmplitudeVector n r
  have ha (l : Fin n) : Measurable (fun z ↦ a z l) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦ z (.outputAmplitude l))
    exact measurable_pi_apply _
  have hlinear : Measurable (fun z ↦
      ∑ l, a z l * initialHiddenKickScoreLinearCoefficient e target v i l) := by
    apply Finset.measurable_sum
    intro l hl
    exact (ha l).mul measurable_const
  have hquadratic : Measurable (fun z ↦
      ∑ k, ∑ l, a z k * a z l *
        initialHiddenKickScoreQuadraticCoefficient e v i k l) := by
    apply Finset.measurable_sum
    intro k hk
    apply Finset.measurable_sum
    intro l hl
    exact ((ha k).mul (ha l)).mul measurable_const
  have hpoly : Measurable (fun z ↦
      (∑ l, a z l * initialHiddenKickScoreLinearCoefficient e target v i l) +
        ∑ k, ∑ l, a z k * a z l *
          initialHiddenKickScoreQuadraticCoefficient e v i k l) :=
    hlinear.add hquadratic
  have hEq : (fun z ↦ initialHiddenKickScore e target (a z) v i) = fun z ↦
      (∑ l, a z l * initialHiddenKickScoreLinearCoefficient e target v i l) +
        ∑ k, ∑ l, a z k * a z l *
          initialHiddenKickScoreQuadraticCoefficient e v i k l := by
    funext z
    exact initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous
      e target (a z) v i htarget hv
  rw [hEq]
  exact hpoly

/-- A fixed-section (L^p) moment bound for one literal exact-kick score
coordinate. The trace threshold is handled by the trivial probability bound
below `traceLevel`; the hypotheses are precisely the explicit row-covariance,
row-fourth, residual, trace, and Chernoff-schedule inputs of the existing
fixed-section tail theorem. This does not assert the chart-uniform Sobolev
step of `lem: exact kick upper`. -/
theorem lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_rowCovariance_rowFourth
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ) (i : Fin r)
    (htarget : Continuous target) (hv : Continuous v)
    (hunit : ∀ y, |v y| ≤ 1) {R traceLevel tau rate p : ℝ}
    (hR : 0 < R)
    (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (hcov : paperOuterRowCovarianceBound
      (fun k j ↦ initialOuterWeightFromEnvironment e k j))
    (hfourth : exactKickOuterRowFourthBound
      (fun k j ↦ initialOuterWeightFromEnvironment e k j))
    (htrace : Real.sqrt
      (2 * (∑ j, (exactKickCoordinateProjectionVector i j) ^ 2) /
        (3 * (r : ℝ))) ≤ traceLevel)
    (htau : 0 ≤ tau)
    (hschedule : tau * Real.sqrt
      (Real.sqrt
        (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 *
          (∑ j, (exactKickCoordinateProjectionVector i j) ^ 2) ^ 2) /
        (n : ℝ)) / 3 ≤ 1 / 2)
    (hrate : 0 < rate) (hrateTau : 6 * rate ≤ tau) (hp : 0 < p) :
    let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
    let a : ℝ := (r : ℝ) / (4 * R ^ 2)
    let mass : ℝ := Real.sqrt
      (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 *
        (∑ j, (exactKickCoordinateProjectionVector i j) ^ 2) ^ 2) / (n : ℝ)
    let tailConstant : ℝ := Real.exp (rate * traceLevel) +
      2 * Real.exp (rate ^ 2 / (4 * a)) +
      2 * Real.exp (tau ^ 2 / 9 * mass)
    ∫⁻ z, ENNReal.ofReal
      (|initialHiddenKickScore e target (initializationOutputAmplitudeVector n r z) v i| ^ p)
      ∂μ ≤ ENNReal.ofReal (tailConstant * p * (1 / rate) ^ p * Real.Gamma p) := by
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let w : Fin r → ℝ := exactKickCoordinateProjectionVector i
  let f : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ initialHiddenKickScore e target (initializationOutputAmplitudeVector n r z) v i
  let a : ℝ := (r : ℝ) / (4 * R ^ 2)
  let mass : ℝ := Real.sqrt
    (2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 * (∑ j, w j ^ 2) ^ 2) / (n : ℝ)
  let tailConstant : ℝ := Real.exp (rate * traceLevel) +
    2 * Real.exp (rate ^ 2 / (4 * a)) +
    2 * Real.exp (tau ^ 2 / 9 * mass)
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hsum : ∑ j, w j ^ 2 = 1 := by
    dsimp [w]
    exact sum_sq_exactKickCoordinateProjectionVector i
  have htraceNonneg : 0 ≤ traceLevel := le_trans (Real.sqrt_nonneg _) htrace
  have hApos : 0 < a := by
    dsimp [a]
    positivity
  have hmassNonneg : 0 ≤ mass := by
    dsimp [mass]
    positivity
  have htailNonneg : 0 ≤ tailConstant := by
    dsimp [tailConstant]
    positivity
  have hf : AEMeasurable f μ := by
    dsimp [f, μ]
    exact (measurable_initialHiddenKickScore_fixedEnvironment e target v i htarget hv).aemeasurable
  have hμuniv : μ.real Set.univ = 1 := by simp [μ]
  have htail (t : ℝ) (ht : 0 < t) :
      μ.real {z | t < |f z|} ≤ tailConstant * Real.exp (-(rate * t)) := by
    by_cases hlarge : traceLevel ≤ t
    · have htrace_t : Real.sqrt
          (2 * (∑ j, w j ^ 2) / (3 * (r : ℝ))) ≤ t := by
        calc
          _ ≤ traceLevel := by simpa [w] using htrace
          _ ≤ t := hlarge
      have hscoreTail := measureReal_exactScoreProjected_abs_gt_le_of_rowCovariance_rowFourth
        hn hr e target v w htarget hv hunit hresidual hcov hfourth htrace_t htau
        (by simpa [w, hsum] using hschedule) (threshold := t) (tau := tau)
      have hlinearExponent :
          -((t / 3) ^ 2) /
              (2 * (2 * R ^ 2 / (9 * (r : ℝ)) * ∑ j, w j ^ 2)) ≤
            rate ^ 2 / (4 * a) - rate * t := by
        rw [hsum]
        have hsq : 0 ≤ (Real.sqrt a * t - rate / (2 * Real.sqrt a)) ^ 2 :=
          sq_nonneg _
        have hroot : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt hApos.le
        have hrootNe : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hApos)
        have hsqEq : (Real.sqrt a * t - rate / (2 * Real.sqrt a)) ^ 2 =
            a * t ^ 2 - rate * t + rate ^ 2 / (4 * a) := by
          field_simp [hrootNe, hApos.ne']
          rw [hroot]
          ring
        have hcomplete : 0 ≤ a * t ^ 2 - rate * t + rate ^ 2 / (4 * a) := by
          rw [← hsqEq]
          exact hsq
        have hleft : -((t / 3) ^ 2) /
            (2 * (2 * R ^ 2 / (9 * (r : ℝ)))) = -a * t ^ 2 := by
          dsimp [a]
          field_simp [hR.ne', (ne_of_gt hrReal)]
          ring
        simp only [mul_one]
        rw [hleft]
        linarith [hcomplete]
      have hrateTau' : rate ≤ tau / 6 := (le_div_iff₀ (by norm_num)).2 (by linarith)
      have hquadExponent :
          -(tau * (t / 3) / 2) + (tau ^ 2 / 9) * mass ≤
            -rate * t + (tau ^ 2 / 9) * mass := by
        have hmul := mul_le_mul_of_nonneg_right hrateTau' (le_of_lt ht)
        nlinarith
      have hscore' :
          μ.real {z | t < |f z|} ≤
            2 * Real.exp (-((t / 3) ^ 2) /
                (2 * (2 * R ^ 2 / (9 * (r : ℝ))))) +
              2 * Real.exp (-(tau * (t / 3) / 2) + (tau ^ 2 / 9) * mass) := by
        simpa [μ, f, w, mass, hsum,
          exactScoreProjectedAtInitialization_eq_initialHiddenKickScore_coordinate] using
          hscoreTail
      have hfirst :
          2 * Real.exp (-((t / 3) ^ 2) /
              (2 * (2 * R ^ 2 / (9 * (r : ℝ))))) ≤
            2 * Real.exp (rate ^ 2 / (4 * a)) * Real.exp (-(rate * t)) := by
        calc
          _ ≤ 2 * Real.exp (rate ^ 2 / (4 * a) - rate * t) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Real.exp_le_exp.mpr (by simpa [hsum] using hlinearExponent)
          _ = _ := by
            calc
              2 * Real.exp (rate ^ 2 / (4 * a) - rate * t) =
                  2 * Real.exp (rate ^ 2 / (4 * a) + -(rate * t)) := by
                congr 2 <;> ring
              _ = 2 * (Real.exp (rate ^ 2 / (4 * a)) * Real.exp (-(rate * t))) := by
                rw [Real.exp_add]
              _ = _ := by ring
      have hsecond :
          2 * Real.exp (-(tau * (t / 3) / 2) + (tau ^ 2 / 9) * mass) ≤
            2 * Real.exp (tau ^ 2 / 9 * mass) * Real.exp (-(rate * t)) := by
        calc
          _ ≤ 2 * Real.exp (-rate * t + (tau ^ 2 / 9) * mass) := by
            gcongr
          _ = _ := by
            calc
              2 * Real.exp (-rate * t + (tau ^ 2 / 9) * mass) =
                  2 * Real.exp (-(rate * t) + (tau ^ 2 / 9) * mass) := by
                congr 2 <;> ring
              _ = 2 * (Real.exp (-(rate * t)) * Real.exp ((tau ^ 2 / 9) * mass)) := by
                rw [Real.exp_add]
              _ = _ := by ring
      have hcoeff :
          2 * Real.exp (rate ^ 2 / (4 * a)) +
              2 * Real.exp (tau ^ 2 / 9 * mass) ≤ tailConstant := by
        dsimp [tailConstant]
        linarith [Real.exp_nonneg (rate * traceLevel)]
      calc
        _ ≤ (2 * Real.exp (rate ^ 2 / (4 * a)) +
            2 * Real.exp (tau ^ 2 / 9 * mass)) * Real.exp (-(rate * t)) := by
          calc
            μ.real {z | t < |f z|} ≤
                2 * Real.exp (-((t / 3) ^ 2) /
                  (2 * (2 * R ^ 2 / (9 * (r : ℝ))))) +
                  2 * Real.exp (-(tau * (t / 3) / 2) + (tau ^ 2 / 9) * mass) := hscore'
            _ ≤ 2 * Real.exp (rate ^ 2 / (4 * a)) * Real.exp (-(rate * t)) +
                2 * Real.exp (tau ^ 2 / 9 * mass) * Real.exp (-(rate * t)) :=
              add_le_add hfirst hsecond
            _ = _ := by ring
        _ ≤ tailConstant * Real.exp (-(rate * t)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)
    · have hsmall : t < traceLevel := lt_of_not_ge hlarge
      have hprob : μ.real {z | t < |f z|} ≤ 1 := by
        calc
          _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := hμuniv
      have hexp : 1 ≤ Real.exp (rate * traceLevel) * Real.exp (-(rate * t)) := by
        have harg : 0 ≤ rate * traceLevel + -(rate * t) := by
          have := mul_nonneg hrate.le (sub_nonneg.mpr hsmall.le)
          nlinarith
        calc
          _ ≤ Real.exp (rate * traceLevel + -(rate * t)) :=
            (Real.one_le_exp_iff).2 harg
          _ = _ := by rw [Real.exp_add]
      have hcoeff : Real.exp (rate * traceLevel) ≤ tailConstant := by
        dsimp [tailConstant]
        linarith [Real.exp_nonneg (rate ^ 2 / (4 * a)),
          Real.exp_nonneg (tau ^ 2 / 9 * mass)]
      exact hprob.trans (hexp.trans
        (mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)))
  simpa [μ, f, w, mass, a, tailConstant] using
    (lintegral_abs_rpow_le_of_exponential_tail
      (μ := μ) f hf (p := p) (rate := rate) (C := tailConstant)
      hp hrate htailNonneg htail)

end MMNNTrain
