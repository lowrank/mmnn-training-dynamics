import MMNNTrain.Model.Calculus.PopulationLoss
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Pairwise-variance bridge for source-cell projections

The manuscript projects onto cellwise constants for the normalized source
measure `dx / 2`.  On a cell of length `h`, the averaging measure has mass
`h / 2`; the normalization cancels in the average.  This file isolates the
pairwise-variance identity, proves the FTC/Cauchy-Schwarz chord estimate and
its product-measure integral, and derives the exact `h^2 / 6` projection bound.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

private instance normalizedIntervalMeasure_isFinite :
    IsFiniteMeasure normalizedIntervalMeasure :=
  ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩

/-- The normalized source measure restricted to one closed source cell. -/
def sourceCellMeasure (a b : ℝ) : Measure ℝ :=
  normalizedIntervalMeasure.restrict (Set.Icc a b)

private instance sourceCellMeasure_isFinite (a b : ℝ) :
    IsFiniteMeasure (sourceCellMeasure a b) := by
  unfold sourceCellMeasure
  infer_instance

/-- The orthogonal-projection value on a source cell: its normalized
Lebesgue average. -/
def sourceCellAverage (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ⨍ x, f x ∂sourceCellMeasure a b

/-- The centered square integral is exactly half the pairwise square
integral divided by the cell mass.  This is the reusable variance identity
behind the economical cellwise Poincare constant. -/
theorem integral_sq_sub_average_eq_pairwise
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (hmass : 0 < μ.real Set.univ) (f : α → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    ∫ x, (f x - ⨍ y, f y ∂μ) ^ 2 ∂μ =
      (2 * μ.real Set.univ)⁻¹ *
        ∫ z, (f z.1 - f z.2) ^ 2 ∂(μ.prod μ) := by
  let m : ℝ := ⨍ y, f y ∂μ
  have hmean : ∫ x, f x ∂μ = μ.real Set.univ * m := by
    calc
      ∫ x, f x ∂μ = ∫ _x, ⨍ y, f y ∂μ ∂μ := (integral_average μ f).symm
      _ = μ.real Set.univ * m := by simp [m, smul_eq_mul]
  have hmf : Integrable (fun x ↦ (2 * m) * f x) μ := hf.const_mul (2 * m)
  have hmconst : Integrable (fun _ : α ↦ m ^ 2) μ := integrable_const _
  have hcentered : Integrable (fun x ↦ (f x - m) ^ 2) μ := by
    refine ((hf2.sub hmf).add hmconst).congr ?_
    filter_upwards with x
    change f x ^ 2 - ((2 * m) * f x) + m ^ 2 = (f x - m) ^ 2
    nlinarith
  have hcentered_eval :
      ∫ x, (f x - m) ^ 2 ∂μ =
        (∫ x, f x ^ 2 ∂μ) - μ.real Set.univ * m ^ 2 := by
    calc
      ∫ x, (f x - m) ^ 2 ∂μ =
          ∫ x, ((f x ^ 2 - (2 * m) * f x) + m ^ 2) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        change (f x - m) ^ 2 =
          (f x ^ 2 - ((2 * m) * f x)) + m ^ 2
        nlinarith
      _ = (∫ x, (f x ^ 2 - (2 * m) * f x) ∂μ) +
          ∫ x, m ^ 2 ∂μ := by
        change (∫ x, ((f x ^ 2 - (2 * m) * f x) + m ^ 2) ∂μ) = _
        exact integral_add (hf2.sub hmf) hmconst
      _ = (∫ x, f x ^ 2 ∂μ) - (2 * m) * ∫ x, f x ∂μ +
          μ.real Set.univ * m ^ 2 := by
        rw [integral_sub hf2 hmf, integral_const_mul, integral_const]
        simp only [smul_eq_mul]
      _ = (∫ x, f x ^ 2 ∂μ) - μ.real Set.univ * m ^ 2 := by
        rw [hmean]
        ring
  have hfst2 : Integrable (fun z : α × α ↦ f z.1 ^ 2) (μ.prod μ) :=
    hf2.comp_fst μ
  have hsnd2 : Integrable (fun z : α × α ↦ f z.2 ^ 2) (μ.prod μ) :=
    hf2.comp_snd μ
  have hcross : Integrable (fun z : α × α ↦ f z.1 * f z.2) (μ.prod μ) :=
    hf.mul_prod hf
  have hfst2_eval :
      ∫ z, f z.1 ^ 2 ∂(μ.prod μ) =
        μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
    simpa only [smul_eq_mul] using
      (integral_fun_fst (μ := μ) (ν := μ) (fun x ↦ f x ^ 2))
  have hsnd2_eval :
      ∫ z, f z.2 ^ 2 ∂(μ.prod μ) =
        μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
    simpa only [smul_eq_mul] using
      (integral_fun_snd (μ := μ) (ν := μ) (fun x ↦ f x ^ 2))
  have hcross_eval :
      ∫ z, f z.1 * f z.2 ∂(μ.prod μ) =
        (∫ x, f x ∂μ) * ∫ x, f x ∂μ := by
    exact integral_prod_mul f f
  have hpair_eval :
      ∫ z, (f z.1 - f z.2) ^ 2 ∂(μ.prod μ) =
        2 * μ.real Set.univ *
          ((∫ x, f x ^ 2 ∂μ) - μ.real Set.univ * m ^ 2) := by
    calc
      ∫ z, (f z.1 - f z.2) ^ 2 ∂(μ.prod μ) =
          ∫ z, ((f z.1 ^ 2 + f z.2 ^ 2) - 2 * (f z.1 * f z.2)) ∂(μ.prod μ) := by
        apply integral_congr_ae
        filter_upwards with z
        ring_nf
      _ = (∫ z, (f z.1 ^ 2 + f z.2 ^ 2) ∂(μ.prod μ)) -
          ∫ z, 2 * (f z.1 * f z.2) ∂(μ.prod μ) := by
        change (∫ z, (f z.1 ^ 2 + f z.2 ^ 2) -
          2 * (f z.1 * f z.2) ∂(μ.prod μ)) = _
        exact integral_sub (hfst2.add hsnd2) (hcross.const_mul 2)
      _ = (∫ z, f z.1 ^ 2 ∂(μ.prod μ)) +
          (∫ z, f z.2 ^ 2 ∂(μ.prod μ)) -
          2 * (∫ z, f z.1 * f z.2 ∂(μ.prod μ)) := by
        change (∫ z, (f z.1 ^ 2 + f z.2 ^ 2) ∂(μ.prod μ)) -
          ∫ z, 2 * (f z.1 * f z.2) ∂(μ.prod μ) = _
        rw [integral_add hfst2 hsnd2, integral_const_mul]
      _ = μ.real Set.univ * (∫ x, f x ^ 2 ∂μ) +
          μ.real Set.univ * (∫ x, f x ^ 2 ∂μ) -
          2 * ((∫ x, f x ∂μ) * ∫ x, f x ∂μ) := by
        rw [hfst2_eval, hsnd2_eval, hcross_eval]
      _ = 2 * μ.real Set.univ *
          ((∫ x, f x ^ 2 ∂μ) - μ.real Set.univ * m ^ 2) := by
        rw [hmean]
        ring
  calc
    ∫ x, (f x - ⨍ y, f y ∂μ) ^ 2 ∂μ =
        (∫ x, f x ^ 2 ∂μ) - μ.real Set.univ * m ^ 2 := by
          simpa only [m] using hcentered_eval
    _ = (2 * μ.real Set.univ)⁻¹ *
        (2 * μ.real Set.univ *
          ((∫ x, f x ^ 2 ∂μ) - μ.real Set.univ * m ^ 2)) := by
      have hden : 2 * μ.real Set.univ ≠ 0 :=
        ne_of_gt (mul_pos (by norm_num) hmass)
      rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
    _ = (2 * μ.real Set.univ)⁻¹ *
        ∫ z, (f z.1 - f z.2) ^ 2 ∂(μ.prod μ) := by rw [hpair_eval]

/-- The exact first absolute-difference moment of two interval-uniform
variables, in interval-integral form.  This is the scalar geometry factor
needed when integrating the FTC/Cauchy chord estimate. -/
private theorem intervalIntegral_square_moment (a b : ℝ) :
    ∫ x in a..b, x ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
  have hderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x)
    have hquot := hpow.div_const 3
    have hderiv : (3 * x ^ 2) / 3 = x ^ 2 := by ring
    rw [hderiv] at hquot
    simpa using hquot
  calc
    ∫ x in a..b, x ^ 2 = b ^ 3 / 3 - a ^ 3 / 3 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hderiv x) ((continuous_id.pow 2).intervalIntegrable a b)
    _ = (b ^ 3 - a ^ 3) / 3 := by ring

private theorem interval_pairwise_abs_distance_integral (a b : ℝ) (hab : a ≤ b) :
    ∫ x in a..b, ∫ y in a..b, |x - y| = (b - a) ^ 3 / 3 := by
  have hleft (x : ℝ) (hax : a ≤ x) :
      ∫ y in a..x, |x - y| = (x - a) ^ 2 / 2 := by
    calc
      ∫ y in a..x, |x - y| = ∫ y in a..x, (x - y) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le hax] at hy
        change |x - y| = x - y
        rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
      _ = (x - a) ^ 2 / 2 := by
        have hlinear (y : ℝ) : HasDerivAt (fun z : ℝ ↦ x * z) x y := by
          simpa using (hasDerivAt_id y).const_mul x
        have hsquare (y : ℝ) :
            HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
          have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
            simpa using (hasDerivAt_pow 2 y)
          have hquot := hpow.div_const 2
          have hderiv : (2 * y) / 2 = y := by ring
          rw [hderiv] at hquot
          simpa using hquot
        have hprimitive (y : ℝ) :
            HasDerivAt ((fun z : ℝ ↦ x * z) - fun z ↦ z ^ 2 / 2) (x - y) y :=
          (hlinear y).sub (hsquare y)
        have hint : IntervalIntegrable (fun y : ℝ ↦ x - y) volume a x :=
          (show Continuous (fun y : ℝ ↦ x - y) from by fun_prop).intervalIntegrable a x
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ hprimitive y) hint
        rw [hFTC]
        dsimp
        ring_nf
  have hright (x : ℝ) (hxb : x ≤ b) :
      ∫ y in x..b, |x - y| = (b - x) ^ 2 / 2 := by
    calc
      ∫ y in x..b, |x - y| = ∫ y in x..b, (y - x) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le hxb] at hy
        change |x - y| = y - x
        rw [abs_of_nonpos (sub_nonpos.mpr hy.1)]
        ring
      _ = (b - x) ^ 2 / 2 := by
        have hlinear (y : ℝ) : HasDerivAt (fun z : ℝ ↦ x * z) x y := by
          simpa using (hasDerivAt_id y).const_mul x
        have hsquare (y : ℝ) :
            HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
          have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
            simpa using (hasDerivAt_pow 2 y)
          have hquot := hpow.div_const 2
          have hderiv : (2 * y) / 2 = y := by ring
          rw [hderiv] at hquot
          simpa using hquot
        have hprimitive (y : ℝ) :
            HasDerivAt ((fun z : ℝ ↦ z ^ 2 / 2) - fun z ↦ x * z) (y - x) y :=
          (hsquare y).sub (hlinear y)
        have hint : IntervalIntegrable (fun y : ℝ ↦ y - x) volume x b :=
          (show Continuous (fun y : ℝ ↦ y - x) from by fun_prop).intervalIntegrable x b
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ hprimitive y) hint
        rw [hFTC]
        dsimp
        ring_nf
  have hinner (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ∫ y in a..b, |x - y| = (x - a) ^ 2 / 2 + (b - x) ^ 2 / 2 := by
    calc
      ∫ y in a..b, |x - y| =
          (∫ y in a..x, |x - y|) + ∫ y in x..b, |x - y| := by
        let g : ℝ → ℝ := fun y ↦ |x - y|
        have hg : Continuous g := by
          dsimp [g]
          fun_prop
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable a x) (hg.intervalIntegrable x b)]
      _ = (x - a) ^ 2 / 2 + (b - x) ^ 2 / 2 := by
        rw [hleft x hx.1, hright x hx.2]
  calc
    ∫ x in a..b, ∫ y in a..b, |x - y| =
        ∫ x in a..b, ((x - a) ^ 2 / 2 + (b - x) ^ 2 / 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact hinner x (Set.uIcc_of_le hab ▸ hx)
    _ = (b - a) ^ 3 / 3 := by
      have hleftMoment : ∫ x in a..b, (x - a) ^ 2 = (b - a) ^ 3 / 3 := by
        rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) a]
        simpa using intervalIntegral_square_moment (0 : ℝ) (b - a)
      have hrightMoment : ∫ x in a..b, (b - x) ^ 2 = (b - a) ^ 3 / 3 := by
        rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ 2) b]
        simpa using intervalIntegral_square_moment (0 : ℝ) (b - a)
      have hleftContinuous : Continuous (fun x : ℝ ↦ (x - a) ^ 2 / 2) := by fun_prop
      have hrightContinuous : Continuous (fun x : ℝ ↦ (b - x) ^ 2 / 2) := by fun_prop
      rw [intervalIntegral.integral_add
        (hleftContinuous.intervalIntegrable a b)
        (hrightContinuous.intervalIntegrable a b)]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
        hleftMoment, hrightMoment]
      ring

/-- Pointwise FTC/Cauchy estimate on a source cell.  The factor `2` is the
conversion from Lebesgue measure to the manuscript's normalized source
measure `dx / 2`. -/
private theorem sourceCellMeasure_eq_half_volume_restrict
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    sourceCellMeasure a b = ENNReal.ofReal (1 / 2) • volume.restrict (Set.Icc a b) := by
  have hsource : Set.Icc a b ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨ha.trans hz.1, hz.2.trans hb⟩
  rw [sourceCellMeasure, normalizedIntervalMeasure, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset hsource]
  congr 1
  rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  change ((1 : NNReal) : ℝ≥0∞) / ((2 : NNReal) : ℝ≥0∞) =
    ((1 / 2 : NNReal) : ℝ≥0∞)
  rw [← ENNReal.coe_div (by norm_num : (2 : NNReal) ≠ 0)]

theorem sourceCellChordSquare_le_derivativeEnergy
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (f derivative : ℝ → ℝ)
    (hfderiv : ∀ t, HasDerivAt f (derivative t) t) (hderivative : Continuous derivative)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    (f x - f y) ^ 2 ≤
      2 * |x - y| * ∫ z, derivative z ^ 2 ∂sourceCellMeasure a b := by
  have hcellMeasure := sourceCellMeasure_eq_half_volume_restrict a b ha hab hb
  have hcellSqIntegrable :
      IntegrableOn (fun z ↦ derivative z ^ 2) (Set.Icc a b) volume :=
    (hderivative.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hcellEnergy :
      ∫ z, derivative z ^ 2 ∂sourceCellMeasure a b =
        (1 / 2 : ℝ) * ∫ z in Set.Icc a b, derivative z ^ 2 ∂volume := by
    rw [hcellMeasure, integral_smul_measure]
    norm_num [smul_eq_mul]
  have hordered (u v : ℝ) (huv : u ≤ v) (hu : u ∈ Set.Icc a b)
      (hv : v ∈ Set.Icc a b) :
      (f v - f u) ^ 2 ≤
        2 * (v - u) * ∫ z, derivative z ^ 2 ∂sourceCellMeasure a b := by
    have hsegment : Set.Icc u v ⊆ Set.Icc a b := by
      intro z hz
      exact ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩
    let ν : Measure ℝ := volume.restrict (Set.Icc u v)
    letI : IsFiniteMeasure ν := by
      dsimp [ν]
      infer_instance
    have hFTCeq : ∫ t in u..v, derivative t = f v - f u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hfderiv t)
        (hderivative.intervalIntegrable u v)
    have hFTC : ‖f v - f u‖ ≤ ∫ t in u..v, |derivative t| := by
      rw [← hFTCeq]
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := derivative) huv)
    have hintervalAbs :
        ∫ t in u..v, |derivative t| = ∫ z, |derivative z| ∂ν := by
      change ∫ t in u..v, |derivative t| =
        ∫ z in Set.Icc u v, |derivative z| ∂volume
      rw [intervalIntegral.integral_of_le huv,
        ← integral_Icc_eq_integral_Ioc]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hderivative.abs.continuousOn)
    have hmemDerivative :
        MemLp (fun z ↦ |derivative z|) (ENNReal.ofReal 2) ν := by
      apply MemLp.of_bound (by fun_prop) (max C 0)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      simpa only [Real.norm_eq_abs, abs_abs] using
        (hC z hz).trans (le_max_left C 0)
    have hmemOne : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) ν :=
      memLp_const _
    have hνmass : ν.real Set.univ = v - u := by
      dsimp [ν]
      rw [measureReal_restrict_apply_univ]
      norm_num [Real.volume_real_Icc_of_le huv]
    have hconst : ∫ z, (1 : ℝ) ^ 2 ∂ν = ν.real Set.univ := by simp
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := ν) (p := 2) (q := 2) Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
      hmemDerivative hmemOne
    have hderivativeAbsSq :
        ∫ z, |derivative z| ^ 2 ∂ν = ∫ z, derivative z ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards with z
      exact sq_abs _
    have hderivativeRealPow :
        ∫ z, |derivative z| ^ (2 : ℝ) ∂ν =
          ∫ z, derivative z ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards with z
      calc
        |derivative z| ^ (2 : ℝ) = |derivative z| ^ 2 := Real.rpow_natCast _ 2
        _ = derivative z ^ 2 := sq_abs _
    have honeRealPow :
        ∫ z, (1 : ℝ) ^ (2 : ℝ) ∂ν = ν.real Set.univ := by
      calc
        ∫ z, (1 : ℝ) ^ (2 : ℝ) ∂ν = ∫ z, (1 : ℝ) ^ 2 ∂ν := by
          apply integral_congr_ae
          filter_upwards with z
          exact Real.rpow_natCast _ 2
        _ = ν.real Set.univ := hconst
    have hcs' :
        ∫ z, |derivative z| ∂ν ≤
          (∫ z, derivative z ^ 2 ∂ν) ^ ((1 : ℝ) / 2) *
            (v - u) ^ ((1 : ℝ) / 2) := by
      calc
        ∫ z, |derivative z| ∂ν ≤
            (∫ z, |derivative z| ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) *
              (∫ z, (1 : ℝ) ^ (2 : ℝ) ∂ν) ^ ((1 : ℝ) / 2) := by
          simpa only [mul_one] using hcs
        _ = _ := by
          rw [hderivativeRealPow, honeRealPow, hνmass]
    have hcsSqrt :
        ∫ z, |derivative z| ∂ν ≤
          Real.sqrt (∫ z, derivative z ^ 2 ∂ν) * Real.sqrt (v - u) := by
      simpa only [Real.sqrt_eq_rpow] using hcs'
    have henergyNonneg : 0 ≤ ∫ z, derivative z ^ 2 ∂ν :=
      integral_nonneg_of_ae
        (Filter.Eventually.of_forall fun z ↦ sq_nonneg (derivative z))
    have hchord :
        ‖f v - f u‖ ≤
          Real.sqrt (∫ z, derivative z ^ 2 ∂ν) * Real.sqrt (v - u) := by
      calc
        ‖f v - f u‖ ≤ ∫ t in u..v, |derivative t| := hFTC
        _ = ∫ z, |derivative z| ∂ν := hintervalAbs
        _ ≤ _ := hcsSqrt
    have hchordSq :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))).2 hchord
    have hsubEnergy :
        ∫ z, derivative z ^ 2 ∂ν ≤
          2 * ∫ z, derivative z ^ 2 ∂sourceCellMeasure a b := by
      calc
        ∫ z, derivative z ^ 2 ∂ν =
            ∫ z in Set.Icc u v, derivative z ^ 2 ∂volume := rfl
        _ ≤ ∫ z in Set.Icc a b, derivative z ^ 2 ∂volume := by
          exact setIntegral_mono_set hcellSqIntegrable
            (Filter.Eventually.of_forall fun z ↦ sq_nonneg (derivative z))
            (ae_of_all volume hsegment)
        _ = 2 * ∫ z, derivative z ^ 2 ∂sourceCellMeasure a b := by
          rw [hcellEnergy]
          ring
    calc
      (f v - f u) ^ 2 = ‖f v - f u‖ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
      _ ≤ (Real.sqrt (∫ z, derivative z ^ 2 ∂ν) * Real.sqrt (v - u)) ^ 2 :=
        hchordSq
      _ = (v - u) * ∫ z, derivative z ^ 2 ∂ν := by
        rw [mul_pow, Real.sq_sqrt henergyNonneg,
          Real.sq_sqrt (sub_nonneg.mpr huv)]
        ring
      _ ≤ (v - u) *
          (2 * ∫ z, derivative z ^ 2 ∂sourceCellMeasure a b) :=
        mul_le_mul_of_nonneg_left hsubEnergy (sub_nonneg.mpr huv)
      _ = 2 * (v - u) *
          ∫ z, derivative z ^ 2 ∂sourceCellMeasure a b := by ring
  rcases le_total x y with hxy | hyx
  · have h := hordered x y hxy hx hy
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    nlinarith [h]
  · have h := hordered y x hyx hy hx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h

private theorem sourceCellMeasure_real_univ_eq
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (sourceCellMeasure a b).real Set.univ = (b - a) / 2 := by
  rw [sourceCellMeasure_eq_half_volume_restrict a b ha hab hb]
  rw [measureReal_ennreal_smul_apply, measureReal_restrict_apply_univ]
  norm_num [Real.volume_real_Icc_of_le hab]
  ring

private theorem sourceCellPairwiseAbsDistance_integrable
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|)
      ((sourceCellMeasure a b).prod (sourceCellMeasure a b)) := by
  let μ := sourceCellMeasure a b
  have hsupport : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
    dsimp [μ, sourceCellMeasure]
    exact ae_restrict_mem measurableSet_Icc
  have hsupportProd : ∀ᵐ z ∂(μ.prod μ),
      z.1 ∈ Set.Icc a b ∧ z.2 ∈ Set.Icc a b := by
    rw [Measure.ae_prod_iff_ae_ae (by
      change MeasurableSet (Set.Icc a b ×ˢ Set.Icc a b)
      exact measurableSet_Icc.prod measurableSet_Icc)]
    filter_upwards [hsupport] with x hx
    filter_upwards [hsupport] with y hy
    exact ⟨hx, hy⟩
  have hbound : ∀ᵐ z ∂(μ.prod μ), ‖|z.1 - z.2|‖ ≤ 2 := by
    filter_upwards [hsupportProd] with z hz
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [ha, hb, hab, hz.1.1, hz.1.2,
      hz.2.1, hz.2.2]
  have hmem : MemLp (fun z : ℝ × ℝ ↦ |z.1 - z.2|)
      (ENNReal.ofReal 1) (μ.prod μ) :=
    MemLp.of_bound (by fun_prop) 2 hbound
  exact hmem.integrable (by norm_num)

private theorem sourceCellPairwiseAbsDistance_integral
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ z, |z.1 - z.2| ∂((sourceCellMeasure a b).prod (sourceCellMeasure a b)) =
      (b - a) ^ 3 / 12 := by
  let ν := volume.restrict (Set.Icc a b)
  haveI : IsFiniteMeasure ν := by
    dsimp [ν]
    infer_instance
  have hcell : sourceCellMeasure a b = ENNReal.ofReal (1 / 2) • ν := by
    simpa [ν] using sourceCellMeasure_eq_half_volume_restrict a b ha hab hb
  have hprod : (sourceCellMeasure a b).prod (sourceCellMeasure a b) =
      ENNReal.ofReal (1 / 4) • (ν.prod ν) := by
    calc
      (sourceCellMeasure a b).prod (sourceCellMeasure a b) =
          (ENNReal.ofReal (1 / 2) • ν).prod (ENNReal.ofReal (1 / 2) • ν) := by rw [hcell]
      _ = ENNReal.ofReal (1 / 2) •
          (ENNReal.ofReal (1 / 2) • (ν.prod ν)) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right]
      _ = ENNReal.ofReal (1 / 4) • (ν.prod ν) := by
        rw [smul_smul]
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
  have hνsupport : ∀ᵐ x ∂ν, x ∈ Set.Icc a b := by
    dsimp [ν]
    exact ae_restrict_mem measurableSet_Icc
  have hνsupportProd : ∀ᵐ z ∂(ν.prod ν),
      z.1 ∈ Set.Icc a b ∧ z.2 ∈ Set.Icc a b := by
    rw [Measure.ae_prod_iff_ae_ae (by
      change MeasurableSet (Set.Icc a b ×ˢ Set.Icc a b)
      exact measurableSet_Icc.prod measurableSet_Icc)]
    filter_upwards [hνsupport] with x hx
    filter_upwards [hνsupport] with y hy
    exact ⟨hx, hy⟩
  have hνbound : ∀ᵐ z ∂(ν.prod ν), ‖|z.1 - z.2|‖ ≤ b - a := by
    filter_upwards [hνsupportProd] with z hz
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [hab, hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hνmem : MemLp (fun z : ℝ × ℝ ↦ |z.1 - z.2|)
      (ENNReal.ofReal 1) (ν.prod ν) :=
    MemLp.of_bound (by fun_prop) (b - a) hνbound
  have hνint : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (ν.prod ν) :=
    hνmem.integrable (by norm_num)
  have hνmoment :
      ∫ z, |z.1 - z.2| ∂(ν.prod ν) = (b - a) ^ 3 / 3 := by
    calc
      ∫ z, |z.1 - z.2| ∂(ν.prod ν) =
          ∫ x, ∫ y, |x - y| ∂ν ∂ν := integral_prod _ hνint
      _ = ∫ x in Set.Icc a b,
          (∫ y in Set.Icc a b, |x - y| ∂volume) ∂volume := rfl
      _ = ∫ x in a..b, (∫ y in a..b, |x - y|) := by
        simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      _ = (b - a) ^ 3 / 3 := interval_pairwise_abs_distance_integral a b hab
  rw [hprod, integral_smul_measure, hνmoment]
  rw [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 4 : ℝ))]
  ring

private theorem sourceCell_integrable_of_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (g : ℝ → E) (hg : Continuous g) :
    Integrable g (sourceCellMeasure a b) := by
  rw [sourceCellMeasure_eq_half_volume_restrict a b ha hab hb]
  exact (hg.continuousOn.integrableOn_compact isCompact_Icc).smul_measure (by norm_num)

/-- The Bochner average of a Euclidean-valued source-cell function. -/
def sourceCellVectorAverage {ι : Type*} [Fintype ι]
    (a b : ℝ) (f : ℝ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ⨍ x, f x ∂sourceCellMeasure a b

/-- Integrating the pointwise chord estimate gives the exact normalized
pairwise-energy budget `h^3 / 6`.  This is the calculus bridge used by the
cell-average projection theorem below. -/
theorem sourceCellPairwiseEnergy_le_of_derivative
    (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (f derivative : ℝ → ℝ)
    (hfderiv : ∀ t, HasDerivAt f (derivative t) t)
    (hderivative : Continuous derivative) :
    ∫ z, (f z.1 - f z.2) ^ 2
      ∂((sourceCellMeasure a b).prod (sourceCellMeasure a b)) ≤
      (b - a) ^ 3 / 6 * ∫ x, derivative x ^ 2 ∂sourceCellMeasure a b := by
  let μ := sourceCellMeasure a b
  let η := μ.prod μ
  let E := ∫ x, derivative x ^ 2 ∂μ
  have hfdiff : Differentiable ℝ f := fun x ↦ (hfderiv x).differentiableAt
  have hfcont : Continuous f := hfdiff.continuous
  have hderiv2 : Integrable (fun x ↦ derivative x ^ 2) μ := by
    dsimp [μ]
    exact sourceCell_integrable_of_continuous a b ha hab hb _ (hderivative.pow 2)
  have hpair : Integrable (fun z : ℝ × ℝ ↦ (f z.1 - f z.2) ^ 2) η := by
    have hf : Integrable f μ := by
      dsimp [μ]
      exact sourceCell_integrable_of_continuous a b ha hab hb f
        hfcont
    have hf2 : Integrable (fun x ↦ f x ^ 2) μ := by
      dsimp [μ]
      exact sourceCell_integrable_of_continuous a b ha hab hb _
        (hfcont.pow 2)
    have hfst : Integrable (fun z : ℝ × ℝ ↦ f z.1 ^ 2) η := hf2.comp_fst μ
    have hsnd : Integrable (fun z : ℝ × ℝ ↦ f z.2 ^ 2) η := hf2.comp_snd μ
    have hcross : Integrable (fun z : ℝ × ℝ ↦ f z.1 * f z.2) η := hf.mul_prod hf
    have hpoly : Integrable
        (fun z : ℝ × ℝ ↦ (f z.1 ^ 2 + f z.2 ^ 2) - 2 * (f z.1 * f z.2)) η :=
      (hfst.add hsnd).sub (hcross.const_mul 2)
    refine hpoly.congr ?_
    filter_upwards with z
    ring
  have hdist : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) η := by
    exact sourceCellPairwiseAbsDistance_integrable a b ha hab hb
  have hsupport : ∀ᵐ z ∂η, z.1 ∈ Set.Icc a b ∧ z.2 ∈ Set.Icc a b := by
    have hsingle : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
      dsimp [μ, sourceCellMeasure]
      exact ae_restrict_mem measurableSet_Icc
    rw [Measure.ae_prod_iff_ae_ae (by
      change MeasurableSet (Set.Icc a b ×ˢ Set.Icc a b)
      exact measurableSet_Icc.prod measurableSet_Icc)]
    filter_upwards [hsingle] with x hx
    filter_upwards [hsingle] with y hy
    exact ⟨hx, hy⟩
  have hpointwise : ∀ᵐ z ∂η,
      (f z.1 - f z.2) ^ 2 ≤ 2 * |z.1 - z.2| * E := by
    filter_upwards [hsupport] with z hz
    exact sourceCellChordSquare_le_derivativeEnergy a b ha hab hb f derivative
      hfderiv hderivative hz.1 hz.2
  have hright : Integrable (fun z : ℝ × ℝ ↦ 2 * |z.1 - z.2| * E) η := by
    have h := hdist.const_mul (2 * E)
    refine h.congr ?_
    filter_upwards with z
    ring
  have hrightEval :
      ∫ z, 2 * |z.1 - z.2| * E ∂η = (2 * E) * ∫ z, |z.1 - z.2| ∂η := by
    calc
      ∫ z, 2 * |z.1 - z.2| * E ∂η =
          ∫ z, (2 * E) * |z.1 - z.2| ∂η := by
        apply integral_congr_ae
        filter_upwards with z
        ring
      _ = (2 * E) * ∫ z, |z.1 - z.2| ∂η := by rw [integral_const_mul]
  calc
    ∫ z, (f z.1 - f z.2) ^ 2 ∂η ≤
        ∫ z, 2 * |z.1 - z.2| * E ∂η := integral_mono_ae hpair hright hpointwise
    _ = (2 * E) * ((b - a) ^ 3 / 12) := by
      rw [hrightEval, sourceCellPairwiseAbsDistance_integral a b ha hab hb]
    _ = (b - a) ^ 3 / 6 * ∫ x, derivative x ^ 2 ∂μ := by
      dsimp [E]
      ring

/-- Exact `1/6` source-cell projection bound.  The proof integrates the
pointwise FTC/Cauchy chord estimate and then applies the pairwise-variance
identity, with no loss in the normalized `dx/2` measure. -/
theorem sourceCellProjectionResidual_le_of_pairwiseEnergy
    (a b : ℝ) (ha : -1 ≤ a) (hwidth : a < b) (hb : b ≤ 1)
    (f derivative : ℝ → ℝ)
    (hfderiv : ∀ t, HasDerivAt f (derivative t) t)
    (hderivative : Continuous derivative) :
    ∫ x, (f x - sourceCellAverage a b f) ^ 2 ∂sourceCellMeasure a b ≤
      (b - a) ^ 2 / 6 * ∫ x, derivative x ^ 2 ∂sourceCellMeasure a b := by
  let hab : a ≤ b := le_of_lt hwidth
  have hmassEq := sourceCellMeasure_real_univ_eq a b ha hab hb
  have hmass : 0 < (sourceCellMeasure a b).real Set.univ := by
    rw [hmassEq]
    exact div_pos (sub_pos.mpr hwidth) (by norm_num)
  have hf : Integrable f (sourceCellMeasure a b) := by
    have hfdiff : Differentiable ℝ f := fun x ↦ (hfderiv x).differentiableAt
    exact sourceCell_integrable_of_continuous a b ha hab hb f hfdiff.continuous
  have hf2 : Integrable (fun x ↦ f x ^ 2) (sourceCellMeasure a b) := by
    have hfdiff : Differentiable ℝ f := fun x ↦ (hfderiv x).differentiableAt
    exact sourceCell_integrable_of_continuous a b ha hab hb _ (hfdiff.continuous.pow 2)
  have hpairwiseRaw := sourceCellPairwiseEnergy_le_of_derivative
    a b ha hab hb f derivative hfderiv hderivative
  have hpairwise :
      ∫ z, (f z.1 - f z.2) ^ 2
          ∂((sourceCellMeasure a b).prod (sourceCellMeasure a b)) ≤
        ((b - a) ^ 2 / 3 * (sourceCellMeasure a b).real Set.univ) *
          ∫ x, derivative x ^ 2 ∂sourceCellMeasure a b := by
    rw [hmassEq]
    calc
      ∫ z, (f z.1 - f z.2) ^ 2
          ∂((sourceCellMeasure a b).prod (sourceCellMeasure a b)) ≤
          (b - a) ^ 3 / 6 * ∫ x, derivative x ^ 2 ∂sourceCellMeasure a b :=
        hpairwiseRaw
      _ = ((b - a) ^ 2 / 3 * ((b - a) / 2)) *
          ∫ x, derivative x ^ 2 ∂sourceCellMeasure a b := by ring
  change ∫ x, (f x - ⨍ y, f y ∂sourceCellMeasure a b) ^ 2
      ∂sourceCellMeasure a b ≤ _
  rw [integral_sq_sub_average_eq_pairwise hmass f hf hf2]
  calc
    (2 * (sourceCellMeasure a b).real Set.univ)⁻¹ *
        ∫ z, (f z.1 - f z.2) ^ 2
            ∂((sourceCellMeasure a b).prod (sourceCellMeasure a b)) ≤
      (2 * (sourceCellMeasure a b).real Set.univ)⁻¹ *
        (((b - a) ^ 2 / 3 * (sourceCellMeasure a b).real Set.univ) *
          ∫ x, derivative x ^ 2 ∂sourceCellMeasure a b) :=
      mul_le_mul_of_nonneg_left hpairwise (inv_nonneg.mpr (by positivity))
    _ = (b - a) ^ 2 / 6 *
        ∫ x, derivative x ^ 2 ∂sourceCellMeasure a b := by
      let M := (sourceCellMeasure a b).real Set.univ
      have hden : 2 * M ≠ 0 := ne_of_gt (mul_pos (by norm_num) hmass)
      have hcoeff : (b - a) ^ 2 / 3 * M =
          (2 * M) * ((b - a) ^ 2 / 6) := by
        ring
      calc
        (2 * M)⁻¹ * (((b - a) ^ 2 / 3 * M) *
            ∫ x, derivative x ^ 2 ∂sourceCellMeasure a b) =
          (2 * M)⁻¹ * ((2 * M) *
            ((b - a) ^ 2 / 6 *
              ∫ x, derivative x ^ 2 ∂sourceCellMeasure a b)) := by
          rw [hcoeff]
          ring
        _ = ((2 * M)⁻¹ * (2 * M)) *
            ((b - a) ^ 2 / 6 *
              ∫ x, derivative x ^ 2 ∂sourceCellMeasure a b) := by
          ring
        _ = (b - a) ^ 2 / 6 *
            ∫ x, derivative x ^ 2 ∂sourceCellMeasure a b := by
          rw [inv_mul_cancel₀ hden, one_mul]

/-- Finite-dimensional Euclidean-valued source-cell projection bound.  The
vector estimate is exactly the sum of the scalar coordinate estimates above. -/
theorem sourceCellVectorProjectionResidual_le_of_derivative
    {ι : Type*} [Fintype ι]
    (a b : ℝ) (ha : -1 ≤ a) (hwidth : a < b) (hb : b ≤ 1)
    (f derivative : ℝ → EuclideanSpace ℝ ι)
    (hfderiv : ∀ t, HasDerivAt f (derivative t) t)
    (hderivative : Continuous derivative) :
    ∫ x, ‖f x - sourceCellVectorAverage a b f‖ ^ 2 ∂sourceCellMeasure a b ≤
      (b - a) ^ 2 / 6 *
        ∫ x, ‖derivative x‖ ^ 2 ∂sourceCellMeasure a b := by
  classical
  let μ := sourceCellMeasure a b
  let m := sourceCellVectorAverage a b f
  have hab : a ≤ b := le_of_lt hwidth
  have hfdiff : Differentiable ℝ f := fun x ↦ (hfderiv x).differentiableAt
  have hfcont : Continuous f := hfdiff.continuous
  have hfInt : Integrable f μ := by
    dsimp [μ]
    exact sourceCell_integrable_of_continuous a b ha hab hb f hfcont
  have haverage (i : ι) : m i = sourceCellAverage a b (fun x ↦ f x i) := by
    change (⨍ x, f x ∂μ) i = ⨍ x, f x i ∂μ
    calc
      (⨍ x, f x ∂μ) i =
          ((μ.real Set.univ)⁻¹ • ∫ x, f x ∂μ) i := by rw [average_eq]
      _ = (μ.real Set.univ)⁻¹ • ∫ x, f x i ∂μ := by
        change (EuclideanSpace.proj i)
          ((μ.real Set.univ)⁻¹ • ∫ x, f x ∂μ) = _
        rw [map_smul, ← (EuclideanSpace.proj i).integral_comp_comm hfInt]
        simp [EuclideanSpace.coe_proj]
      _ = ⨍ x, f x i ∂μ := by rw [average_eq]
  have hcoordinateDeriv (i : ι) (t : ℝ) :
      HasDerivAt (fun x ↦ f x i) (derivative t i) t := by
    simpa [EuclideanSpace.coe_proj] using
      (hasDerivAt_const t (EuclideanSpace.proj i)).clm_apply (hfderiv t)
  have hcoordinateDerivative (i : ι) : Continuous (fun t ↦ derivative t i) := by
    change Continuous (fun t ↦ EuclideanSpace.proj i (derivative t))
    exact (EuclideanSpace.proj i).continuous.comp hderivative
  have hcoordinateResidualIntegrable (i : ι) :
    Integrable (fun x ↦ (f x i - m i) ^ 2) μ := by
    have hcoordinateContinuous : Continuous (fun x ↦ f x i) := by
      change Continuous (fun x ↦ EuclideanSpace.proj i (f x))
      exact (EuclideanSpace.proj i).continuous.comp hfcont
    dsimp [μ]
    exact sourceCell_integrable_of_continuous a b ha hab hb _
      ((hcoordinateContinuous.sub continuous_const).pow 2)
  have hcoordinateDerivativeSqIntegrable (i : ι) :
      Integrable (fun x ↦ (derivative x i) ^ 2) μ := by
    dsimp [μ]
    exact sourceCell_integrable_of_continuous a b ha hab hb _
      ((hcoordinateDerivative i).pow 2)
  have hnormResidual :
      ∫ x, ‖f x - m‖ ^ 2 ∂μ =
        ∑ i, ∫ x, (f x i - m i) ^ 2 ∂μ := by
    calc
      ∫ x, ‖f x - m‖ ^ 2 ∂μ =
          ∫ x, ∑ i, (f x i - m i) ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [EuclideanSpace.real_norm_sq_eq]
        simp
      _ = ∑ i, ∫ x, (f x i - m i) ^ 2 ∂μ := by
        rw [integral_finsetSum Finset.univ
          (fun i _ ↦ hcoordinateResidualIntegrable i)]
  have hnormDerivative :
      ∫ x, ‖derivative x‖ ^ 2 ∂μ =
        ∑ i, ∫ x, (derivative x i) ^ 2 ∂μ := by
    calc
      ∫ x, ‖derivative x‖ ^ 2 ∂μ =
          ∫ x, ∑ i, (derivative x i) ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact EuclideanSpace.real_norm_sq_eq (derivative x)
      _ = ∑ i, ∫ x, (derivative x i) ^ 2 ∂μ := by
        rw [integral_finsetSum Finset.univ
          (fun i _ ↦ hcoordinateDerivativeSqIntegrable i)]
  have hcoordinateBound (i : ι) :
      ∫ x, (f x i - m i) ^ 2 ∂μ ≤
        (b - a) ^ 2 / 6 * ∫ x, (derivative x i) ^ 2 ∂μ := by
    simpa only [← haverage i] using
      (sourceCellProjectionResidual_le_of_pairwiseEnergy
        a b ha hwidth hb (fun x ↦ f x i) (fun x ↦ derivative x i)
        (hcoordinateDeriv i) (hcoordinateDerivative i))
  calc
    ∫ x, ‖f x - m‖ ^ 2 ∂μ =
        ∑ i, ∫ x, (f x i - m i) ^ 2 ∂μ := hnormResidual
    _ ≤ ∑ i, ((b - a) ^ 2 / 6 * ∫ x, (derivative x i) ^ 2 ∂μ) :=
      Finset.sum_le_sum (fun i _ ↦ hcoordinateBound i)
    _ = (b - a) ^ 2 / 6 *
        ∑ i, ∫ x, (derivative x i) ^ 2 ∂μ := by rw [← Finset.mul_sum]
    _ = (b - a) ^ 2 / 6 * ∫ x, ‖derivative x‖ ^ 2 ∂μ := by
      rw [← hnormDerivative]

end

end MMNNTrain
