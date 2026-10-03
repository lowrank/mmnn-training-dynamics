import MMNNTrain.Paper.ExactKickPointH10ChordTail
import MMNNTrain.Paper.ExactKickUpperMomentSchedule
import MMNNTrain.Model.Analysis.NormalizedIntervalLpComparison
import MMNNTrain.Scaffold.Analysis.Inequalities.FiniteHilbertRpow
import Mathlib.MeasureTheory.Integral.Prod

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: Lifts fixed-section derivative moments through the normalized source-L2
derivative norms into coordinate H10 moments.
Lean entry: `lintegral_initialHiddenKickPointScoreH10Coordinate_rpow_le`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Fixed-environment moments for derivative sections of point-score `H^10`

The fixed-chart coordinate score estimate is lifted through the normalized
source `L²` derivative representatives, then aggregated over the eleven
derivative orders.  This module is only a fixed-environment statement; it does
not integrate over or assert a good-environment event.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem iteratedDeriv_shift (j q : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv q (fun x ↦ iteratedDeriv j f x) = iteratedDeriv (j + q) f := by
  simp only [iteratedDeriv_eq_iterate]
  ext x
  rw [← Function.iterate_add_apply, Nat.add_comm q j]

private theorem contDiff_initialHiddenKickPointScore_iterated_ten
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) (j : ℕ) :
    ContDiff ℝ 10
      (fun x ↦ iteratedDeriv j
        (fun u ↦ initialHiddenKickPointScore e target a fixed u i) x) := by
  apply (contDiff_nat_iff_iteratedDeriv (n := 10)).2
  constructor
  · intro q hq
    rw [iteratedDeriv_shift]
    rw [iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
      e target a fixed i htarget hn hfrequency (j + q)]
    exact continuous_initialHiddenKickPointScoreIteratedDerivative
      e target a fixed i htarget hn hfrequency (j + q)
  · intro q hq x
    rw [iteratedDeriv_shift]
    rw [iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
      e target a fixed i htarget hn hfrequency (j + q)]
    exact (hasDerivAt_initialHiddenKickPointScoreIteratedDerivative
      e target a fixed i htarget hn hfrequency (j + q) x).differentiableAt

/-- Every derivative section has a deterministic pointwise bound on the source
interval by three times its own normalized `H^10` norm. -/
theorem abs_initialHiddenKickPointScoreIteratedDerivative_le_three_mul_H10
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r) (j : ℕ)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |initialHiddenKickPointScoreIteratedDerivative e target a fixed i j x| ≤
      3 * normalizedIntervalH10Norm
        (fun u ↦ iteratedDeriv j
          (fun v ↦ initialHiddenKickPointScore e target a fixed v i) u)
        (contDiff_initialHiddenKickPointScore_iterated_ten
          e target a fixed i htarget hn hfrequency j) := by
  let f : ℝ → ℝ := fun u ↦ iteratedDeriv j
    (fun v ↦ initialHiddenKickPointScore e target a fixed v i) u
  let hf : ContDiff ℝ 10 f :=
    contDiff_initialHiddenKickPointScore_iterated_ten e target a fixed i
      htarget hn hfrequency j
  have hvalue : initialHiddenKickPointScoreIteratedDerivative e target a fixed i j x =
      iteratedDeriv j (fun v ↦ initialHiddenKickPointScore e target a fixed v i) x :=
    (congrFun (iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
      e target a fixed i htarget hn hfrequency j) x).symm
  have hbound := norm_iteratedDeriv_le_three_mul_normalizedIntervalH10Norm
    f hf ⟨0, by norm_num⟩ hx
  calc
    |initialHiddenKickPointScoreIteratedDerivative e target a fixed i j x| =
        |iteratedDeriv j (fun v ↦ initialHiddenKickPointScore e target a fixed v i) x| :=
      congrArg abs hvalue
    _ = ‖iteratedDeriv 0 f x‖ := by simp [Real.norm_eq_abs, iteratedDeriv_zero, f]
    _ ≤ 3 * normalizedIntervalH10Norm f hf := hbound
    _ = _ := rfl

private def exactKickPointH10CoordinateMomentIntegrand
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (i : Fin r) (j : ℕ) (q : Fin 11)
    (p : ℝ) (z : InitializationCoordinate n r → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (|exactKickPointScoreSampledDerivative e target fixed z i (j + q.1) x| ^ p)

private theorem measurable_exactKickPointH10CoordinateMomentIntegrand_joint
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (i : Fin r) (j : ℕ) (q : Fin 11)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) {p : ℝ} (hp : 2 ≤ p) :
    Measurable (Function.uncurry
      (fun z (x : ℝ) ↦ exactKickPointH10CoordinateMomentIntegrand
        e target fixed i j q p z x)) := by
  have hderiv := measurable_exactKickPointScoreSampledDerivative_joint
    e target fixed i (j + q.1) htarget hn hfrequency
  have hderivSwap : Measurable (Function.uncurry
      (fun z (x : ℝ) ↦ exactKickPointScoreSampledDerivative
        e target fixed z i (j + q.1) x)) := by
    change Measurable
      ((Function.uncurry
        (fun (x : ℝ) (z : InitializationCoordinate n r → ℝ) ↦
          exactKickPointScoreSampledDerivative e target fixed z i (j + q.1) x)) ∘
        Prod.swap)
    exact hderiv.comp measurable_swap
  have hpower : Continuous (fun y : ℝ ↦ |y| ^ p) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp continuous_abs
  exact ENNReal.measurable_ofReal.comp (hpower.measurable.comp hderivSwap)

/-- For one fixed hidden coordinate and any starting derivative order `j`,
the `p`th moment of the smooth-core `H^10` norm of that derivative section
has the expected `r^(-1/2)` scale. Its source integrands are sampled kernel
derivatives of orders `j` through `j + 10`. All environment controls are
explicit assumptions; no environment integration or scheduling is asserted. -/
theorem lintegral_initialHiddenKickPointScoreIteratedDerivativeH10Coordinate_rpow_le
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (i : Fin r) (j : ℕ)
    (htarget : Continuous target)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {R p : ℝ} (hR : 2 ≤ R)
    (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (hcov : paperOuterRowCovarianceBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hfourth : exactKickOuterRowFourthBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hRscale : R ^ 2 ≤ (r : ℝ) / 4) (hp : 2 ≤ p) :
    ∫⁻ z, ENNReal.ofReal
      (normalizedIntervalH10Norm
        (fun x ↦ iteratedDeriv j (fun u ↦ initialHiddenKickPointScore e target
          (initializationOutputAmplitudeVector n r z) fixed u i) x)
        (contDiff_initialHiddenKickPointScore_iterated_ten e target
          (initializationOutputAmplitudeVector n r z) fixed i htarget hn hfrequency j) ^ p)
      ∂initializationProbabilitySpace n r ≤
      ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure ℝ := normalizedIntervalMeasure
  let f₀ (z : InitializationCoordinate n r → ℝ) : ℝ → ℝ :=
    fun x ↦ initialHiddenKickPointScore e target
      (initializationOutputAmplitudeVector n r z) fixed x i
  let f (z : InitializationCoordinate n r → ℝ) : ℝ → ℝ :=
    fun x ↦ iteratedDeriv j (f₀ z) x
  let hf (z : InitializationCoordinate n r → ℝ) : ContDiff ℝ 10 (f z) :=
    contDiff_initialHiddenKickPointScore_iterated_ten e target
      (initializationOutputAmplitudeVector n r z) fixed i htarget hn hfrequency j
  let d (q : Fin 11) (z : InitializationCoordinate n r → ℝ) : ℝ :=
    ‖normalizedIntervalIteratedDerivL2 (f z) (hf z) q‖
  let g (q : Fin 11) (z : InitializationCoordinate n r → ℝ) : ℝ≥0∞ :=
    ∫⁻ x, exactKickPointH10CoordinateMomentIntegrand e target fixed i j q p z x ∂ν
  have hν : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact ⟨normalizedIntervalMeasure_univ⟩
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hjoint (q : Fin 11) : Measurable (Function.uncurry
      (fun z (x : ℝ) ↦ exactKickPointH10CoordinateMomentIntegrand
        e target fixed i j q p z x)) :=
    measurable_exactKickPointH10CoordinateMomentIntegrand_joint
      e target fixed i j q htarget hn hfrequency hp
  have hg (q : Fin 11) : Measurable (g q) := (hjoint q).lintegral_prod_right
  have hderiv (q : Fin 11) (z : InitializationCoordinate n r → ℝ) :
      iteratedDeriv q.1 (f z) = fun x ↦
        exactKickPointScoreSampledDerivative e target fixed z i (j + q.1) x := by
    rw [iteratedDeriv_shift j q.1 (f₀ z)]
    simpa only [f₀, exactKickPointScoreSampledDerivative] using
      iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
        e target (initializationOutputAmplitudeVector n r z) fixed i htarget hn
        hfrequency (j + q.1)
  have hsource (q : Fin 11) (z : InitializationCoordinate n r → ℝ) :
      ENNReal.ofReal (d q z ^ p) ≤ g q z := by
    have hLp := normalizedIntervalIteratedDerivL2_rpow_le_lintegral_abs_rpow
      (f z) (hf z) q hp
    rw [hderiv q z] at hLp
    simpa only [d, g, exactKickPointH10CoordinateMomentIntegrand, μ, ν] using hLp
  have hmoment (q : Fin 11) :
      ∫⁻ z, g q z ∂μ ≤
        ENNReal.ofReal
          (6 * p * (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) := by
    rw [show (∫⁻ z, g q z ∂μ) =
        ∫⁻ x, ∫⁻ z, exactKickPointH10CoordinateMomentIntegrand
          e target fixed i j q p z x ∂μ ∂ν by
      dsimp [g]
      exact lintegral_lintegral_swap (hjoint q).aemeasurable]
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal
          (6 * p * (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) ∂ν := by
        apply lintegral_mono
        intro x
        exact lintegral_exactKickPointScoreSampledDerivative_abs_rpow_le
          hn hr e target fixed i (j + q.1) x htarget hfrequency hR hresidual hcov hfourth
          hRscale (lt_of_lt_of_le (by norm_num) hp)
      _ = ENNReal.ofReal
          (6 * p * (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) := by
        simp
  have hsumMoment :
      ∫⁻ z, ∑ q : Fin 11, g q z ∂μ ≤
        (Fintype.card (Fin 11) : ℝ≥0∞) *
          ENNReal.ofReal
            (6 * p * (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) := by
    rw [lintegral_finsetSum]
    · calc
        _ = ∑ q : Fin 11, ∫⁻ z, g q z ∂μ := by simp
        _ ≤ ∑ q : Fin 11, ENNReal.ofReal
            (6 * p * (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) :=
          Finset.sum_le_sum fun q _ ↦ hmoment q
        _ = _ := by simp
    · intro q hq
      exact hg q
  have hK : 0 ≤ (11 : ℝ) ^ (p / 2 - 1) := by positivity
  have hcard : (Fintype.card (Fin 11) : ℝ) = 11 := by norm_num
  have haggregate (z : InitializationCoordinate n r → ℝ) :
      ENNReal.ofReal
        (normalizedIntervalH10Norm (f z) (hf z) ^ p) ≤
        ENNReal.ofReal ((11 : ℝ) ^ (p / 2 - 1)) *
          ∑ q : Fin 11, ENNReal.ofReal (d q z ^ p) := by
    have hnorm : normalizedIntervalH10Norm (f z) (hf z) =
        Real.sqrt (∑ q : Fin 11, d q z ^ 2) := by
      calc
        normalizedIntervalH10Norm (f z) (hf z) =
            Real.sqrt (normalizedIntervalH10Norm (f z) (hf z) ^ 2) := by
          exact (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (∑ q : Fin 11, d q z ^ 2) := by
          rw [normalizedIntervalH10Norm_sq]
    have hfinite := sqrt_sum_sq_rpow_le_card_mul_sum_rpow
      (fun q : Fin 11 ↦ d q z) hp (fun q ↦ norm_nonneg _)
    have hreal : normalizedIntervalH10Norm (f z) (hf z) ^ p ≤
        (11 : ℝ) ^ (p / 2 - 1) * ∑ q : Fin 11, d q z ^ p := by
      rw [hnorm]
      rw [hcard] at hfinite
      exact hfinite
    calc
      _ ≤ ENNReal.ofReal
          ((11 : ℝ) ^ (p / 2 - 1) * ∑ q : Fin 11, d q z ^ p) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ((11 : ℝ) ^ (p / 2 - 1)) *
          ∑ q : Fin 11, ENNReal.ofReal (d q z ^ p) := by
        rw [ENNReal.ofReal_mul hK,
          ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
            (fun q _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  have hrowPoint (z : InitializationCoordinate n r → ℝ) :
      ENNReal.ofReal (normalizedIntervalH10Norm (f z) (hf z) ^ p) ≤
        ENNReal.ofReal ((11 : ℝ) ^ (p / 2 - 1)) * ∑ q : Fin 11, g q z := by
    calc
      _ ≤ ENNReal.ofReal ((11 : ℝ) ^ (p / 2 - 1)) *
          ∑ q : Fin 11, ENNReal.ofReal (d q z ^ p) := haggregate z
      _ ≤ ENNReal.ofReal ((11 : ℝ) ^ (p / 2 - 1)) * ∑ q : Fin 11, g q z :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun q _ ↦ hsource q z) (by positivity)
  have hsumMeas : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      ∑ q : Fin 11, g q z) := by
    apply Finset.measurable_sum
    intro q hq
    exact hg q
  have hrowIntegral :
      ∫⁻ z, ENNReal.ofReal (normalizedIntervalH10Norm (f z) (hf z) ^ p) ∂μ ≤
        ENNReal.ofReal ((11 : ℝ) ^ (p / 2 - 1)) *
          ((Fintype.card (Fin 11) : ℝ≥0∞) *
            ENNReal.ofReal
              (6 * p * (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p)) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal ((11 : ℝ) ^ (p / 2 - 1)) *
          ∑ q : Fin 11, g q z ∂μ := by
        apply lintegral_mono
        exact hrowPoint
      _ = ENNReal.ofReal ((11 : ℝ) ^ (p / 2 - 1)) *
          (∫⁻ z, ∑ q : Fin 11, g q z ∂μ) := by
        rw [lintegral_const_mul'' _ hsumMeas.aemeasurable]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumMoment (by positivity)
  have hcollapse :
      (11 : ℝ) ^ (p / 2 - 1) * (11 *
        (6 * p * (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p)) =
        6 * p * (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p := by
    have hroot : (11 : ℝ) ^ (p / 2 - 1) * 11 = (11 : ℝ) ^ (p / 2) := by
      calc
        _ = (11 : ℝ) ^ (p / 2 - 1) * (11 : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = (11 : ℝ) ^ ((p / 2 - 1) + 1) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 11)]
        _ = _ := by congr 1 <;> ring
    have hbase : 0 ≤ 12 * R / Real.sqrt (r : ℝ) := by positivity
    have hscale :
        (Real.sqrt 11) ^ p * (12 * R / Real.sqrt (r : ℝ)) ^ p =
          (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ)) ^ p := by
      rw [← Real.mul_rpow (Real.sqrt_nonneg 11) hbase]
      congr 1
      ring
    calc
      _ = 6 * p *
          ((11 : ℝ) ^ (p / 2 - 1) * 11) *
            (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p := by ring
      _ = 6 * p * (11 : ℝ) ^ (p / 2) *
          (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p := by rw [hroot]
      _ = 6 * p * (Real.sqrt 11) ^ p *
          (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p := by
        rw [Real.rpow_div_two_eq_sqrt p (by norm_num : (0 : ℝ) ≤ 11)]
      _ = 6 * p *
          ((Real.sqrt 11) ^ p * (12 * R / Real.sqrt (r : ℝ)) ^ p) *
          Real.Gamma p := by ring
      _ = _ := by rw [hscale]
  calc
    ∫⁻ z, ENNReal.ofReal
        (normalizedIntervalH10Norm
          (f z) (hf z) ^ p)
        ∂initializationProbabilitySpace n r
      = ∫⁻ z, ENNReal.ofReal (normalizedIntervalH10Norm (f z) (hf z) ^ p) ∂μ := by
          rfl
    _ ≤ ENNReal.ofReal ((11 : ℝ) ^ (p / 2 - 1)) *
        ((Fintype.card (Fin 11) : ℝ≥0∞) *
          ENNReal.ofReal
            (6 * p * (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p)) := hrowIntegral
    _ = ENNReal.ofReal
        ((11 : ℝ) ^ (p / 2 - 1) *
          ((Fintype.card (Fin 11) : ℝ) *
            (6 * p * (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p))) := by
      rw [show (Fintype.card (Fin 11) : ℝ≥0∞) =
          ENNReal.ofReal (Fintype.card (Fin 11) : ℝ) by norm_num]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card (Fin 11) : ℝ))]
      rw [← ENNReal.ofReal_mul hK]
    _ = ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) := by
      rw [hcard]
      congr 1

/-- The undifferentiated coordinate theorem is the `j = 0` case of the
shifted derivative-section API. -/
theorem lintegral_initialHiddenKickPointScoreH10Coordinate_rpow_le
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {R p : ℝ} (hR : 2 ≤ R)
    (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (hcov : paperOuterRowCovarianceBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hfourth : exactKickOuterRowFourthBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hRscale : R ^ 2 ≤ (r : ℝ) / 4) (hp : 2 ≤ p) :
    ∫⁻ z, ENNReal.ofReal
      (normalizedIntervalH10Norm
        (fun x ↦ initialHiddenKickPointScore e target
          (initializationOutputAmplitudeVector n r z) fixed x i)
        (contDiff_initialHiddenKickPointScore_ten e target
          (initializationOutputAmplitudeVector n r z) fixed i htarget hn hfrequency) ^ p)
      ∂initializationProbabilitySpace n r ≤
      ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) := by
  simpa only [iteratedDeriv_zero] using
    (lintegral_initialHiddenKickPointScoreIteratedDerivativeH10Coordinate_rpow_le
      hn hr e target fixed i 0 htarget hfrequency hR hresidual hcov hfourth
      hRscale hp)

end

end MMNNTrain
