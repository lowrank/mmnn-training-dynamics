import MMNNTrain.Paper.ExactKickPointH10ChordTail
import MMNNTrain.Paper.ExactKickPointH10CoordinateMoment
import MMNNTrain.Scaffold.Analysis.Inequalities.FiniteHilbertRpow
import MMNNTrain.Model.Analysis.NormalizedIntervalLpComparison
import Mathlib.MeasureTheory.Integral.Prod

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: Aggregates derivative-section moments into the source-L2 H10 coordinate norm
and the finite row Hilbert energy.
Lean entry: `lintegral_initialHiddenKickPointScoreH10RowEnergy_rpow_le`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Fixed-environment `H^10` moments for the exact point-score row

This file carries the fixed-section derivative moments through the normalized
source `L²` jet and the finite hidden-coordinate Hilbert sum. Environment
event scheduling and its probability charge are kept separate.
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

/-- Every fixed-order point-score derivative section retains ten derivatives
on the compact source interval. -/
theorem contDiff_initialHiddenKickPointScore_iterated_ten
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
    rw [iteratedDeriv_shift j q]
    rw [iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
      e target a fixed i htarget hn hfrequency (j + q)]
    exact continuous_initialHiddenKickPointScoreIteratedDerivative
      e target a fixed i htarget hn hfrequency (j + q)
  · intro q hq x
    rw [iteratedDeriv_shift j q]
    rw [iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
      e target a fixed i htarget hn hfrequency (j + q)]
    exact (hasDerivAt_initialHiddenKickPointScoreIteratedDerivative
      e target a fixed i htarget hn hfrequency (j + q) x).differentiableAt

/-- The smooth-core `H^10` norm of the `j`th point-score derivative section
for one hidden coordinate. -/
def initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r) (j : ℕ)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) : ℝ :=
  normalizedIntervalH10Norm
    (fun x ↦ iteratedDeriv j
      (fun u ↦ initialHiddenKickPointScore e target a fixed u i) x)
    (contDiff_initialHiddenKickPointScore_iterated_ten
      e target a fixed i htarget hn hfrequency j)

/-- The `H^10` row energy of the `j`th derivative section. -/
def initialHiddenKickPointScoreIteratedDerivativeH10RowEnergy
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (j : ℕ)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) : ℝ :=
  Real.sqrt (∑ i : Fin r,
    (initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
      e target a fixed i j htarget hn hfrequency) ^ 2)

private theorem norm_normalizedIntervalIteratedDerivL2_sq_eq_integral
    (f : ℝ → ℝ) (hf : ContDiff ℝ 10 f) (m : Fin 11) :
    ‖normalizedIntervalIteratedDerivL2 f hf m‖ ^ 2 =
      ∫ x, (iteratedDeriv m.1 f x) ^ 2 ∂normalizedIntervalMeasure := by
  have hmem := normalizedInterval_iteratedDeriv_memLpTwo f hf m
  have h := norm_toLp_sq_eq_integral_norm_sq_normalizedInterval
    (iteratedDeriv m.1 f) hmem
  simpa only [normalizedIntervalIteratedDerivL2, Real.norm_eq_abs, sq_abs] using h

private theorem iteratedDeriv_initialHiddenKickPointScore_shifted_eq_iteratedScore
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) (j q : ℕ) :
    iteratedDeriv q
      (fun x ↦ iteratedDeriv j
        (fun u ↦ initialHiddenKickPointScore e target a fixed u i) x) =
      initialHiddenKickPointScoreIteratedDerivative e target a fixed i (j + q) := by
  rw [iteratedDeriv_shift j q]
  exact iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
    e target a fixed i htarget hn hfrequency (j + q)

private theorem measurable_initialHiddenKickPointScoreIteratedDerivativeH10CoordinateMoment
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (i : Fin r) (j : ℕ)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) {p : ℝ} (hp : 2 ≤ p) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      ENNReal.ofReal
        (initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
          e target (initializationOutputAmplitudeVector n r z) fixed i j
          htarget hn hfrequency ^ p)) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hsectionMeas (q : Fin 11) : Measurable (fun z :
      InitializationCoordinate n r → ℝ ↦
      ∫ x, (exactKickPointScoreSampledDerivative e target fixed z i
        (j + q.1) x) ^ 2 ∂normalizedIntervalMeasure) := by
    have hderivJoint := measurable_exactKickPointScoreSampledDerivative_joint
      e target fixed i (j + q.1) htarget hn hfrequency
    have hswap : Measurable (Function.uncurry
        (fun z (x : ℝ) ↦ exactKickPointScoreSampledDerivative e target fixed z i
          (j + q.1) x)) := by
      change Measurable
        ((Function.uncurry
          (fun (x : ℝ) (z : InitializationCoordinate n r → ℝ) ↦
            exactKickPointScoreSampledDerivative e target fixed z i (j + q.1) x)) ∘
          Prod.swap)
      exact hderivJoint.comp measurable_swap
    have hsq : Measurable (Function.uncurry
        (fun z (x : ℝ) ↦ (exactKickPointScoreSampledDerivative
          e target fixed z i (j + q.1) x) ^ 2)) := hswap.pow_const 2
    exact hsq.stronglyMeasurable.integral_prod_right'.measurable
  have hsumMeas : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      ∑ q : Fin 11, ∫ x, (exactKickPointScoreSampledDerivative
        e target fixed z i (j + q.1) x) ^ 2 ∂normalizedIntervalMeasure) := by
    apply Finset.measurable_sum
    intro q hq
    exact hsectionMeas q
  have hnormSq (z : InitializationCoordinate n r → ℝ) :
      initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
        e target (initializationOutputAmplitudeVector n r z) fixed i j
        htarget hn hfrequency ^ 2 =
      ∑ q : Fin 11, ∫ x,
        (exactKickPointScoreSampledDerivative e target fixed z i (j + q.1) x) ^ 2
          ∂normalizedIntervalMeasure := by
    let f : ℝ → ℝ := fun x ↦ iteratedDeriv j
      (fun u ↦ initialHiddenKickPointScore e target
        (initializationOutputAmplitudeVector n r z) fixed u i) x
    let hf : ContDiff ℝ 10 f :=
      contDiff_initialHiddenKickPointScore_iterated_ten e target
        (initializationOutputAmplitudeVector n r z) fixed i htarget hn hfrequency j
    change normalizedIntervalH10Norm f hf ^ 2 = _
    rw [normalizedIntervalH10Norm_sq]
    apply Finset.sum_congr rfl
    intro q hq
    rw [norm_normalizedIntervalIteratedDerivL2_sq_eq_integral f hf q]
    rw [iteratedDeriv_initialHiddenKickPointScore_shifted_eq_iteratedScore
      e target (initializationOutputAmplitudeVector n r z) fixed i htarget hn
      hfrequency j q.1]
    simp only [exactKickPointScoreSampledDerivative]
  have hnormMeas : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
        e target (initializationOutputAmplitudeVector n r z) fixed i j
        htarget hn hfrequency) := by
    have hnormEq :
        (fun z : InitializationCoordinate n r → ℝ ↦
          initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
            e target (initializationOutputAmplitudeVector n r z) fixed i j
            htarget hn hfrequency) =
        fun z ↦ Real.sqrt (∑ q : Fin 11, ∫ x,
          (exactKickPointScoreSampledDerivative e target fixed z i (j + q.1) x) ^ 2
            ∂normalizedIntervalMeasure) := by
      funext z
      calc
        _ = Real.sqrt
            (initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
              e target (initializationOutputAmplitudeVector n r z) fixed i j
              htarget hn hfrequency ^ 2) :=
                (Real.sqrt_sq (norm_nonneg _)).symm
        _ = _ := by rw [hnormSq z]
    rw [hnormEq]
    exact Real.continuous_sqrt.measurable.comp hsumMeas
  have hpower : Continuous (fun y : ℝ ↦ |y| ^ p) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp continuous_abs
  have hpowMeas := ENNReal.measurable_ofReal.comp (hpower.measurable.comp hnormMeas)
  have hnormNonneg (z : InitializationCoordinate n r → ℝ) :
      0 ≤ initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
        e target (initializationOutputAmplitudeVector n r z) fixed i j
        htarget hn hfrequency := norm_nonneg _
  have hpowEq :
      (fun z : InitializationCoordinate n r → ℝ ↦ ENNReal.ofReal
        (initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
          e target (initializationOutputAmplitudeVector n r z) fixed i j
          htarget hn hfrequency ^ p)) =
      fun z ↦ ENNReal.ofReal
        (|initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
          e target (initializationOutputAmplitudeVector n r z) fixed i j
          htarget hn hfrequency| ^ p) := by
    funext z
    rw [abs_of_nonneg (hnormNonneg z)]
  rw [hpowEq]
  exact hpowMeas

/-- For fixed non-amplitude environment and any starting derivative order `j`,
the `p`th moment of the row `H^10` energy is bounded at the width-free scale
`O_p(R)`. It is obtained by aggregating the shifted per-coordinate theorem;
the environment controls remain explicit hypotheses. -/
theorem lintegral_initialHiddenKickPointScoreIteratedDerivativeH10RowEnergy_rpow_le
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (j : ℕ) (htarget : Continuous target)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {R p : ℝ} (hR : 2 ≤ R)
    (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (hcov : paperOuterRowCovarianceBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hfourth : exactKickOuterRowFourthBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hRscale : R ^ 2 ≤ (r : ℝ) / 4) (hp : 2 ≤ p) :
    let μ : Measure (InitializationCoordinate n r → ℝ) :=
      initializationProbabilitySpace n r
    ∫⁻ z, ENNReal.ofReal
      (initialHiddenKickPointScoreIteratedDerivativeH10RowEnergy e target
        (initializationOutputAmplitudeVector n r z) fixed j htarget hn hfrequency ^ p)
      ∂μ ≤ ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * R) ^ p * Real.Gamma p) := by
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let K : ℝ := (Fintype.card (Fin r) : ℝ) ^ (p / 2 - 1)
  let C : ℝ := 6 * p *
    (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p
  have hp0 : 0 < p := by linarith
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  let g : Fin r → (InitializationCoordinate n r → ℝ) → ℝ≥0∞ :=
    fun i z ↦ ENNReal.ofReal
      (initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm e target
        (initializationOutputAmplitudeVector n r z) fixed i j htarget hn hfrequency ^ p)
  have hgmeas (i : Fin r) : Measurable (g i) := by
    simpa only [g] using
      measurable_initialHiddenKickPointScoreIteratedDerivativeH10CoordinateMoment
        e target fixed i j htarget hn hfrequency hp
  have hcoordinateMoment (i : Fin r) : ∫⁻ z, g i z ∂μ ≤ ENNReal.ofReal C := by
    simpa [g, C, initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm] using
      (lintegral_initialHiddenKickPointScoreIteratedDerivativeH10Coordinate_rpow_le
        hn hr e target fixed i j htarget hfrequency hR hresidual hcov hfourth
        hRscale hp)
  have hsumMoment : ∫⁻ z, ∑ i : Fin r, g i z ∂μ ≤
      (Fintype.card (Fin r) : ℝ≥0∞) * ENNReal.ofReal C := by
    rw [lintegral_finsetSum]
    · calc
        _ = ∑ i : Fin r, ∫⁻ z, g i z ∂μ := by simp
        _ ≤ ∑ i : Fin r, ENNReal.ofReal C :=
          Finset.sum_le_sum fun i _ ↦ hcoordinateMoment i
        _ = _ := by simp
    · intro i hi
      exact hgmeas i
  have hcoordinateNonneg (z : InitializationCoordinate n r → ℝ) (i : Fin r) :
      0 ≤ initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm e target
        (initializationOutputAmplitudeVector n r z) fixed i j htarget hn hfrequency :=
    norm_nonneg _
  have haggregate (z : InitializationCoordinate n r → ℝ) :
      ENNReal.ofReal
        (initialHiddenKickPointScoreIteratedDerivativeH10RowEnergy e target
          (initializationOutputAmplitudeVector n r z) fixed j htarget hn hfrequency ^ p) ≤
        ENNReal.ofReal K * ∑ i : Fin r, g i z := by
    have hfinite := sqrt_sum_sq_rpow_le_card_mul_sum_rpow
      (fun i : Fin r ↦ initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm
        e target (initializationOutputAmplitudeVector n r z) fixed i j
        htarget hn hfrequency) hp (hcoordinateNonneg z)
    have hreal :
        initialHiddenKickPointScoreIteratedDerivativeH10RowEnergy e target
          (initializationOutputAmplitudeVector n r z) fixed j htarget hn hfrequency ^ p ≤
        K * ∑ i : Fin r,
          initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm e target
            (initializationOutputAmplitudeVector n r z) fixed i j htarget hn hfrequency ^ p := by
      simpa only [initialHiddenKickPointScoreIteratedDerivativeH10RowEnergy, K] using hfinite
    calc
      _ ≤ ENNReal.ofReal (K * ∑ i : Fin r,
          initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm e target
            (initializationOutputAmplitudeVector n r z) fixed i j htarget hn hfrequency ^ p) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal K * ∑ i : Fin r, g i z := by
        rw [ENNReal.ofReal_mul hK,
          ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
            (fun i _ ↦ Real.rpow_nonneg (hcoordinateNonneg z i) p)]
  have hsumMeas : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      ∑ i : Fin r, g i z) := by
    apply Finset.measurable_sum
    intro i hi
    exact hgmeas i
  have hrowIntegral :
      ∫⁻ z, ENNReal.ofReal
        (initialHiddenKickPointScoreIteratedDerivativeH10RowEnergy e target
          (initializationOutputAmplitudeVector n r z) fixed j htarget hn hfrequency ^ p)
        ∂μ ≤ ENNReal.ofReal K *
          ((Fintype.card (Fin r) : ℝ≥0∞) * ENNReal.ofReal C) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal K * ∑ i : Fin r, g i z ∂μ := by
        apply lintegral_mono
        exact haggregate
      _ = ENNReal.ofReal K * (∫⁻ z, ∑ i : Fin r, g i z ∂μ) := by
        rw [lintegral_const_mul'' _ hsumMeas.aemeasurable]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumMoment (by positivity)
  have hcardReal : (Fintype.card (Fin r) : ℝ) = (r : ℝ) := by simp
  have hcardENN : (Fintype.card (Fin r) : ℝ≥0∞) =
      ENNReal.ofReal (Fintype.card (Fin r) : ℝ) := by norm_num
  have hcollapse : K * ((Fintype.card (Fin r) : ℝ) * C) =
      6 * p * (12 * Real.sqrt 11 * R) ^ p * Real.Gamma p := by
    dsimp [K, C]
    simp only [hcardReal]
    have hroot :
        (r : ℝ) ^ (p / 2 - 1) * (r : ℝ) = (r : ℝ) ^ (p / 2) := by
      calc
        _ = (r : ℝ) ^ (p / 2 - 1) * (r : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (r : ℝ) ^ ((p / 2 - 1) + (1 : ℝ)) := by
          rw [← Real.rpow_add hrReal (p / 2 - 1) (1 : ℝ)]
        _ = _ := by congr 1 <;> ring
    have hscale :
        Real.sqrt (r : ℝ) *
          (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ)) = 12 * Real.sqrt 11 * R := by
      have hrroot : Real.sqrt (r : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hrReal)
      field_simp [hrroot]
    have hleftNonneg : 0 ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
    have hrightNonneg :
        0 ≤ 12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ) := by positivity
    calc
      _ = 6 * p *
          ((r : ℝ) ^ (p / 2 - 1) * (r : ℝ)) *
            (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p := by ring
      _ = 6 * p * (r : ℝ) ^ (p / 2) *
            (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p := by rw [hroot]
      _ = 6 * p * Real.sqrt (r : ℝ) ^ p *
            (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p := by
        rw [Real.rpow_div_two_eq_sqrt p (by positivity)]
      _ = 6 * p *
          ((Real.sqrt (r : ℝ) ^ p) *
            (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ)) ^ p) * Real.Gamma p := by ring
      _ = 6 * p *
          (Real.sqrt (r : ℝ) *
            (12 * Real.sqrt 11 * R / Real.sqrt (r : ℝ))) ^ p * Real.Gamma p := by
        rw [← Real.mul_rpow hleftNonneg hrightNonneg]
      _ = _ := by rw [hscale]
  calc
    ∫⁻ z, ENNReal.ofReal
        (initialHiddenKickPointScoreIteratedDerivativeH10RowEnergy e target
          (initializationOutputAmplitudeVector n r z) fixed j htarget hn hfrequency ^ p)
        ∂μ ≤ ENNReal.ofReal K *
          ((Fintype.card (Fin r) : ℝ≥0∞) * ENNReal.ofReal C) := hrowIntegral
    _ = ENNReal.ofReal (K * ((Fintype.card (Fin r) : ℝ) * C)) := by
      rw [hcardENN]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card (Fin r) : ℝ))]
      rw [← ENNReal.ofReal_mul hK]
    _ = ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * R) ^ p * Real.Gamma p) := by rw [hcollapse]

/-- For fixed non-amplitude environment, the `p`th moment of the entire
hidden-coordinate point-score `H^10` row is bounded at the width-free scale
`O_p(R)`. The `sqrt r` from the finite row Hilbert sum cancels the
`r^(-1/2)` scale of each fixed-section score moment. -/
theorem lintegral_initialHiddenKickPointScoreH10RowEnergy_rpow_le
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (htarget : Continuous target)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {R p : ℝ} (hR : 2 ≤ R)
    (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (hcov : paperOuterRowCovarianceBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hfourth : exactKickOuterRowFourthBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hRscale : R ^ 2 ≤ (r : ℝ) / 4) (hp : 2 ≤ p) :
    let μ : Measure (InitializationCoordinate n r → ℝ) :=
      initializationProbabilitySpace n r
    ∫⁻ z, ENNReal.ofReal
      (initialHiddenKickPointScoreH10RowEnergy e target
        (initializationOutputAmplitudeVector n r z) fixed htarget hn hfrequency ^ p)
      ∂μ ≤ ENNReal.ofReal
        (6 * p * (12 * Real.sqrt 11 * R) ^ p * Real.Gamma p) := by
  simpa [initialHiddenKickPointScoreIteratedDerivativeH10RowEnergy,
    initialHiddenKickPointScoreIteratedDerivativeH10CoordinateNorm,
    initialHiddenKickPointScoreH10RowEnergy, iteratedDeriv_zero] using
    (lintegral_initialHiddenKickPointScoreIteratedDerivativeH10RowEnergy_rpow_le
      hn hr e target fixed 0 htarget hfrequency hR hresidual hcov hfourth hRscale hp)

end

end MMNNTrain
