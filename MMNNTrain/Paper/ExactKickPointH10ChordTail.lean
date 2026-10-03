import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordScore
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordScoreEnergySplice
import MMNNTrain.Initialization.Fields.Score.InitializationExactScorePointIteratedDerivative
import MMNNTrain.Model.Analysis.BoundedIntervalSobolev10Embedding
import MMNNTrain.Paper.ExactKickUpperMomentSchedule
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.MeanInequalities

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: A source H10 norm controls the actual point-score divided difference and hence
the Euclidean compactified-chord score.
Lean entry:
`norm_initialHiddenKickCompactifiedChordScoreEuclideanVector_le_three_mul_pointH10RowEnergy`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Point-score `H^10` control of the exact compactified chord

This module records the economical deterministic half of the paper's
one-dimensional route.  The exact score on a compactified chord is a divided
difference of the *actual* point-score field; consequently its vector
supremum is controlled by the row Hilbert sum of the point-score `H^10`
norms, with no extra `sqrt r` loss.

The corresponding amplitude `L^p` bound for that row `H^10` norm is not
asserted here. Existing score moment lemmas bound each fixed source section;
the remaining bridge is to aggregate those section moments through the
source `L^2` derivative norms and the finite row Hilbert sum. The required
one-hot schedule is trace level `sqrt (2 / (3*r))`, rate proportional to
`sqrt r / max(R,1)`, and `tau = 6*rate`; it is not the existing rate-one
specialization. This scaling preserves the coordinate moment scale
`(C*R/sqrt r)^p`, which cancels the row-width factor under the finite
Hilbert-sum `L^p` estimate. The `q = 0` kernel test has bound two and costs a
fixed factor `2^p`; all positive derivative orders through ten have unit
test bound on the unit-frequency event.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The actual point-score coordinate is `C^10` on the chart whenever the
target is continuous and the fixed frequencies are supported in `[-1,1]`.
The iterated-derivative identities and continuity are passed through the
score integral in `InitializationExactScorePointIteratedDerivative`. -/
theorem contDiff_initialHiddenKickPointScore_ten
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) :
    ContDiff ℝ 10 (fun x ↦ initialHiddenKickPointScore e target a fixed x i) := by
  apply (contDiff_nat_iff_iteratedDeriv (n := 10)).2
  constructor
  · intro q hq
    rw [iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
      e target a fixed i htarget hn hfrequency q]
    exact continuous_initialHiddenKickPointScoreIteratedDerivative
      e target a fixed i htarget hn hfrequency q
  · intro q hq
    rw [iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
      e target a fixed i htarget hn hfrequency q]
    intro x
    exact (hasDerivAt_initialHiddenKickPointScoreIteratedDerivative
      e target a fixed i htarget hn hfrequency q x).differentiableAt

/-- The diagonal/off-diagonal divided difference of an actual point-score
coordinate is bounded by three times its normalized interval `H^10` norm.
The endpoint condition is precisely the compactified chart `[-1,1]`. -/
theorem abs_initialHiddenKickPointScoreDividedDifference_le_three_mul_H10
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |initialHiddenKickPointScoreDividedDifference e target a fixed x y i| ≤
      3 * normalizedIntervalH10Norm
        (fun u ↦ initialHiddenKickPointScore e target a fixed u i)
        (contDiff_initialHiddenKickPointScore_ten
          e target a fixed i htarget hn hfrequency) := by
  let f : ℝ → ℝ := fun u ↦ initialHiddenKickPointScore e target a fixed u i
  let hf : ContDiff ℝ 10 f :=
    contDiff_initialHiddenKickPointScore_ten e target a fixed i htarget hn hfrequency
  let H : ℝ := normalizedIntervalH10Norm f hf
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hderivBound : ∀ u ∈ Icc (-1 : ℝ) 1, ‖deriv f u‖ ≤ 3 * H := by
    intro u hu
    rw [← iteratedDeriv_one]
    exact norm_iteratedDeriv_le_three_mul_normalizedIntervalH10Norm
      f hf ⟨1, by omega⟩ hu
  have hLip : ‖f y - f x‖ ≤ (3 * H) * ‖y - x‖ :=
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := deriv f) (C := 3 * H)
      (fun u _hu ↦ (hdiff u).hasDerivAt.hasDerivWithinAt)
      hderivBound hx hy
  by_cases hxy : x = y
  · subst y
    have hdiag : ‖deriv f x‖ ≤ 3 * H := hderivBound x hx
    simpa [initialHiddenKickPointScoreDividedDifference, f, Real.norm_eq_abs] using hdiag
  · rw [initialHiddenKickPointScoreDividedDifference]
    simp only [if_neg hxy]
    have hden : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hnum : |f x - f y| ≤ (3 * H) * |x - y| := by
      calc
        |f x - f y| = ‖f y - f x‖ := by
          rw [Real.norm_eq_abs]
          calc
            |f x - f y| = |-(f y - f x)| := by congr 1 <;> ring
            _ = |f y - f x| := abs_neg _
        _ ≤ (3 * H) * ‖y - x‖ := hLip
        _ = (3 * H) * |x - y| := by
          rw [Real.norm_eq_abs]
          congr 1
          rw [show y - x = -(x - y) by ring, abs_neg]
    rw [abs_div]
    exact (div_le_iff₀ hden).2 hnum

/-- The exact compactified chord score is bounded coordinatewise by the
point-score `H^10` norm; this is the manuscript's divided-difference step,
without replacing the adaptive score by a frozen reference field. -/
theorem abs_initialHiddenKickCompactifiedChordScore_le_three_mul_H10
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (i : Fin r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |initialHiddenKickCompactifiedChordScore e target a fixed x y i| ≤
      3 * normalizedIntervalH10Norm
        (fun u ↦ initialHiddenKickPointScore e target a fixed u i)
        (contDiff_initialHiddenKickPointScore_ten
          e target a fixed i htarget hn hfrequency) := by
  rw [initialHiddenKickCompactifiedChordScore_eq_pointScoreDividedDifference
    e target a fixed x y hn hfrequency htarget i]
  exact abs_initialHiddenKickPointScoreDividedDifference_le_three_mul_H10
    e target a fixed i htarget hn hfrequency hx hy

/-- Rowwise smooth-core `H^10` energy of the actual point-score field.
This is the quantity whose amplitude `L^p` control is needed by the exact
chord tail argument. -/
def initialHiddenKickPointScoreH10RowEnergy {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) : ℝ :=
  Real.sqrt (∑ i : Fin r,
    (normalizedIntervalH10Norm
      (fun u ↦ initialHiddenKickPointScore e target a fixed u i)
      (contDiff_initialHiddenKickPointScore_ten
        e target a fixed i htarget hn hfrequency)) ^ 2)

/-- The sampled `q`th derivative of one actual point-score coordinate. -/
def exactKickPointScoreSampledDerivative {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (z : InitializationCoordinate n r → ℝ)
    (i : Fin r) (q : ℕ) (x : ℝ) : ℝ :=
  initialHiddenKickPointScoreIteratedDerivative e target
    (initializationOutputAmplitudeVector n r z) fixed i q x

/-- The fixed-section test, normalized to have sup norm at most one. Only
the undifferentiated kernel requires the factor two. -/
def exactKickPointScoreMomentTest {n r : ℕ}
    (fixed : FixedParameters n r) (q : ℕ) (x y : ℝ) : ℝ :=
  initialKickKernelIteratedDerivative fixed q x y /
    (if q = 0 then 2 else 1)

private theorem continuous_initialKickKernelIteratedDerivative_right
    {n r : ℕ} (fixed : FixedParameters n r) (q : ℕ) (x : ℝ) :
    Continuous (fun z ↦ initialKickKernelIteratedDerivative fixed q x z) := by
  by_cases hq : q = 0
  · subst q
    simpa [initialKickKernelIteratedDerivative] using continuous_innerKernel_right fixed x
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hEq : (fun z ↦ initialKickKernelIteratedDerivative fixed q x z) =
        fun z ↦ (1 / (n : ℝ)) * ∑ j,
          innerFeatureDerivativeJet fixed j q x * innerFeature fixed j z := by
      funext z
      exact initialKickKernelIteratedDerivative_eq_sum fixed hqpos x z
    rw [hEq]
    apply continuous_const.mul
    apply continuous_finsetSum Finset.univ
    intro j hj
    change Continuous (fun z : ℝ ↦ fixed.innerFrequency j ^ q *
      iteratedDeriv q Real.sin (fixed.innerFrequency j * x + fixed.innerPhase j) *
        innerFeature fixed j z)
    exact (continuous_const.mul continuous_const).mul (continuous_innerFeature fixed j)

private theorem continuous_exactKickPointScoreMomentTest
    {n r : ℕ} (fixed : FixedParameters n r) (q : ℕ) (x : ℝ) :
    Continuous (exactKickPointScoreMomentTest fixed q x) := by
  unfold exactKickPointScoreMomentTest
  have hz : Continuous (fun y : ℝ ↦
      initialKickKernelIteratedDerivative fixed q x y) :=
    continuous_initialKickKernelIteratedDerivative_right fixed q x
  exact hz.div_const _

private theorem abs_exactKickPointScoreMomentTest_le_one
    {n r : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    (q : ℕ) (x y : ℝ) :
    |exactKickPointScoreMomentTest fixed q x y| ≤ 1 := by
  by_cases hq : q = 0
  · subst q
    have hkernel := abs_innerKernel_le_two fixed hn x y
    change |innerKernel fixed x y / 2| ≤ 1
    rw [abs_div]
    norm_num
    linarith
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hkernel := abs_initialKickKernelIteratedDerivative_le_one
      fixed hn hfrequency hqpos x y
    simpa [exactKickPointScoreMomentTest, hq] using hkernel

private theorem initialHiddenKickScore_smul_test
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (v : ℝ → ℝ) (i : Fin r) (c : ℝ) :
    initialHiddenKickScore e target a (c • v) i =
      c * initialHiddenKickScore e target a v i := by
  unfold initialHiddenKickScore
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (fun y ↦
      (initialResidualOffset e target y + initialOutputAmplitudeLinearMap e y a) *
        initialHiddenResponseLinearMap e i y a * (c * v y)) =
      fun y ↦ c * ((initialResidualOffset e target y +
        initialOutputAmplitudeLinearMap e y a) *
        initialHiddenResponseLinearMap e i y a * v y) by
    funext y
    ring]
  rw [integral_const_mul]

/-- The sampled exact point-score derivative is jointly measurable in its
chart point and standardized amplitude block. Fixed-chart measurability is
the finite quadratic amplitude expansion; fixed-sample continuity is the
all-order differentiation-under-the-integral result. -/
theorem measurable_exactKickPointScoreSampledDerivative_joint
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (i : Fin r) (q : ℕ)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1) :
    Measurable (Function.uncurry
      (fun x (z : InitializationCoordinate n r → ℝ) ↦
        exactKickPointScoreSampledDerivative e target fixed z i q x)) := by
  let u : ℝ → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun x z ↦ exactKickPointScoreSampledDerivative e target fixed z i q x
  have hc : ∀ z, Continuous (fun x ↦ u x z) := by
    intro z
    exact continuous_initialHiddenKickPointScoreIteratedDerivative
      e target (initializationOutputAmplitudeVector n r z) fixed i
      htarget hn hfrequency q
  have hm : ∀ x, Measurable (u x) := by
    intro x
    let v : ℝ → ℝ := exactKickPointScoreMomentTest fixed q x
    let c : ℝ := if q = 0 then 2 else 1
    have hv : Continuous v := continuous_exactKickPointScoreMomentTest fixed q x
    have ha (k : Fin n) : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        initializationOutputAmplitudeVector n r z k) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦ z (.outputAmplitude k))
      exact measurable_pi_apply _
    have hlinear : Measurable (fun z ↦
        ∑ k, initializationOutputAmplitudeVector n r z k *
          initialHiddenKickScoreLinearCoefficient e target v i k) := by
      apply Finset.measurable_sum
      intro k _
      exact (ha k).mul measurable_const
    have hquadratic : Measurable (fun z ↦
        ∑ k, ∑ l, initializationOutputAmplitudeVector n r z k *
          initializationOutputAmplitudeVector n r z l *
            initialHiddenKickScoreQuadraticCoefficient e v i k l) := by
      apply Finset.measurable_sum
      intro k _
      apply Finset.measurable_sum
      intro l _
      exact ((ha k).mul (ha l)).mul measurable_const
    have hformula : (fun z : InitializationCoordinate n r → ℝ ↦ u x z) = fun z ↦
        c * ((∑ k, initializationOutputAmplitudeVector n r z k *
          initialHiddenKickScoreLinearCoefficient e target v i k) +
        ∑ k, ∑ l, initializationOutputAmplitudeVector n r z k *
          initializationOutputAmplitudeVector n r z l *
            initialHiddenKickScoreQuadraticCoefficient e v i k l) := by
      funext z
      have hkernel : (fun y ↦ initialKickKernelIteratedDerivative fixed q x y) = c • v := by
        funext y
        by_cases hq : q = 0
        · subst q
          simp [c, v, exactKickPointScoreMomentTest]
          ring
        · simp [c, v, exactKickPointScoreMomentTest, hq]
      change initialHiddenKickScore e target
        (initializationOutputAmplitudeVector n r z)
        (fun y ↦ initialKickKernelIteratedDerivative fixed q x y) i = _
      rw [hkernel, initialHiddenKickScore_smul_test]
      rw [initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous
        e target (initializationOutputAmplitudeVector n r z) v i htarget hv]
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦ u x z)
    rw [hformula]
    exact measurable_const.mul (hlinear.add hquadratic)
  exact measurable_uncurry_of_continuous_of_measurable hc hm

/-- At a fixed point and derivative order, the scheduled score moment theorem
applies with the manuscript's width-matched coordinate scale. For order zero
the test is halved before invoking it, then homogeneity contributes the
recorded factor two inside the radius `12 R / sqrt r`. -/
theorem lintegral_exactKickPointScoreSampledDerivative_abs_rpow_le
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (i : Fin r) (q : ℕ) (x : ℝ)
    (htarget : Continuous target)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {R p : ℝ} (hR : 2 ≤ R)
    (hresidual : ∀ y, |initialResidualOffset e target y| ≤ R)
    (hcov : paperOuterRowCovarianceBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hfourth : exactKickOuterRowFourthBound
      (fun k l ↦ initialOuterWeightFromEnvironment e k l))
    (hRscale : R ^ 2 ≤ (r : ℝ) / 4) (hp : 0 < p) :
    ∫⁻ z, ENNReal.ofReal
      (|exactKickPointScoreSampledDerivative e target fixed z i q x| ^ p)
      ∂initializationProbabilitySpace n r ≤
    ENNReal.ofReal
      (6 * p * (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) := by
  let v : ℝ → ℝ := exactKickPointScoreMomentTest fixed q x
  have hv : Continuous v := continuous_exactKickPointScoreMomentTest fixed q x
  have hunit : ∀ y, |v y| ≤ 1 :=
    abs_exactKickPointScoreMomentTest_le_one fixed hn hfrequency q x
  have hmoment :=
    lintegral_initialHiddenKickScore_coordinate_abs_rpow_le_of_scheduled_rowCovariance_rowFourth
      hn hr e target v i htarget hv hunit hR hresidual hcov hfourth hRscale hp
  have hscore : ∀ z,
      exactKickPointScoreSampledDerivative e target fixed z i q x =
        (if q = 0 then (2 : ℝ) else 1) *
          initialHiddenKickScore e target (initializationOutputAmplitudeVector n r z) v i := by
    intro z
    let a := initializationOutputAmplitudeVector n r z
    let c : ℝ := if q = 0 then 2 else 1
    have hkernel : (fun y ↦ initialKickKernelIteratedDerivative fixed q x y) =
        c • v := by
      funext y
      by_cases hq : q = 0
      · subst q
        simp [c, v, exactKickPointScoreMomentTest]
        ring
      · simp [c, v, exactKickPointScoreMomentTest, hq]
    change initialHiddenKickScore e target a
      (fun y ↦ initialKickKernelIteratedDerivative fixed q x y) i =
      c * initialHiddenKickScore e target a v i
    rw [hkernel]
    exact initialHiddenKickScore_smul_test e target a v i c
  -- The q=0 rescaling is exact; for all q, dominate its pth power by the
  -- uniform factor `2^p` and combine powers into the scale `12 R / sqrt r`.
  have hpoint (z : InitializationCoordinate n r → ℝ) :
      ENNReal.ofReal
        (|exactKickPointScoreSampledDerivative e target fixed z i q x| ^ p) ≤
      ENNReal.ofReal (2 ^ p) * ENNReal.ofReal
        (|initialHiddenKickScore e target
          (initializationOutputAmplitudeVector n r z) v i| ^ p) := by
    rw [hscore z, abs_mul]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hc : |if q = 0 then (2 : ℝ) else 1| ≤ 2 := by
      by_cases hq : q = 0 <;> simp [hq]
    have hc0 : 0 ≤ |if q = 0 then (2 : ℝ) else 1| := abs_nonneg _
    have hs0 : 0 ≤ |initialHiddenKickScore e target
        (initializationOutputAmplitudeVector n r z) v i| := abs_nonneg _
    rw [Real.mul_rpow hc0 hs0]
    calc
      _ ≤ 2 ^ p * |initialHiddenKickScore e target
          (initializationOutputAmplitudeVector n r z) v i| ^ p :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hc0 hc hp.le) (Real.rpow_nonneg hs0 _)
      _ = _ := rfl
  have hmoment' :
      ∫⁻ z, ENNReal.ofReal
        (|exactKickPointScoreSampledDerivative e target fixed z i q x| ^ p)
        ∂initializationProbabilitySpace n r ≤
      ENNReal.ofReal
        (2 ^ p * (6 * p * (6 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p)) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (2 ^ p) * ENNReal.ofReal
          (|initialHiddenKickScore e target
            (initializationOutputAmplitudeVector n r z) v i| ^ p)
          ∂initializationProbabilitySpace n r := by
        apply lintegral_mono
        exact hpoint
      _ = ENNReal.ofReal (2 ^ p) * ∫⁻ z, ENNReal.ofReal
          (|initialHiddenKickScore e target
            (initializationOutputAmplitudeVector n r z) v i| ^ p)
          ∂initializationProbabilitySpace n r := by
        have hsample : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
            exactKickPointScoreSampledDerivative e target fixed z i q x) := by
          have hjoint := measurable_exactKickPointScoreSampledDerivative_joint
            e target fixed i q htarget hn hfrequency
          have hchart : Measurable
              (fun z : InitializationCoordinate n r → ℝ ↦ (x, z)) := by
            exact (measurable_const : Measurable
              (fun _ : InitializationCoordinate n r → ℝ ↦ x)).prodMk measurable_id
          change Measurable
            ((Function.uncurry (fun x (z : InitializationCoordinate n r → ℝ) ↦
              exactKickPointScoreSampledDerivative e target fixed z i q x)) ∘
                fun z ↦ (x, z))
          exact hjoint.comp hchart
        let c : ℝ := if q = 0 then 2 else 1
        have hc : c ≠ 0 := by
          dsimp [c]
          split <;> norm_num
        have hback : (fun z : InitializationCoordinate n r → ℝ ↦
            initialHiddenKickScore e target
              (initializationOutputAmplitudeVector n r z) v i) =
            fun z ↦ c⁻¹ * exactKickPointScoreSampledDerivative e target fixed z i q x := by
          funext z
          rw [hscore z]
          rw [show (if q = 0 then (2 : ℝ) else 1) = c by rfl]
          field_simp [hc]
        have hscoreMeasurable : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
            initialHiddenKickScore e target
              (initializationOutputAmplitudeVector n r z) v i) := by
          rw [hback]
          exact measurable_const.mul hsample
        have hpMeasure : Continuous (fun y : ℝ ↦ |y| ^ p) :=
          (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp continuous_abs
        have hmomentMeasurable : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
            ENNReal.ofReal
              (|initialHiddenKickScore e target
                (initializationOutputAmplitudeVector n r z) v i| ^ p)) :=
          ENNReal.measurable_ofReal.comp (hpMeasure.measurable.comp hscoreMeasurable)
        rw [lintegral_const_mul'' _ hmomentMeasurable.aemeasurable]
      _ ≤ ENNReal.ofReal (2 ^ p) * ENNReal.ofReal
          (6 * p * (6 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) :=
        mul_le_mul_of_nonneg_left hmoment (by positivity)
      _ = ENNReal.ofReal
          (2 ^ p * (6 * p * (6 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p)) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ p)]
  have hcollapse :
      2 ^ p * (6 * p * (6 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p) =
        6 * p * (12 * R / Real.sqrt (r : ℝ)) ^ p * Real.Gamma p := by
    calc
      _ = (6 * p * Real.Gamma p) *
          (2 ^ p * (6 * R / Real.sqrt (r : ℝ)) ^ p) := by ring
      _ = (6 * p * Real.Gamma p) *
          (2 * (6 * R / Real.sqrt (r : ℝ))) ^ p := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      _ = (6 * p * Real.Gamma p) *
          (12 * R / Real.sqrt (r : ℝ)) ^ p := by
        rw [show 2 * (6 * R / Real.sqrt (r : ℝ)) =
          12 * R / Real.sqrt (r : ℝ) by ring]
      _ = _ := by ring
  rw [hcollapse] at hmoment'
  exact hmoment'

/-- The actual Euclidean chord field is controlled by the Hilbert sum of the
coordinate `H^10` norms. Summing the coordinate inequalities in squares
cancels the otherwise wasteful `sqrt r` union-bound loss. -/
theorem norm_initialHiddenKickCompactifiedChordScoreEuclideanVector_le_three_mul_pointH10RowEnergy
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r)
    (htarget : Continuous target) (hn : 0 < n)
    (hfrequency : ∀ k, |fixed.innerFrequency k| ≤ 1)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
      e target a fixed x y‖ ≤
      3 * initialHiddenKickPointScoreH10RowEnergy
        e target a fixed htarget hn hfrequency := by
  rw [norm_initialHiddenKickCompactifiedChordScoreEuclideanVector]
  let H : Fin r → ℝ := fun i ↦ normalizedIntervalH10Norm
    (fun u ↦ initialHiddenKickPointScore e target a fixed u i)
    (contDiff_initialHiddenKickPointScore_ten
      e target a fixed i htarget hn hfrequency)
  have hsum : (∑ i, (initialHiddenKickCompactifiedChordScore
      e target a fixed x y i) ^ 2) ≤ 9 * ∑ i, (H i) ^ 2 := by
    calc
      _ ≤ ∑ i, (3 * H i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := abs_initialHiddenKickCompactifiedChordScore_le_three_mul_H10
          e target a fixed i htarget hn hfrequency hx hy
        have hH : 0 ≤ H i := by dsimp [H]; exact norm_nonneg _
        have hsquare := (sq_le_sq₀ (abs_nonneg _)
          (mul_nonneg (by norm_num) hH)).mpr hi
        simpa [sq_abs, H] using hsquare
      _ = 9 * ∑ i, (H i) ^ 2 := by
        calc
          _ = ∑ i, 9 * (H i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = 9 * ∑ i, (H i) ^ 2 := by rw [Finset.mul_sum]
  calc
    _ = Real.sqrt (∑ i, (initialHiddenKickCompactifiedChordScore
        e target a fixed x y i) ^ 2) := rfl
    _ ≤ Real.sqrt (9 * ∑ i, (H i) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 3 * Real.sqrt (∑ i, (H i) ^ 2) := by
      rw [Real.sqrt_mul (by norm_num)]
      norm_num
    _ = 3 * initialHiddenKickPointScoreH10RowEnergy
        e target a fixed htarget hn hfrequency := by
      rfl

end

end MMNNTrain
