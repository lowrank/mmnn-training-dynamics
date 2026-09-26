import MMNNTrain.InitializationPostKickCombinedFieldGoodEvent
import MMNNTrain.InitializationFullEntryGaussianTrainableUniformBound
import MMNNTrain.InitializationPostKickFirstFieldGaussianThreshold
import MMNNTrain.InitializationPostKickMatrixFieldGaussianThreshold
import MMNNTrain.InitializationPostKickFineGridLogarithmicSchedule
import MMNNTrain.InitializationPostKickNormalizedTargetSharpEntry

/-!
# Lemma `lem: T A₁`: schedule-calibrated entry fields

This paper-facing owner performs the scalar calibration after the common
first-kick event has supplied pointwise response and matrix-field estimates.
The event and its finite-dimensional ingredients remain reusable scaffolds;
this module records the manuscript-scale consequence in one place.
-/

namespace MMNNTrain

open Filter Topology
open MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000 in
private theorem postKickTA1_responseKickScale
    {n r : ℕ} {Λ E : ℝ} (hn : 0 < n) (hr : 0 < r) (hΛ : 0 ≤ Λ)
    (_hE : 0 ≤ E) :
    2 * Real.sqrt ((n : ℝ) / r) *
        (|etaKick n r Λ| * Real.sqrt (n : ℝ) * E) = 2 * Λ * E := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hrootR : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrR
  have heta : 0 ≤ etaKick n r Λ := by
    unfold etaKick
    positivity
  rw [Real.sqrt_div (Nat.cast_nonneg n), abs_of_nonneg heta]
  unfold etaKick
  field_simp [hnR.ne', hrootR.ne']
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

set_option maxHeartbeats 1000000 in
private theorem postKickTA1_matrixKickScale
    {n r : ℕ} {Λ E : ℝ} (hn : 0 < n) (hr : 0 < r) (hΛ : 0 ≤ Λ)
    (_hE : 0 ≤ E) :
    (2 * Real.sqrt (n : ℝ) / r) *
        (|etaKick n r Λ| * Real.sqrt (n : ℝ) * E) =
      2 * Λ * E / Real.sqrt (r : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hrootR : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrR
  have heta : 0 ≤ etaKick n r Λ := by
    unfold etaKick
    positivity
  rw [abs_of_nonneg heta]
  unfold etaKick
  field_simp [hnR.ne', hrR.ne', hrootR.ne']
  rw [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hrR.le]
  ring

set_option maxHeartbeats 1000000 in
/-- The first-kick pointwise field thresholds in TeX `lem: T A₁` fit the
displayed polylogarithmic scale.  The target is normalized in source `L²`,
`Λ = (log n)^λ`, and the displacement term uses the exact first-kick rate.
The two conclusions are respectively the unit-direction response cap and
the unit-direction quadratic matrix cap; the common event and pointwise
transport are provided by `initializationPostKickTA1PointwiseFieldBounds`.
-/
theorem eventually_postKickTA1_scheduledFieldCaps
    {R D lam : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hlam : 0 < lam)
    (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Λ := (Real.log (n : ℝ)) ^ lam
      let δ := logarithmicTailTolerance n D
      let L₁ := 100 * (D + 20) *
        (Real.log (n : ℝ) / Real.sqrt (Real.log (Real.log (n : ℝ))) +
          Λ * Real.sqrt (Real.log (Real.log (n : ℝ))))
      postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ) +
          2 * Real.sqrt ((n : ℝ) / r) *
            (|etaKick n r Λ| * Real.sqrt (n : ℝ) *
              (fullEntryGaussianTrainableThreshold n r δ + ‖target.evalL2‖ +
                Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ))))) ≤ L₁ ∧
        postKickMatrixFieldGaussianGridThreshold n r D + 1 / (n : ℝ) +
          (2 * Real.sqrt (n : ℝ) / r) *
            (|etaKick n r Λ| * Real.sqrt (n : ℝ) *
              (fullEntryGaussianTrainableThreshold n r δ + ‖target.evalL2‖ +
                Real.sqrt (2 * (D + 2) * Real.log (Real.log (n : ℝ))))) ≤
          L₁ / Real.sqrt r := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hrank := tendsto_logarithmicHiddenRank_atTop (lt_of_lt_of_le (by norm_num) hR)
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D) hD.le
  have hwidthRank := eventually_logarithmicHiddenRank_succ_le_width R
  filter_upwards [eventually_ge_atTop 2,
    hlog.eventually (eventually_ge_atTop 1),
    hloglog.eventually (eventually_ge_atTop 1),
    hrank.eventually (eventually_ge_atTop 1), hB, hwidthRank]
      with n hn hlogn hloglogn hrankn hB hwidthRank
  let r := logarithmicHiddenRank R n
  let Λ := (Real.log (n : ℝ)) ^ lam
  let δ := logarithmicTailTolerance n D
  let ell := Real.log (n : ℝ)
  let q := Real.log ell
  let a := ell / Real.sqrt q
  let b := Λ * Real.sqrt q
  let C := 100 * (D + 20)
  let cap := fullEntryGaussianTrainableThreshold n r δ + ‖target.evalL2‖ +
    Real.sqrt (2 * (D + 2) * q)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrn : 0 < r := by omega
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrn
  have hrootR : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrR
  have hwidthRank' : r ≤ n := by
    have h := hwidthRank
    omega
  have hrLeN : (r : ℝ) ≤ n := by exact_mod_cast hwidthRank'
  have hell : 1 ≤ ell := by simpa only [ell] using hlogn
  have hq : 1 ≤ q := by simpa only [q, ell] using hloglogn
  have hqNonneg : 0 ≤ q := le_trans (by norm_num) hq
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqleell : q ≤ ell := by
    dsimp only [q, ell]
    exact Real.log_le_self (by linarith)
  have hsqrtq : 1 ≤ Real.sqrt q := by
    have h := Real.sqrt_le_sqrt hq
    simpa only [Real.sqrt_one] using h
  have hsqrtqpos : 0 < Real.sqrt q := Real.sqrt_pos.2 hqpos
  have hsqrtqleell : Real.sqrt q ≤ ell := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [Real.sq_sqrt hqNonneg]
  have hapos : 0 < a := by
    dsimp [a]
    exact div_pos (by linarith) hsqrtqpos
  have haone : 1 ≤ a := by
    apply (le_div_iff₀ hsqrtqpos).2
    simpa only [one_mul] using hsqrtqleell
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hC1 : D + 17 ≤ C := by
    dsimp [C]
    nlinarith
  have hC0 : D + 18 ≤ C := by
    dsimp [C]
    nlinarith
  have hC2 : 2 * (D + 6) ≤ C := by
    dsimp [C]
    nlinarith
  have htargetNorm : ‖target.evalL2‖ = 1 :=
    RealTrigPolynomial.norm_evalL2_eq_one_of_populationNormSq_eq_one target htarget
  have hB' : fullEntryGaussianTrainableThreshold n r δ ≤ 2 := by
    simpa only [r, δ] using hB
  have hcoeff : 0 ≤ 2 * (D + 2) := by positivity
  have hcoeffSqrt : Real.sqrt (2 * (D + 2)) ≤ D + 3 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith
  have hcap : cap ≤ (D + 6) * Real.sqrt q := by
    dsimp [cap]
    rw [Real.sqrt_mul hcoeff]
    have hbase : fullEntryGaussianTrainableThreshold n r δ + 1 ≤ 3 := by
      linarith [hB']
    have hroot : Real.sqrt (2 * (D + 2)) * Real.sqrt q ≤
        (D + 3) * Real.sqrt q :=
      mul_le_mul_of_nonneg_right hcoeffSqrt (Real.sqrt_nonneg q)
    calc
      fullEntryGaussianTrainableThreshold n r δ + ‖target.evalL2‖ +
          (Real.sqrt (2 * (D + 2)) * Real.sqrt q) ≤
        3 + (D + 3) * Real.sqrt q := by
          rw [htargetNorm]
          exact add_le_add hbase hroot
      _ ≤ (D + 6) * Real.sqrt q := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ D + 3)
          (sub_nonneg.mpr hsqrtq)]
  have hTfirst : postKickFirstFieldGaussianGridThreshold n D ≤ (D + 17) * a := by
    have harg : 0 ≤ 2 * (D + 16) * ell := by positivity
    have hcoeff' : 2 * (D + 16) ≤ (D + 17) ^ 2 := by nlinarith
    have hnum : 2 * (D + 16) * ell * q ≤ (D + 17) ^ 2 * ell ^ 2 := by
      calc
        2 * (D + 16) * ell * q ≤ 2 * (D + 16) * ell * ell :=
          mul_le_mul_of_nonneg_left hqleell (by positivity)
        _ ≤ (D + 17) ^ 2 * ell ^ 2 := by
          have hcoeffEll := mul_le_mul_of_nonneg_right hcoeff' (by linarith : 0 ≤ ell)
          nlinarith [mul_le_mul_of_nonneg_right hcoeffEll (by linarith : 0 ≤ ell)]
    unfold postKickFirstFieldGaussianGridThreshold
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · dsimp [a]
      simp only [mul_pow, div_pow, Real.sq_sqrt hqNonneg]
      have hcore : 2 * (D + 16) * ell ≤ (D + 17) ^ 2 * ell ^ 2 / q :=
        (le_div_iff₀ hqpos).2 hnum
      calc
        2 * (D + 16) * ell ≤ (D + 17) ^ 2 * ell ^ 2 / q := hcore
        _ = (D + 17) ^ 2 * (ell ^ 2 / q) := by ring
  have hTmatrix : postKickMatrixFieldGaussianGridThreshold n r D ≤
      (D + 17) * a / Real.sqrt r := by
    have harg : 0 ≤ (4 / 3 : ℝ) * (D + 16) * ell / r := by positivity
    have hcoeff' : (4 / 3 : ℝ) * (D + 16) ≤ (D + 17) ^ 2 := by nlinarith
    have hnum : (4 / 3 : ℝ) * (D + 16) * ell * q ≤
        (D + 17) ^ 2 * ell ^ 2 := by
      calc
        _ ≤ (4 / 3 : ℝ) * (D + 16) * ell * ell :=
          mul_le_mul_of_nonneg_left hqleell (by positivity)
        _ ≤ (D + 17) ^ 2 * ell ^ 2 := by
          have hcoeffEll := mul_le_mul_of_nonneg_right hcoeff' (by linarith : 0 ≤ ell)
          nlinarith [mul_le_mul_of_nonneg_right hcoeffEll (by linarith : 0 ≤ ell)]
    have hcore : (4 / 3 : ℝ) * (D + 16) * ell ≤
        (D + 17) ^ 2 * ell ^ 2 / q :=
      (le_div_iff₀ hqpos).2 hnum
    unfold postKickMatrixFieldGaussianGridThreshold
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · dsimp [a]
      simp only [mul_pow, div_pow, Real.sq_sqrt hqNonneg, Real.sq_sqrt hrR.le]
      have hdiv := div_le_div_of_nonneg_right hcore hrR.le
      field_simp [hqpos.ne', hrR.ne'] at hdiv ⊢
      nlinarith [hdiv]
  have hsmallInv : (1 : ℝ) / n ≤ a := by
    calc
      (1 : ℝ) / n ≤ 1 := by
        apply (div_le_iff₀ hnR).2
        nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
      _ ≤ a := haone
  have hsmallInvMatrix : (1 : ℝ) / n ≤ a / Real.sqrt r := by
    have hsqrtRleN : Real.sqrt (r : ℝ) ≤ n := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · exact le_of_lt hnR
      · nlinarith [hrLeN, (show (2 : ℝ) ≤ n by exact_mod_cast hn),
          sq_nonneg ((n : ℝ) - 1)]
    apply (le_div_iff₀ hrootR).2
    have hmul : Real.sqrt (r : ℝ) / n ≤ a := by
      calc
        Real.sqrt (r : ℝ) / n ≤ 1 := by
          exact (div_le_one₀ hnR).2 hsqrtRleN
        _ ≤ a := haone
    calc
      (1 : ℝ) / n * Real.sqrt (r : ℝ) = Real.sqrt (r : ℝ) / n := by ring
      _ ≤ a := hmul
  have hΛ : 0 ≤ Λ := by
    have hΛge1 : 1 ≤ Λ := by
      dsimp [Λ]
      exact Real.one_le_rpow (by linarith : 1 ≤ ell) hlam.le
    exact le_trans (by norm_num) hΛge1
  have hcapNonneg : 0 ≤ cap := by
    dsimp [cap]
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (Real.sqrt_nonneg _)
  have hnNat : 0 < n := by omega
  have hkick1 := postKickTA1_responseKickScale hnNat hrn hΛ hcapNonneg
  have hkick2 := postKickTA1_matrixKickScale hnNat hrn hΛ hcapNonneg
  have hresponseMove :
      2 * Real.sqrt ((n : ℝ) / r) *
          (|etaKick n r Λ| * Real.sqrt (n : ℝ) * cap) ≤ 2 * (D + 6) * b := by
    rw [hkick1]
    dsimp [b, Λ]
    calc
      2 * (Real.log (n : ℝ)) ^ lam * cap ≤
          2 * (Real.log (n : ℝ)) ^ lam * ((D + 6) * Real.sqrt q) := by
            exact mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = 2 * (D + 6) * ((Real.log (n : ℝ)) ^ lam * Real.sqrt q) := by ring
  have hmatrixMove :
      (2 * Real.sqrt (n : ℝ) / r) *
          (|etaKick n r Λ| * Real.sqrt (n : ℝ) * cap) ≤
        2 * (D + 6) * b / Real.sqrt r := by
    rw [hkick2]
    dsimp [b, Λ]
    exact div_le_div_of_nonneg_right
      (by
        calc
          2 * (Real.log (n : ℝ)) ^ lam * cap ≤
              2 * (Real.log (n : ℝ)) ^ lam * ((D + 6) * Real.sqrt q) :=
                mul_le_mul_of_nonneg_left hcap (by positivity)
          _ = 2 * (D + 6) * ((Real.log (n : ℝ)) ^ lam * Real.sqrt q) := by ring)
      (Real.sqrt_nonneg _)
  have hfirst :
      postKickFirstFieldGaussianGridThreshold n D + 1 / (n : ℝ) +
          2 * Real.sqrt ((n : ℝ) / r) *
            (|etaKick n r Λ| * Real.sqrt (n : ℝ) * cap) ≤ C * (a + b) := by
    calc
      _ ≤ (D + 17) * a + a + 2 * (D + 6) * b := by
        exact add_le_add (add_le_add hTfirst hsmallInv) hresponseMove
      _ ≤ C * (a + b) := by
        have ha : 0 ≤ a := le_of_lt hapos
        have hb : 0 ≤ b := by positivity
        have hA : (D + 18) * a ≤ C * a :=
          mul_le_mul_of_nonneg_right hC0 ha
        have hB : 2 * (D + 6) * b ≤ C * b :=
          mul_le_mul_of_nonneg_right hC2 hb
        calc
          (D + 17) * a + a + 2 * (D + 6) * b =
              (D + 18) * a + 2 * (D + 6) * b := by ring
          _ ≤ C * a + C * b := add_le_add hA hB
          _ = C * (a + b) := by ring
  have hmatrix :
      postKickMatrixFieldGaussianGridThreshold n r D + 1 / (n : ℝ) +
          (2 * Real.sqrt (n : ℝ) / r) *
            (|etaKick n r Λ| * Real.sqrt (n : ℝ) * cap) ≤
        C * (a + b) / Real.sqrt r := by
    calc
      _ ≤ (D + 17) * a / Real.sqrt r + a / Real.sqrt r +
          2 * (D + 6) * b / Real.sqrt r := by
        exact add_le_add (add_le_add hTmatrix hsmallInvMatrix) hmatrixMove
      _ = ((D + 17) * a + a + 2 * (D + 6) * b) / Real.sqrt r := by ring
      _ ≤ C * (a + b) / Real.sqrt r := by
        apply div_le_div_of_nonneg_right _ hrootR.le
        have ha : 0 ≤ a := le_of_lt hapos
        have hb : 0 ≤ b := by positivity
        have hA : (D + 18) * a ≤ C * a :=
          mul_le_mul_of_nonneg_right hC0 ha
        have hB : 2 * (D + 6) * b ≤ C * b :=
          mul_le_mul_of_nonneg_right hC2 hb
        calc
          (D + 17) * a + a + 2 * (D + 6) * b =
              (D + 18) * a + 2 * (D + 6) * b := by ring
          _ ≤ C * a + C * b := add_le_add hA hB
          _ = C * (a + b) := by ring
  simpa only [r, Λ, δ, ell, q, a, b, C, cap] using ⟨hfirst, hmatrix⟩

private def postKickTA1ResponseField {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (B A : Fin n → ℝ)
    (theta : ℝ → Fin r → ℝ) (x : ℝ) (i : Fin r) : ℝ :=
  ∑ k, A k * Real.cos (B k + ∑ j, W k j * theta x j) * W k i

private theorem postKickTA1ResponseProjection_eq_dot
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B A : Fin n → ℝ)
    (theta : ℝ → Fin r → ℝ) (x : ℝ) (u : Fin r → ℝ) :
    postKickAnchoredResponseProjection W B (theta x) u A =
      ∑ i, u i * postKickTA1ResponseField W B A theta x i := by
  unfold postKickAnchoredResponseProjection postKickTA1ResponseField
  calc
    _ = ∑ k, (∑ i, u i * W k i) *
          (Real.cos (B k + ∑ i, W k i * theta x i) * A k) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = ∑ k, ∑ i, (u i * W k i) *
          (Real.cos (B k + ∑ j, W k j * theta x j) * A k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
    _ = ∑ i, u i * ∑ k,
          A k * Real.cos (B k + ∑ j, W k j * theta x j) * W k i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring

private theorem postKickTA1_sum_sq_le_of_unit_dot
    {r : ℕ} (v : Fin r → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hproj : ∀ u : Fin r → ℝ, (∑ i, u i ^ 2) = 1 →
      |∑ i, u i * v i| ≤ L) :
    (∑ i, v i ^ 2) ≤ L ^ 2 := by
  let S : ℝ := ∑ i, v i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hzero : S = 0
  · simpa [S, hzero] using (sq_nonneg L)
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    let s := Real.sqrt S
    have hs : 0 < s := Real.sqrt_pos.2 hSpos
    let u : Fin r → ℝ := fun i ↦ v i / s
    have hu : (∑ i, u i ^ 2) = 1 := by
      dsimp [u]
      calc
        (∑ i, (v i / s) ^ 2) = (∑ i, v i ^ 2) / s ^ 2 := by
          simp_rw [div_pow]
          rw [← Finset.sum_div]
        _ = S / s ^ 2 := by rfl
        _ = 1 := by
          dsimp [s]
          rw [Real.sq_sqrt hS, div_self hzero]
    have hdot : (∑ i, u i * v i) = s := by
      dsimp [u]
      calc
        (∑ i, v i / s * v i) = ∑ i, v i ^ 2 / s := by
          apply Finset.sum_congr rfl
          intro i _
          field_simp [hs.ne']
        _ = (∑ i, v i ^ 2) / s := by
          exact (Finset.sum_div Finset.univ (fun i ↦ v i ^ 2) s).symm
        _ = S / s := by rfl
        _ = s := by
          have hsSq : s ^ 2 = S := by
            dsimp [s]
            exact Real.sq_sqrt hS
          rw [← hsSq]
          field_simp [hs.ne']
    have hbound := hproj u hu
    have hsle : s ≤ L := by
      have habs : |s| ≤ L := by simpa only [hdot] using hbound
      simpa only [abs_of_nonneg hs.le] using habs
    have hsquared := (sq_le_sq₀ hs.le hL).mpr hsle
    change S ≤ L ^ 2
    simpa only [s, Real.sq_sqrt hS] using hsquared

private theorem postKickTA1_responseL2_le_of_pointwiseProjections
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B A : Fin n → ℝ)
    (theta : ℝ → Fin r → ℝ) (htheta : Continuous theta)
    (L : ℝ) (hL : 0 ≤ L)
    (hprojection : ∀ x (u : Fin r → ℝ), (∑ i, u i ^ 2) = 1 →
      |postKickAnchoredResponseProjection W B (theta x) u A| ≤ L) :
    Real.sqrt (∫ x, ∑ i, (postKickTA1ResponseField W B A theta x i) ^ 2
      ∂normalizedIntervalMeasure) ≤ L := by
  let f : Fin r → ℝ → ℝ := fun i x ↦ postKickTA1ResponseField W B A theta x i
  have hthetaCoord (i : Fin r) : Continuous (fun x ↦ theta x i) :=
    (continuous_apply i).comp htheta
  have hcontinuous (i : Fin r) : Continuous (f i) := by
    change Continuous (fun x ↦ postKickTA1ResponseField W B A theta x i)
    unfold postKickTA1ResponseField
    apply continuous_finsetSum
    intro k _
    exact (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.add (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (hthetaCoord j))))).mul continuous_const
  have hintegrable (i : Fin r) : Integrable (fun x ↦ (f i x) ^ 2)
      normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact (hcontinuous i).pow 2 |>.integrableOn_Icc |>.smul_measure (by norm_num)
  have hsumIntegrable : Integrable (fun x ↦ ∑ i, (f i x) ^ 2)
      normalizedIntervalMeasure :=
    integrable_finsetSum _ (fun i _ ↦ hintegrable i)
  have hpoint (x : ℝ) : (∑ i, (f i x) ^ 2) ≤ L ^ 2 := by
    apply postKickTA1_sum_sq_le_of_unit_dot (fun i ↦ f i x) hL
    intro u hu
    have h := hprojection x u hu
    rw [postKickTA1ResponseProjection_eq_dot W B A theta x u] at h
    simpa only [f] using h
  have henergy : (∫ x, ∑ i, (f i x) ^ 2 ∂normalizedIntervalMeasure) ≤ L ^ 2 := by
    calc
      (∫ x, ∑ i, (f i x) ^ 2 ∂normalizedIntervalMeasure) ≤
          ∫ _x, L ^ 2 ∂normalizedIntervalMeasure := by
        apply integral_mono hsumIntegrable (integrable_const _)
        exact hpoint
      _ = L ^ 2 := by
        rw [integral_const]
        rw [show normalizedIntervalMeasure.real Set.univ = 1 by
          change (normalizedIntervalMeasure Set.univ).toReal = 1
          rw [normalizedIntervalMeasure_univ]
          norm_num]
        ring
  have henergyNonneg :
      0 ≤ ∫ x, ∑ i, (f i x) ^ 2 ∂normalizedIntervalMeasure :=
    integral_nonneg (fun x ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  apply Real.sqrt_le_iff.mpr
  exact ⟨hL, by simpa only [Real.sq_sqrt henergyNonneg] using henergy⟩

set_option maxHeartbeats 1000000 in
/-- The event and the scheduled pointwise field caps in TeX `lem: T A₁` are
now assembled at the manuscript rank and step schedules.  This is uniform on
the full hidden-site ball and all unit directions, so it is valid for a curve
chosen after initialization.  The remaining conversion to the paper's
curve-class `L²` notation is an integration/encoding step, not a stochastic
input.
-/
theorem eventually_initializationPostKickTA1_event_and_uniform_pointwise_fields
    {R D lam : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hlam : 0 < lam)
    (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
  ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Λ := (Real.log (n : ℝ)) ^ lam
      let δ := logarithmicTailTolerance n D
      let L₁ := 100 * (D + 20) *
        (Real.log (n : ℝ) / Real.sqrt (Real.log (Real.log (n : ℝ))) +
          Λ * Real.sqrt (Real.log (Real.log (n : ℝ))))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickTA1InputGoodEvent R D target n)ᶜ ≤ 16 * δ ∧
      ∀ (sample : InitializationCoordinate n r → ℝ),
        sample ∈ initializationPostKickTA1InputGoodEvent R D target n →
        ∀ (z u : Fin r → ℝ),
          (∑ i, z i ^ 2) ≤ (2 * (n : ℝ) ^ 5) ^ 2 →
          (∑ i, u i ^ 2) = 1 →
          |postKickAnchoredResponseProjection
              (decodeInitialization sample).1.outerWeight
              (decodeInitialization sample).1.outerBias z u
              (simultaneousStep (decodeInitialization sample).2
                (populationGradient (decodeInitialization sample).1
                  (decodeInitialization sample).2 target.eval)
                (etaKick n r Λ)).outputAmplitude| ≤ L₁ ∧
          |postKickAnchoredMatrixFieldQuadratic
              (decodeInitialization sample).1.outerWeight
              (decodeInitialization sample).1.outerBias z u
              (simultaneousStep (decodeInitialization sample).2
                (populationGradient (decodeInitialization sample).1
                  (decodeInitialization sample).2 target.eval)
                (etaKick n r Λ)).outputAmplitude| ≤ L₁ / Real.sqrt r := by
  have hprob := eventually_initializationPostKickTA1InputGoodEvent_failure_le
    (target := target) hR hD
  have hcaps := eventually_postKickTA1_scheduledFieldCaps hR hD hlam target htarget
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (lt_of_lt_of_le (by norm_num) hR)).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 2, hprob, hcaps, hrank]
    with n hn hprob hcaps hrankn
  let r := logarithmicHiddenRank R n
  let Λ := (Real.log (n : ℝ)) ^ lam
  let δ := logarithmicTailTolerance n D
  have hr : 0 < r := by omega
  have hn0 : n ≠ 0 := by omega
  have hprob' :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostKickTA1InputGoodEvent R D target n)ᶜ ≤ 16 * δ := by
    simpa only [r, δ] using hprob
  rcases hcaps with ⟨hfirst, hmatrix⟩
  refine ⟨hprob', ?_⟩
  intro sample hgood z u hz hu
  have hpoint := initializationPostKickTA1PointwiseFieldBounds
    (n := n) (R := R) (D := D) (expansion := Λ) hn0 hr sample target hgood z u hz hu
  constructor
  · have hcalibrated := hpoint.1.trans hfirst
    simpa only [r, Λ] using hcalibrated
  · have hcalibrated := hpoint.2.trans hmatrix
    simpa only [r, Λ] using hcalibrated

#print axioms eventually_postKickTA1_scheduledFieldCaps
#print axioms eventually_initializationPostKickTA1_event_and_uniform_pointwise_fields

set_option maxHeartbeats 1000000 in
/-- The pointwise event in `lem: T A₁` gives the actual source-`L²`
response bound for every continuous hidden curve whose image lies in the
manuscript ball.  In particular, every curve in `𝔠_an(4)` is covered by its
usual deterministic ball inclusion.  The integral is the squared Euclidean
vector `L²` norm, written coordinatewise to keep the finite-dimensional
bundle explicit.
-/
theorem eventually_initializationPostKickTA1_curveResponseL2
    {R D lam : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hlam : 0 < lam)
    (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Λ := (Real.log (n : ℝ)) ^ lam
      let L₁ := 100 * (D + 20) *
        (Real.log (n : ℝ) / Real.sqrt (Real.log (Real.log (n : ℝ))) +
          Λ * Real.sqrt (Real.log (Real.log (n : ℝ))))
      ∀ (sample : InitializationCoordinate n r → ℝ),
        sample ∈ initializationPostKickTA1InputGoodEvent R D target n →
        ∀ (theta : ℝ → Fin r → ℝ), Continuous theta →
          (∀ x, (∑ i, theta x i ^ 2) ≤ (2 * (n : ℝ) ^ 5) ^ 2) →
          Real.sqrt (∫ x, ∑ i,
            (postKickTA1ResponseField (decodeInitialization sample).1.outerWeight
              (decodeInitialization sample).1.outerBias
              (simultaneousStep (decodeInitialization sample).2
                (populationGradient (decodeInitialization sample).1
                  (decodeInitialization sample).2 target.eval)
                (etaKick n r Λ)).outputAmplitude theta x i) ^ 2
            ∂normalizedIntervalMeasure) ≤ L₁ := by
  have hfields := eventually_initializationPostKickTA1_event_and_uniform_pointwise_fields
    hR hD hlam target htarget
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [hfields, hlog.eventually (eventually_ge_atTop 1),
    hloglog.eventually (eventually_ge_atTop 1)] with n hfields hlogn hloglogn
  dsimp only
  let r := logarithmicHiddenRank R n
  let Λ := (Real.log (n : ℝ)) ^ lam
  let L₁ := 100 * (D + 20) *
    (Real.log (n : ℝ) / Real.sqrt (Real.log (Real.log (n : ℝ))) +
      Λ * Real.sqrt (Real.log (Real.log (n : ℝ))))
  -- The event statement also carries the schedule in nested `let`s; zeta-reduce
  -- it so the following introductions are actual sample/curve binders.
  dsimp only at hfields
  rcases hfields with ⟨_, hfields⟩
  intro sample hgood theta htheta hsite
  have hL₁ : 0 ≤ L₁ := by
    dsimp [L₁]
    positivity
  have hprojection : ∀ x (u : Fin r → ℝ), (∑ i, u i ^ 2) = 1 →
      |postKickAnchoredResponseProjection
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias (theta x) u
        (simultaneousStep (decodeInitialization sample).2
          (populationGradient (decodeInitialization sample).1
            (decodeInitialization sample).2 target.eval)
          (etaKick n r Λ)).outputAmplitude| ≤ L₁ := by
    intro x u hu
    exact (hfields sample hgood (theta x) u (hsite x) hu).1
  have hL2 := postKickTA1_responseL2_le_of_pointwiseProjections
    (decodeInitialization sample).1.outerWeight
    (decodeInitialization sample).1.outerBias
    (simultaneousStep (decodeInitialization sample).2
      (populationGradient (decodeInitialization sample).1
        (decodeInitialization sample).2 target.eval)
      (etaKick n r Λ)).outputAmplitude
    theta htheta L₁ hL₁ hprojection
  simpa only [r, Λ, L₁] using hL2

#print axioms eventually_initializationPostKickTA1_curveResponseL2

end

end MMNNTrain
