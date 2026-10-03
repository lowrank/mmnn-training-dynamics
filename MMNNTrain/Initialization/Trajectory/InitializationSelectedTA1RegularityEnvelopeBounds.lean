import MMNNTrain.Initialization.Trajectory.InitializationTA1SpatialEnvelopeSchedule
import MMNNTrain.Dynamics.Schedules.ExponentLedger
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
## Mathematical correspondence

Role: Selected regularity-envelope adapter.
Mathematical content: Scheduled field caps imply the selected Jacobian and network-Hessian envelope
bounds.
Lean entry: `eventually_selectedTA1_regularities_of_field_caps`.
Manuscript references (secondary): `prop: regularity ball`, `lem: final scalar check`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Selected-schedule stopped-ball regularity envelopes

This module turns the already established scheduled first- and second-field
caps into the sharp-row Jacobian and network-Hessian bounds used by the final
scalar check.  It keeps the energy interval uniform and reuses the existing
kernel-motion schedule to control the stopped-radius displacement.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

set_option maxHeartbeats 4000000 in
/-- On the selected TA1 schedule, the sharp-row Jacobian is
`O(sqrt(n) (log n)^Kanc sqrt(log log n))`, while the network Hessian is
`O(n)`.  The loss-directional envelope then has the exact polylogarithmic
scale required by the final scalar test.  The target normalization and the
scheduled TA1 field event are the only analytic inputs used here; the
statement is uniform over the full stopped-energy interval. -/
theorem eventually_selectedTA1_regularities_of_field_caps
    (target : RealTrigPolynomial)
    {zeta Keff Ktgt Ksh deltaExp Dfield energyCap : ℝ}
    (hzeta : 0 < zeta) (hKeff : 0 ≤ Keff) (hKtgt : 0 ≤ Ktgt)
    (hKsh : 0 ≤ Ksh) (hdelta : 0 < deltaExp) (hDfield : 0 < Dfield)
    (henergyCap : 0 < energyCap)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let Q := selectedQExponent zeta Keff deltaExp
      let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
      let Kanc := selectedAnchorExponent lambda
      let R := selectedRankExponent Kanc Q lambda zeta deltaExp
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let h := Real.log ell
      let epsilon := logarithmicTailTolerance n zeta
      let mu := ell ^ (-(Q + lambda))
      ∀ E, epsilon ≤ E → E ≤ energyCap →
        let rho := paperStoppedRadius E epsilon ((n : ℝ) * mu)
        let J := scheduledTA1JacobianEnvelope target n r Dfield
          (etaKick n r (ell ^ lambda)) rho
        let Hf := scheduledTA1NetworkHessianEnvelope target n r Dfield
          (etaKick n r (ell ^ lambda)) rho
        let HL := populationLossDirectionalRegularityBound E J Hf
        0 ≤ J ∧
        J ≤ 1000 * (Dfield + 20) * Real.sqrt (n : ℝ) *
          ell ^ Kanc * Real.sqrt h ∧
        0 ≤ Hf ∧ Hf ≤ 8 * (n : ℝ) ∧
        0 ≤ HL ∧
        HL ≤ (1000000 * (Dfield + 20) ^ 2 + 16 * Real.sqrt energyCap) *
          (n : ℝ) * ell ^ (2 * Kanc) * h := by
  have hQ : 0 < selectedQExponent zeta Keff deltaExp :=
    selectedQExponent_pos hzeta.le hKeff hdelta
  have hlam : 0 < selectedLambdaExponent zeta Ktgt Ksh deltaExp :=
    selectedLambdaExponent_pos hzeta.le hKtgt hKsh hdelta
  have hKanc : 1 ≤ selectedAnchorExponent
      (selectedLambdaExponent zeta Ktgt Ksh deltaExp) := le_max_left _ _
  have hR : 2 ≤ selectedRankExponent
      (selectedAnchorExponent (selectedLambdaExponent zeta Ktgt Ksh deltaExp))
      (selectedQExponent zeta Keff deltaExp)
      (selectedLambdaExponent zeta Ktgt Ksh deltaExp) zeta deltaExp := by
    simp only [selectedRankExponent]
    have hQnonneg : 0 ≤ selectedQExponent zeta Keff deltaExp := hQ.le
    have hlamnonneg : 0 ≤ selectedLambdaExponent zeta Ktgt Ksh deltaExp := hlam.le
    nlinarith [hzeta.le, hdelta.le, hKanc, hQnonneg, hlamnonneg]
  have hRgap : 2 * selectedAnchorExponent
      (selectedLambdaExponent zeta Ktgt Ksh deltaExp) + 2 ≤
        selectedRankExponent
          (selectedAnchorExponent (selectedLambdaExponent zeta Ktgt Ksh deltaExp))
          (selectedQExponent zeta Keff deltaExp)
          (selectedLambdaExponent zeta Ktgt Ksh deltaExp) zeta deltaExp := by
    simp only [selectedRankExponent]
    have hQnonneg : 0 ≤ selectedQExponent zeta Keff deltaExp := hQ.le
    have hlamnonneg : 0 ≤ selectedLambdaExponent zeta Ktgt Ksh deltaExp := hlam.le
    nlinarith [hzeta.le, hdelta.le, hKanc, hQnonneg, hlamnonneg]
  have hfield := eventually_postKickTA1_scheduledFieldCaps
    hR hDfield hlam target htarget
  have hmotion := eventually_selectedTA1KernelMotionEnvelope_fits_decayTolerance
    target hzeta hKeff hKtgt hKsh hdelta hDfield henergyCap htarget
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  let Cfield := 200 * (Dfield + 20)
  have hCfield : 0 < Cfield := by dsimp [Cfield]; linarith
  have hCfieldSqEventually : ∀ᶠ n : ℕ in atTop,
      Cfield ^ 2 ≤ Real.log (n : ℝ) := by
    exact hlog.eventually (eventually_ge_atTop (Cfield ^ 2))
  have hloglogEventually : ∀ᶠ n : ℕ in atTop,
      Real.exp 1 ≤ Real.log (Real.log (n : ℝ)) := by
    exact hloglog.eventually (eventually_ge_atTop (Real.exp 1))
  have hlogLower : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop 2)
  filter_upwards [hfield, hmotion, hCfieldSqEventually,
      hlogLower,
      hloglogEventually, eventually_ge_atTop (40 : ℕ)]
      with n hfield hmotion hCfieldSq hlogn hloglogLarge hn
  dsimp only
  let Q := selectedQExponent zeta Keff deltaExp
  let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
  let Kanc := selectedAnchorExponent lambda
  let R := selectedRankExponent Kanc Q lambda zeta deltaExp
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let h := Real.log ell
  let epsilon := logarithmicTailTolerance n zeta
  let mu := ell ^ (-(Q + lambda))
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnOne : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hell : 1 ≤ ell := by dsimp [ell]; linarith
  have hellpos : 0 < ell := lt_of_lt_of_le zero_lt_one hell
  have hh : 1 ≤ h := by
    dsimp [h, ell]
    exact (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hloglogLarge
  have hh0 : 0 ≤ h := le_trans (by norm_num) hh
  have hhpos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hrankLower : ell ^ R ≤ (r : ℝ) := by
    dsimp [r, logarithmicHiddenRank]
    exact Nat.le_ceil _
  have hrankPos : 0 < (r : ℝ) := by
    have hpowPos : 0 < ell ^ R := Real.rpow_pos_of_pos hellpos R
    linarith
  have hrankNatPos : 0 < r := by exact_mod_cast hrankPos
  have hKancDef : Kanc = max 1 lambda := by rfl
  have hKancOne : 1 ≤ Kanc := by rw [hKancDef]; exact le_max_left _ _
  have hlamK : lambda ≤ Kanc := by rw [hKancDef]; exact le_max_right _ _
  have hpowLambda : ell ^ lambda ≤ ell ^ Kanc :=
    Real.rpow_le_rpow_of_exponent_le hell hlamK
  have hsqrtHOne : 1 ≤ Real.sqrt h := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hh
  have hsqrtHNonneg : 0 ≤ Real.sqrt h := Real.sqrt_nonneg _
  have hsqrtHle : Real.sqrt h ≤ h := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hh0]
  have hL₁ :
      100 * (Dfield + 20) *
        (ell / Real.sqrt h + ell ^ lambda * Real.sqrt h) ≤
          200 * (Dfield + 20) * ell ^ Kanc * Real.sqrt h := by
    have hterm₁ : ell / Real.sqrt h ≤ ell ^ Kanc * Real.sqrt h := by
      have hdiv : ell / Real.sqrt h ≤ ell := by
        apply (div_le_iff₀ (Real.sqrt_pos.2 hhpos)).2
        nlinarith [Real.sq_sqrt hh0]
      have hellK : ell ≤ ell ^ Kanc := by
        calc
          ell = ell ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ell ^ Kanc := Real.rpow_le_rpow_of_exponent_le hell hKancOne
      calc
        _ ≤ ell := hdiv
        _ ≤ ell ^ Kanc := hellK
        _ ≤ ell ^ Kanc * Real.sqrt h := by
          nlinarith [mul_nonneg (Real.rpow_nonneg hellpos.le Kanc)
            (sub_nonneg.mpr hsqrtHOne)]
    have hterm₂ : ell ^ lambda * Real.sqrt h ≤ ell ^ Kanc * Real.sqrt h :=
      mul_le_mul_of_nonneg_right hpowLambda hsqrtHNonneg
    have hsum :
        ell / Real.sqrt h + ell ^ lambda * Real.sqrt h ≤
          2 * ell ^ Kanc * Real.sqrt h := by linarith
    calc
      _ ≤ 100 * (Dfield + 20) * (2 * ell ^ Kanc * Real.sqrt h) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 200 * (Dfield + 20) * ell ^ Kanc * Real.sqrt h := by ring
  have hL₁lower : 1 ≤ 100 * (Dfield + 20) *
      (ell / Real.sqrt h + ell ^ lambda * Real.sqrt h) := by
    have hpowOne : 1 ≤ ell ^ lambda := Real.one_le_rpow hell hlam.le
    have hterm : 1 ≤ ell ^ lambda * Real.sqrt h := by
      calc
        1 ≤ ell ^ lambda := hpowOne
        _ ≤ ell ^ lambda * Real.sqrt h := by
          nlinarith [mul_nonneg (Real.rpow_nonneg hellpos.le lambda)
            (sub_nonneg.mpr hsqrtHOne)]
    have hcoef : 1 ≤ 100 * (Dfield + 20) := by linarith
    have hsum : 1 ≤ ell / Real.sqrt h + ell ^ lambda * Real.sqrt h := by
      have hnonneg : 0 ≤ ell / Real.sqrt h := by positivity
      linarith
    calc
      1 = 1 * 1 := by ring
      _ ≤ 100 * (Dfield + 20) *
          (ell / Real.sqrt h + ell ^ lambda * Real.sqrt h) :=
        mul_le_mul hcoef hsum (by norm_num) (by linarith)
  have hL₁sqRank :
      (100 * (Dfield + 20) *
        (ell / Real.sqrt h + ell ^ lambda * Real.sqrt h)) ^ 2 ≤ (r : ℝ) := by
    have hL₁sq :
      (100 * (Dfield + 20) *
        (ell / Real.sqrt h + ell ^ lambda * Real.sqrt h)) ^ 2 ≤
            Cfield ^ 2 * ell ^ (2 * Kanc) * h := by
      have hboundNonneg : 0 ≤ 200 * (Dfield + 20) * ell ^ Kanc * Real.sqrt h :=
        by positivity
      have hpowSq : (ell ^ Kanc) ^ 2 = ell ^ (2 * Kanc) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hellpos.le]
        congr 1
        ring
      have hRhsSq :
          (200 * (Dfield + 20) * ell ^ Kanc * Real.sqrt h) ^ 2 =
            Cfield ^ 2 * ell ^ (2 * Kanc) * h := by
        calc
          _ = (200 * (Dfield + 20)) ^ 2 * (ell ^ Kanc) ^ 2 *
              (Real.sqrt h) ^ 2 := by ring
          _ = Cfield ^ 2 * ell ^ (2 * Kanc) * h := by
            rw [hpowSq, Real.sq_sqrt hh0]
      exact ((sq_le_sq₀ (by positivity) hboundNonneg).2 hL₁).trans_eq hRhsSq
    have hCtoell : Cfield ^ 2 * h ≤ ell ^ 2 := by
      have hhle : h ≤ ell := Real.log_le_self (by linarith : 0 ≤ ell)
      calc
        _ ≤ ell * ell := mul_le_mul hCfieldSq hhle (by positivity) (by linarith)
        _ = ell ^ 2 := by ring
    have hpowProduct : ell ^ (2 * Kanc) * ell ^ 2 = ell ^ (2 * Kanc + 2) := by
      simpa only [Real.rpow_two, pow_two] using
        (Real.rpow_add hellpos (2 * Kanc) (2 : ℝ)).symm
    have hExponent : 2 * Kanc + 2 ≤ R := by
      dsimp [R]
      simp only [selectedRankExponent]
      linarith [hKanc, hQ, hlam, hzeta, hdelta]
    calc
      _ ≤ Cfield ^ 2 * (ell ^ (2 * Kanc) * h) := by
        simpa only [mul_assoc] using hL₁sq
      _ ≤ ell ^ (2 * Kanc) * ell ^ 2 := by
        calc
          _ = ell ^ (2 * Kanc) * (Cfield ^ 2 * h) := by ring
          _ ≤ ell ^ (2 * Kanc) * ell ^ 2 :=
            mul_le_mul_of_nonneg_left hCtoell (Real.rpow_nonneg hellpos.le _)
      _ = ell ^ (2 * Kanc + 2) := hpowProduct
      _ ≤ ell ^ R := Real.rpow_le_rpow_of_exponent_le hell hExponent
      _ ≤ (r : ℝ) := hrankLower
  have hL₁leSqrtRank :
      100 * (Dfield + 20) *
        (ell / Real.sqrt h + ell ^ lambda * Real.sqrt h) ≤ Real.sqrt (r : ℝ) :=
    Real.le_sqrt_of_sq_le hL₁sqRank
  have hL₁overSqrtRank :
      (100 * (Dfield + 20) *
        (ell / Real.sqrt h + ell ^ lambda * Real.sqrt h)) / Real.sqrt (r : ℝ) ≤ 1 := by
    exact (div_le_one (Real.sqrt_pos.2 hrankPos)).2 hL₁leSqrtRank
  have hQlambda : 0 < Q + lambda := by dsimp [Q, lambda]; linarith
  have hmuLeOne : mu ≤ 1 := by
    dsimp [mu]
    exact Real.rpow_le_one_of_one_le_of_nonpos hell (by linarith [hQlambda])
  intro E hE hEcap
  let rho := paperStoppedRadius E epsilon ((n : ℝ) * mu)
  let eta := etaKick n r (ell ^ lambda)
  let centerEnergy := scheduledTA1CenterAmplitudeEnergy target n r Dfield eta
  let J := scheduledTA1JacobianEnvelope target n r Dfield eta rho
  let Hf := scheduledTA1NetworkHessianEnvelope target n r Dfield eta rho
  let HL := populationLossDirectionalRegularityBound E J Hf
  let L₁ := 100 * (Dfield + 20) *
    (ell / Real.sqrt h + ell ^ lambda * Real.sqrt h)
  let kickAmplitude := |eta| * Real.sqrt (n : ℝ) *
    scheduledTA1ResidualCap target n r Dfield
  let dρ := 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * rho
  have hEpos : 0 < E := lt_of_lt_of_le
    (logarithmicTailTolerance_pos (by omega) zeta) hE
  have hE0 : 0 ≤ E := hEpos.le
  have hrhoNonneg : 0 ≤ rho := paperStoppedRadius_nonneg E epsilon ((n : ℝ) * mu)
  have hfirst :
      postKickFirstFieldGaussianGridThreshold n Dfield + 1 / (n : ℝ) +
        2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * kickAmplitude ≤ L₁ := by
    have hfields := hfield
    dsimp [r, R, Q, Kanc, ell, h, lambda, L₁, kickAmplitude, eta,
      scheduledTA1ResidualCap, logarithmicTailTolerance] at hfields ⊢
    exact hfields.1
  have hsecond :
      postKickMatrixFieldGaussianGridThreshold n r Dfield + 1 / (n : ℝ) +
        (2 * Real.sqrt (n : ℝ) / (r : ℝ)) * kickAmplitude ≤
          L₁ / Real.sqrt (r : ℝ) := by
    have hfields := hfield
    dsimp [r, R, Q, Kanc, ell, h, lambda, L₁, kickAmplitude, eta,
      scheduledTA1ResidualCap, logarithmicTailTolerance] at hfields ⊢
    exact hfields.2
  have hfieldTermsNonneg :
      0 ≤ postKickFirstFieldGaussianGridThreshold n Dfield + 1 / (n : ℝ) ∧
      0 ≤ kickAmplitude := by
    constructor
    · exact add_nonneg (postKickFirstFieldGaussianGridThreshold_nonneg n Dfield)
        (by positivity)
    · dsimp [kickAmplitude]
      have hresidual : 0 ≤ scheduledTA1ResidualCap target n r Dfield := by
        unfold scheduledTA1ResidualCap
        exact add_nonneg
          (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hresidual
  have hmatrixTermsNonneg :
      0 ≤ postKickMatrixFieldGaussianGridThreshold n r Dfield + 1 / (n : ℝ) := by
    exact add_nonneg (postKickMatrixFieldGaussianGridThreshold_nonneg n r Dfield)
      (by positivity)
  have hcenterEnergy : centerEnergy = kickAmplitude ^ 2 := by
    dsimp [centerEnergy, kickAmplitude, eta]
    rfl
  have hEnvelope := hmotion E hE hEcap
  have hEnvelopeLeOne :
      scheduledTA1KernelMotionEnvelope target n r Dfield eta rho ≤ 1 := by
    have hmin : min (mu / 8)
        (mu * Real.sqrt epsilon /
          (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon))) ≤ 1 := by
      have hmuDiv : mu / 8 ≤ 1 := by nlinarith [hmuLeOne]
      exact (min_le_left _ _).trans hmuDiv
    have hEnvelope' :
        scheduledTA1KernelMotionEnvelope target n r Dfield eta rho ≤
          min (mu / 8)
            (mu * Real.sqrt epsilon /
              (1024 * Real.sqrt (2 * E) * Real.log (2 * E / epsilon))) := by
      simpa only [r, ell, lambda, epsilon, mu, rho, eta] using hEnvelope
    exact hEnvelope'.trans hmin
  have hdρ : dρ ≤ 1 := by
    have hTmatrix : 0 ≤ postKickMatrixFieldGaussianGridThreshold n r Dfield :=
      postKickMatrixFieldGaussianGridThreshold_nonneg n r Dfield
    let Hfield := 1 / (n : ℝ)
    let rowCap := 2 * (n : ℝ) / (r : ℝ)
    let fourthCap := 2 * (n : ℝ) / (r : ℝ) ^ 2
    let amplitudeCap := 2 * rho ^ 2 + 2 * centerEnergy
    let amplitudeKickCap := Real.sqrt (fourthCap * centerEnergy)
    let Tfirst := postKickFirstFieldGaussianGridThreshold n Dfield
    let Tmatrix := postKickMatrixFieldGaussianGridThreshold n r Dfield
    let Lρ := Real.sqrt (2 * ((Tfirst + Hfield) ^ 2 + rowCap * amplitudeCap))
    let Uρ := Real.sqrt rowCap * rho +
      (Tmatrix + Hfield + amplitudeKickCap) *
        Real.sqrt (2 * ((n : ℝ) + 1) * rho ^ 2)
    have hU : 0 ≤ Uρ := by
      dsimp [Uρ, Hfield, rowCap, fourthCap, amplitudeKickCap, Tmatrix]
      exact add_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) hrhoNonneg)
        (mul_nonneg
          (add_nonneg (add_nonneg hTmatrix (by positivity)) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _))
    have hcross : 0 ≤ 4 * Uρ * (2 * Lρ + Uρ) := by positivity
    have hrest : 0 ≤ scheduledTA1KernelMotionEnvelope target n r Dfield eta rho -
        8 * dρ := by
      simpa [scheduledTA1KernelMotionEnvelope, dρ, Hfield, rowCap, fourthCap,
        amplitudeCap, amplitudeKickCap, Tfirst, Tmatrix, Lρ, Uρ] using hcross
    have hfirstPart : 8 * dρ ≤ scheduledTA1KernelMotionEnvelope target n r Dfield eta rho := by
      linarith
    linarith
  have hfirstSum :
      (postKickFirstFieldGaussianGridThreshold n Dfield + 1 / (n : ℝ)) ^ 2 +
        (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * kickAmplitude) ^ 2 ≤ L₁ ^ 2 := by
    have hfirst0 := hfieldTermsNonneg.1
    have hkick0 := hfieldTermsNonneg.2
    have hKickTerm0 : 0 ≤ 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * kickAmplitude := by
      positivity
    have hL10 : 0 ≤ L₁ := by dsimp [L₁]; positivity
    have hsumSq :
        (postKickFirstFieldGaussianGridThreshold n Dfield + 1 / (n : ℝ)) ^ 2 +
          (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * kickAmplitude) ^ 2 ≤
            (postKickFirstFieldGaussianGridThreshold n Dfield + 1 / (n : ℝ) +
              2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * kickAmplitude) ^ 2 := by
      nlinarith
    have htotalSq := (sq_le_sq₀ (by positivity) hL10).2 hfirst
    exact hsumSq.trans htotalSq
  have hkickSq :
      (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * kickAmplitude) ^ 2 =
        (4 * (n : ℝ) / (r : ℝ)) * centerEnergy := by
    have hrootSq :
        (2 * Real.sqrt ((n : ℝ) / (r : ℝ))) ^ 2 =
          4 * ((n : ℝ) / (r : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / (r : ℝ))]
      norm_num
    calc
      _ = (2 * Real.sqrt ((n : ℝ) / (r : ℝ))) ^ 2 * kickAmplitude ^ 2 := by
        rw [mul_pow]
      _ = (4 * ((n : ℝ) / (r : ℝ))) * kickAmplitude ^ 2 := by rw [hrootSq]
      _ = (4 * ((n : ℝ) / (r : ℝ))) * centerEnergy := by rw [← hcenterEnergy]
      _ = (4 * (n : ℝ) / (r : ℝ)) * centerEnergy := by ring
  have hdρSq : dρ ^ 2 = (4 * (n : ℝ) / (r : ℝ)) * rho ^ 2 := by
    dsimp [dρ]
    calc
      _ = (2 * Real.sqrt ((n : ℝ) / (r : ℝ))) ^ 2 * rho ^ 2 := by rw [mul_pow]
      _ = (4 * ((n : ℝ) / (r : ℝ))) * rho ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / (r : ℝ))]
        norm_num
      _ = (4 * (n : ℝ) / (r : ℝ)) * rho ^ 2 := by ring
  have hJnonneg : 0 ≤ J := by dsimp [J, scheduledTA1JacobianEnvelope]; positivity
  have hJbound : J ≤ 1000 * (Dfield + 20) * Real.sqrt (n : ℝ) *
      ell ^ Kanc * Real.sqrt h := by
    have hinside :
        1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((postKickFirstFieldGaussianGridThreshold n Dfield + 1 / (n : ℝ)) ^ 2 +
            (2 * (n : ℝ) / (r : ℝ) *
              (2 * rho ^ 2 + 2 * centerEnergy)))) ≤
            1 + (n : ℝ) + ((n : ℝ) + 1) * (2 * L₁ ^ 2 + 2 * dρ ^ 2) := by
      have hradSq :
          (2 * (n : ℝ) / (r : ℝ) * (2 * rho ^ 2 + 2 * centerEnergy)) =
            dρ ^ 2 +
              (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * kickAmplitude) ^ 2 := by
        rw [hdρSq, hkickSq]
        ring
      rw [hradSq]
      have hsum := hfirstSum
      have hbase :
          2 * ((postKickFirstFieldGaussianGridThreshold n Dfield + 1 / (n : ℝ)) ^ 2 +
              (dρ ^ 2 +
                (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * kickAmplitude) ^ 2)) ≤
            2 * L₁ ^ 2 + 2 * dρ ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ (n : ℝ) + 1)
      exact add_le_add_right hmul (1 + (n : ℝ))
    have hJformula : J ^ 2 =
      1 + (n : ℝ) + ((n : ℝ) + 1) *
        (2 * ((postKickFirstFieldGaussianGridThreshold n Dfield + 1 / (n : ℝ)) ^ 2 +
          (2 * (n : ℝ) / (r : ℝ) *
            (2 * rho ^ 2 + 2 * centerEnergy)))) := by
      have hcenterEnergy0 : 0 ≤ centerEnergy := by rw [hcenterEnergy]; positivity
      have hradNonneg : 0 ≤ 1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((postKickFirstFieldGaussianGridThreshold n Dfield + 1 / (n : ℝ)) ^ 2 +
            (2 * (n : ℝ) / (r : ℝ) *
              (2 * rho ^ 2 + 2 * centerEnergy)))) := by positivity
      dsimp [J, scheduledTA1JacobianEnvelope]
      rw [Real.sq_sqrt hradNonneg]
    have hdρL : dρ ≤ L₁ := by
      have hL10 : 1 ≤ L₁ := hL₁lower
      exact le_trans hdρ (by linarith)
    have hL1pos : 0 ≤ L₁ := by linarith [hL₁lower]
    have hdρpos : 0 ≤ dρ := by dsimp [dρ]; positivity
    have hrough : J ^ 2 ≤ 10 * (n : ℝ) * L₁ ^ 2 := by
      rw [hJformula]
      have hnlarge' : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hLsqOne : 1 ≤ L₁ ^ 2 :=
        by simpa using (sq_le_sq₀ (by norm_num) hL1pos).2 hL₁lower
      have hdSqOne : dρ ^ 2 ≤ 1 :=
        by simpa using (sq_le_sq₀ hdρpos (by norm_num)).2 hdρ
      have hlargeBound :
          1 + (n : ℝ) + ((n : ℝ) + 1) * (2 * L₁ ^ 2 + 2 * dρ ^ 2) ≤
            10 * (n : ℝ) * L₁ ^ 2 := by
        have hcoeff : 2 * L₁ ^ 2 + 2 * dρ ^ 2 ≤ 4 * L₁ ^ 2 := by
          linarith
        have hscaled := mul_le_mul_of_nonneg_left hcoeff
          (by positivity : 0 ≤ (n : ℝ) + 1)
        have hplus : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
        have hscaled' := mul_le_mul_of_nonneg_right hplus
          (by positivity : 0 ≤ 4 * L₁ ^ 2)
        have hbase : 1 + (n : ℝ) ≤ 2 * (n : ℝ) * L₁ ^ 2 := by
          calc
            1 + (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
            _ = 2 * (n : ℝ) * 1 := by ring
            _ ≤ 2 * (n : ℝ) * L₁ ^ 2 :=
              mul_le_mul_of_nonneg_left hLsqOne (by positivity)
        calc
          _ ≤ 1 + (n : ℝ) + ((n : ℝ) + 1) * (4 * L₁ ^ 2) :=
            add_le_add_right hscaled (1 + (n : ℝ))
          _ ≤ 2 * (n : ℝ) * L₁ ^ 2 + 2 * (n : ℝ) * (4 * L₁ ^ 2) :=
            add_le_add hbase hscaled'
          _ = 10 * (n : ℝ) * L₁ ^ 2 := by ring
      exact le_trans hinside hlargeBound
    have hradBound :
        1 + (n : ℝ) + ((n : ℝ) + 1) *
          (2 * ((postKickFirstFieldGaussianGridThreshold n Dfield + 1 / (n : ℝ)) ^ 2 +
            (2 * (n : ℝ) / (r : ℝ) *
              (2 * rho ^ 2 + 2 * centerEnergy)))) ≤ 10 * (n : ℝ) * L₁ ^ 2 := by
      rw [← hJformula]
      exact hrough
    have hJrough : J ≤ 4 * Real.sqrt (n : ℝ) * L₁ := by
      dsimp [J, scheduledTA1JacobianEnvelope]
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · have hsq : (4 * Real.sqrt (n : ℝ) * L₁) ^ 2 =
          16 * (n : ℝ) * L₁ ^ 2 := by
            calc
              (4 * Real.sqrt (n : ℝ) * L₁) ^ 2 =
                  16 * (Real.sqrt (n : ℝ)) ^ 2 * L₁ ^ 2 := by ring
              _ = 16 * (n : ℝ) * L₁ ^ 2 := by rw [Real.sq_sqrt hnreal.le]
        have hncoeff : 10 * (n : ℝ) ≤ 16 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnreal.le
        have hscale : 10 * (n : ℝ) * L₁ ^ 2 ≤
            16 * (n : ℝ) * L₁ ^ 2 :=
          mul_le_mul_of_nonneg_right hncoeff (sq_nonneg L₁)
        rw [hsq]
        exact le_trans hradBound hscale
    calc
      J ≤ 4 * Real.sqrt (n : ℝ) * L₁ := hJrough
      _ = 4 * Real.sqrt (n : ℝ) *
          (100 * (Dfield + 20) *
            (ell / Real.sqrt h + ell ^ lambda * Real.sqrt h)) := by
        rfl
      _ ≤ 800 * (Dfield + 20) * Real.sqrt (n : ℝ) *
          ell ^ Kanc * Real.sqrt h := by
        calc
          _ ≤ 4 * Real.sqrt (n : ℝ) *
              (200 * (Dfield + 20) * ell ^ Kanc * Real.sqrt h) :=
            mul_le_mul_of_nonneg_left hL₁ (by positivity)
          _ = 800 * (Dfield + 20) * Real.sqrt (n : ℝ) *
              ell ^ Kanc * Real.sqrt h := by ring
      _ ≤ 1000 * (Dfield + 20) * Real.sqrt (n : ℝ) *
          ell ^ Kanc * Real.sqrt h := by
        have hfactor : 800 * (Dfield + 20) ≤ 1000 * (Dfield + 20) := by
          nlinarith
        calc
          _ = (800 * (Dfield + 20)) *
              (Real.sqrt (n : ℝ) * ell ^ Kanc * Real.sqrt h) := by ring
          _ ≤ (1000 * (Dfield + 20)) *
              (Real.sqrt (n : ℝ) * ell ^ Kanc * Real.sqrt h) :=
            mul_le_mul_of_nonneg_right hfactor (by positivity)
          _ = 1000 * (Dfield + 20) * Real.sqrt (n : ℝ) *
              ell ^ Kanc * Real.sqrt h := by ring
  have hTnonneg : 0 ≤ postKickMatrixFieldGaussianGridThreshold n r Dfield :=
    postKickMatrixFieldGaussianGridThreshold_nonneg n r Dfield
  have hHfnonneg : 0 ≤ Hf := by
    dsimp [Hf, scheduledTA1NetworkHessianEnvelope]
    positivity
  have hrootSum :
      Real.sqrt (rho ^ 2 + centerEnergy) ≤ rho + kickAmplitude := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact add_nonneg hrhoNonneg hfieldTermsNonneg.2
    · rw [hcenterEnergy]
      nlinarith [sq_nonneg (rho - kickAmplitude)]
  have hHfbound : Hf ≤ 8 * (n : ℝ) := by
    have hrootTerm :
        Real.sqrt ((2 * (n : ℝ) / (r : ℝ) ^ 2) *
          (2 * rho ^ 2 + 2 * centerEnergy)) ≤
          (2 * Real.sqrt (n : ℝ) / (r : ℝ)) *
            (rho + kickAmplitude) := by
      have hrR : 0 < (r : ℝ) := hrankPos
      have hrSq : 0 < (r : ℝ) ^ 2 := by positivity
      have hradicand :
          (2 * (n : ℝ) / (r : ℝ) ^ 2) * (2 * rho ^ 2 + 2 * centerEnergy) =
            ((2 * Real.sqrt (n : ℝ) / (r : ℝ)) ^ 2) *
              (rho ^ 2 + centerEnergy) := by
        field_simp [hrR.ne']
        rw [Real.sq_sqrt hnreal.le]
        ring
      rw [hradicand]
      rw [Real.sqrt_mul (by positivity : 0 ≤
        (2 * Real.sqrt (n : ℝ) / (r : ℝ)) ^ 2)]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hrootSum (by positivity)
    have hradiusTerm :
        (2 * Real.sqrt (n : ℝ) / (r : ℝ)) * rho ≤ 1 := by
      have hratio : (2 * Real.sqrt (n : ℝ) / (r : ℝ)) * rho = dρ / Real.sqrt (r : ℝ) := by
        dsimp [dρ]
        rw [Real.sqrt_div hnreal.le]
        field_simp [hrankPos.ne', (Real.sqrt_pos.2 hrankPos).ne']
        rw [Real.sq_sqrt hrankPos.le]
        ring
      rw [hratio]
      have hsqrtRone : 1 ≤ Real.sqrt (r : ℝ) :=
        Real.le_sqrt_of_sq_le (by
          have hrOne : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
          simpa using hrOne)
      exact (div_le_one (Real.sqrt_pos.2 hrankPos)).2 (hdρ.trans hsqrtRone)
    have hinner :
        postKickMatrixFieldGaussianGridThreshold n r Dfield + 1 / (n : ℝ) +
          Real.sqrt ((2 * (n : ℝ) / (r : ℝ) ^ 2) *
            (2 * rho ^ 2 + 2 * centerEnergy)) ≤ 2 := by
      have hmatrixKickTerm :
          postKickMatrixFieldGaussianGridThreshold n r Dfield + 1 / (n : ℝ) +
            (2 * Real.sqrt (n : ℝ) / (r : ℝ)) * kickAmplitude ≤ 1 := by
        calc
          _ ≤ L₁ / Real.sqrt (r : ℝ) := hsecond
          _ ≤ 1 := hL₁overSqrtRank
      calc
        _ ≤ (postKickMatrixFieldGaussianGridThreshold n r Dfield + 1 / (n : ℝ) +
            (2 * Real.sqrt (n : ℝ) / (r : ℝ)) * kickAmplitude) +
              (2 * Real.sqrt (n : ℝ) / (r : ℝ)) * rho := by
          calc
            _ ≤ postKickMatrixFieldGaussianGridThreshold n r Dfield + 1 / (n : ℝ) +
                (2 * Real.sqrt (n : ℝ) / (r : ℝ)) *
                  (rho + kickAmplitude) :=
                    add_le_add_right hrootTerm
                      (postKickMatrixFieldGaussianGridThreshold n r Dfield + 1 / (n : ℝ))
            _ = (postKickMatrixFieldGaussianGridThreshold n r Dfield + 1 / (n : ℝ) +
                (2 * Real.sqrt (n : ℝ) / (r : ℝ)) * kickAmplitude) +
                  (2 * Real.sqrt (n : ℝ) / (r : ℝ)) * rho := by ring
        _ ≤ 1 + 1 := add_le_add hmatrixKickTerm hradiusTerm
        _ = 2 := by norm_num
    have hfirstTerm :
        2 * Real.sqrt ((2 * (n : ℝ) / (r : ℝ)) * ((n : ℝ) + 1)) ≤
          4 * (n : ℝ) := by
      have hrOne : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have hnPlus : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith [hnOne]
      have hroot : Real.sqrt ((2 * (n : ℝ) / (r : ℝ)) * ((n : ℝ) + 1)) ≤
          2 * (n : ℝ) := by
        apply Real.sqrt_le_iff.mpr
        constructor
        · positivity
        · have hcoef : 2 * (n : ℝ) / (r : ℝ) ≤ 2 * (n : ℝ) := by
            apply (div_le_iff₀ hrankPos).2
            calc
              2 * (n : ℝ) = (2 * (n : ℝ)) * 1 := by ring
              _ ≤ (2 * (n : ℝ)) * (r : ℝ) :=
                mul_le_mul_of_nonneg_left hrOne (by positivity)
          have hrad :
              (2 * (n : ℝ) / (r : ℝ)) * ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ 2 :=
            calc
              _ ≤ (2 * (n : ℝ)) * (2 * (n : ℝ)) :=
                mul_le_mul hcoef hnPlus (by positivity) (by positivity)
              _ = 4 * (n : ℝ) ^ 2 := by ring
          calc
            _ ≤ 4 * (n : ℝ) ^ 2 := hrad
            _ = (2 * (n : ℝ)) ^ 2 := by ring
      calc
        2 * Real.sqrt ((2 * (n : ℝ) / (r : ℝ)) * ((n : ℝ) + 1)) ≤
            2 * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hroot (by norm_num)
        _ = 4 * (n : ℝ) := by ring
    have hnPlus : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith [hnOne]
    calc
      Hf ≤ 4 * (n : ℝ) + ((n : ℝ) + 1) * 2 := by
        dsimp [Hf, scheduledTA1NetworkHessianEnvelope]
        have hinnerMul := mul_le_mul_of_nonneg_left hinner (by positivity :
          0 ≤ (n : ℝ) + 1)
        exact add_le_add hfirstTerm hinnerMul
      _ ≤ 8 * (n : ℝ) := by
        have hscaled := mul_le_mul_of_nonneg_right hnPlus
          (by norm_num : 0 ≤ (2 : ℝ))
        have hscaled' : ((n : ℝ) + 1) * 2 ≤ 2 * (2 * (n : ℝ)) := by
          calc
            _ ≤ (2 * (n : ℝ)) * 2 := hscaled
            _ = 2 * (2 * (n : ℝ)) := by ring
        have hsum :
            4 * (n : ℝ) + ((n : ℝ) + 1) * 2 ≤
              4 * (n : ℝ) + 2 * (2 * (n : ℝ)) :=
          by nlinarith [hscaled']
        calc
          4 * (n : ℝ) + ((n : ℝ) + 1) * 2 ≤
              4 * (n : ℝ) + 2 * (2 * (n : ℝ)) := hsum
          _ = 8 * (n : ℝ) := by ring
  have hHLnonneg : 0 ≤ HL := by
    dsimp [HL, populationLossDirectionalRegularityBound]
    positivity
  have hHLbound : HL ≤
      (1000000 * (Dfield + 20) ^ 2 + 16 * Real.sqrt energyCap) *
        (n : ℝ) * ell ^ (2 * Kanc) * h := by
    have hJbound' := hJbound
    have hJupper :
        J ^ 2 ≤ 1000000 * (Dfield + 20) ^ 2 * (n : ℝ) *
          ell ^ (2 * Kanc) * h := by
      have hboundNonneg : 0 ≤ 1000 * (Dfield + 20) * Real.sqrt (n : ℝ) *
          ell ^ Kanc * Real.sqrt h := by positivity
      have hpowSq : (ell ^ Kanc) ^ 2 = ell ^ (2 * Kanc) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hellpos.le]
        congr 1
        ring
      have hproductSq :
          (1000 * (Dfield + 20) * Real.sqrt (n : ℝ) *
            ell ^ Kanc * Real.sqrt h) ^ 2 =
          1000 ^ 2 * (Dfield + 20) ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 *
            (ell ^ Kanc) ^ 2 * (Real.sqrt h) ^ 2 := by ring
      calc
        J ^ 2 ≤
            (1000 * (Dfield + 20) * Real.sqrt (n : ℝ) *
              ell ^ Kanc * Real.sqrt h) ^ 2 := by
          exact (sq_le_sq₀ hJnonneg hboundNonneg).2 hJbound'
        _ = 1000000 * (Dfield + 20) ^ 2 * (n : ℝ) *
              ell ^ (2 * Kanc) * h := by
          rw [hproductSq, Real.sq_sqrt hnreal.le, hpowSq, Real.sq_sqrt hh0]
          ring
    have hscaleOne : 1 ≤ ell ^ (2 * Kanc) * h := by
      have hpow : 1 ≤ ell ^ (2 * Kanc) := Real.one_le_rpow hell (by linarith)
      calc
        1 ≤ ell ^ (2 * Kanc) * 1 := by simpa using hpow
        _ ≤ ell ^ (2 * Kanc) * h :=
          mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hellpos.le _)
    have hEbound : Real.sqrt E ≤ Real.sqrt energyCap :=
      Real.sqrt_le_sqrt hEcap
    have hHterm : 2 * Real.sqrt E * Hf ≤
        16 * Real.sqrt energyCap * (n : ℝ) := by
      have hscaled : 2 * Real.sqrt E ≤ 2 * Real.sqrt energyCap :=
        mul_le_mul_of_nonneg_left hEbound (by norm_num)
      have hfactorNonneg : 0 ≤ 8 * (n : ℝ) := by positivity
      calc
        _ ≤ 2 * Real.sqrt E * (8 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hHfbound (by positivity)
        _ ≤ 2 * Real.sqrt energyCap * (8 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hscaled hfactorNonneg
        _ = 16 * Real.sqrt energyCap * (n : ℝ) := by ring
    have hsecondTerm : 16 * Real.sqrt energyCap * (n : ℝ) ≤
        16 * Real.sqrt energyCap * (n : ℝ) * ell ^ (2 * Kanc) * h := by
      calc
        _ = (16 * Real.sqrt energyCap * (n : ℝ)) * 1 := by ring
        _ ≤ (16 * Real.sqrt energyCap * (n : ℝ)) *
            (ell ^ (2 * Kanc) * h) :=
          mul_le_mul_of_nonneg_left hscaleOne (by positivity)
        _ = 16 * Real.sqrt energyCap * (n : ℝ) * ell ^ (2 * Kanc) * h := by ring
    calc
      HL = J ^ 2 + 2 * Real.sqrt E * Hf := by
        rfl
      _ ≤ 1000000 * (Dfield + 20) ^ 2 * (n : ℝ) *
            ell ^ (2 * Kanc) * h +
              16 * Real.sqrt energyCap * (n : ℝ) * ell ^ (2 * Kanc) * h :=
        add_le_add hJupper (hHterm.trans hsecondTerm)
      _ ≤ (1000000 * (Dfield + 20) ^ 2 + 16 * Real.sqrt energyCap) *
            (n : ℝ) * ell ^ (2 * Kanc) * h := by
        have heq :
            1000000 * (Dfield + 20) ^ 2 * (n : ℝ) * ell ^ (2 * Kanc) * h +
              16 * Real.sqrt energyCap * (n : ℝ) * ell ^ (2 * Kanc) * h =
            (1000000 * (Dfield + 20) ^ 2 + 16 * Real.sqrt energyCap) *
              (n : ℝ) * ell ^ (2 * Kanc) * h := by ring
        rw [heq]
  exact ⟨hJnonneg, hJbound, hHfnonneg, hHfbound, hHLnonneg, hHLbound⟩

end

end MMNNTrain
