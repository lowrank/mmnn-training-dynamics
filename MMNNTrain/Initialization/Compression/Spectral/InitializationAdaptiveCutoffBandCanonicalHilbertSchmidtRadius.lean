import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandRowScheduleCap

/-!
# Canonical Hilbert--Schmidt radius for the adaptive cutoff band

The row, rank, kick, residual, high-source, and Cauchy exposure estimates
combine into a decaying Hilbert--Schmidt radius on the actual positive-cutoff
schedule. The next probability step is to compare it with the chosen
null-field radius in the conditional Gaussian Markov charge.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- The full Hilbert--Schmidt radius on the positive-cutoff schedule is
eventually bounded by the square-root fortieth-power margin. -/
theorem eventually_positiveFineAdaptiveCutoffBandHilbertSchmidtRadius_le
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let delta := q / 4
      let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r delta 1
      let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
      let Henv := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
        (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
      let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
        n N Henv delta
      let Wdisk := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta
      let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let exposure := (initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound meshError Wdisk M + tau) *
        initializationLowerCutoffFiniteRankGaussianRadius r M delta
      let B := fullEntryGaussianTrainableThreshold n r q
      let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M
        (fullEntryGaussianOuterThreshold n r q) delta
      let rowRadius := (r : ℝ) * Wdisk
      let expansion := (Real.log (n : ℝ)) ^ lambda
      rowRadius * (Real.sqrt (r : ℝ) * |expansion| *
        (2 * exposure *
          (B + ‖continuousTargetL2 target.eval target.continuous_eval‖ +
            2 * highRadius + exposure))) ≤
        20 * Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 40)) /
          (n : ℝ) ^ ((1 : ℝ) / 40) := by
  have hE := eventually_positiveFineCanonicalCauchyExposure_le_two_tenthPower hR hD
  have hL := eventually_positiveFineComplexDiskOuterRowRadius_le_fortiethPower hR hD
  have hr := eventually_logarithmicHiddenRank_cast_le_fortiethPower R
  have hexp := eventually_abs_log_rpow_le_fortiethPower lambda
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_one_eighth
    (R := R) (show 0 ≤ D + 5 by linarith)
  have hH := eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower hR hD
  have hwidth : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 40)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp
      tendsto_natCast_atTop_atTop
  have hx := hwidth.eventually (eventually_ge_atTop 5)
  have htarget := hwidth.eventually
    (eventually_ge_atTop ‖continuousTargetL2 target.eval target.continuous_eval‖)
  filter_upwards [hE, hL, hr, hexp, hB, hH, hx, htarget,
    eventually_ge_atTop 2] with
    n hE hL hr hexp hB hH hx htarget hn
  dsimp only at hE hL hH ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
  let Henv := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
    (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
  let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
    n N Henv delta
  let Wdisk := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let exposure := (initializationDirectTaylorH10CauchyRemainderEnvelope
    n r N energyBound meshError Wdisk M + tau) *
    initializationLowerCutoffFiniteRankGaussianRadius r M delta
  let B := fullEntryGaussianTrainableThreshold n r q
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M
    (fullEntryGaussianOuterThreshold n r q) delta
  let rowRadius := (r : ℝ) * Wdisk
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let x := (n : ℝ) ^ ((1 : ℝ) / 40)
  have hnreal : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hxpos : 0 < x := by dsimp only [x]; positivity
  have hxpow : x ^ 4 = (n : ℝ) ^ ((1 : ℝ) / 10) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnreal.le]
    congr 1
    ring
  have hEcap : exposure ≤ 2 / x ^ 4 := by
    have heq : 2 / x ^ 4 = 2 * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
      rw [hxpow, show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring,
        Real.rpow_neg hnreal.le]
      ring
    rw [heq]
    simpa only [r, q, delta, N, energyBound, Henv, meshError, Wdisk, M, tau,
      exposure] using hE
  have hE0 : 0 ≤ exposure := by
    dsimp only [exposure]
    have hrem : 0 ≤ initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound meshError Wdisk M := by
      unfold initializationDirectTaylorH10CauchyRemainderEnvelope
      exact Real.sqrt_nonneg _
    have htau : 0 ≤ tau := (renewalScalePositiveStrictCutoff_pos
      n r M (by omega)).le
    have hlower : 0 ≤ initializationLowerCutoffFiniteRankGaussianRadius r M delta := by
      unfold initializationLowerCutoffFiniteRankGaussianRadius
      positivity
    exact mul_nonneg (add_nonneg hrem htau) hlower
  have hLcap : rowRadius ≤ x := by
    simpa only [r, q, delta, Wdisk, rowRadius, x] using hL
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hBcap : B ≤ x := by
    dsimp only [B, x]
    linarith
  have hD0 : 0 ≤ B + ‖continuousTargetL2 target.eval target.continuous_eval‖ := by
    positivity
  have hDcap : B + ‖continuousTargetL2 target.eval target.continuous_eval‖ ≤
      2 * x := by linarith
  have hH0 : 0 ≤ highRadius := by
    dsimp only [highRadius, initializationStrictHighFiniteRankGaussianSourceRadius]
    have hamplitude : 0 ≤
        initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta :=
      Real.sqrt_nonneg _
    have hfactor : 0 ≤ Real.sqrt
        (1 + (r : ℝ) * (fullEntryGaussianOuterThreshold n r q) ^ 2) :=
      Real.sqrt_nonneg _
    nlinarith [mul_nonneg hfactor hamplitude]
  have hHcap : highRadius ≤ x := by
    simpa only [r, q, delta, M, highRadius, x] using hH
  have hr' : (r : ℝ) ≤ x := by simpa only [r, x] using hr
  have hexp' : |expansion| ≤ x := by simpa only [expansion, x] using hexp
  simpa only [r, q, delta, N, energyBound, Henv, meshError, Wdisk, M, tau,
    exposure, B, highRadius, rowRadius, expansion, x] using
    adaptiveCutoffBandHilbertSchmidtRadius_le_subpower r expansion rowRadius
      (B + ‖continuousTargetL2 target.eval target.continuous_eval‖)
      highRadius exposure x hx hr' hexp' hLcap hD0 hDcap hH0 hHcap hE0 hEcap

/-- At the vanishing null-field radius `n⁻¹ᐟ¹⁰⁰`, the decaying canonical
Hilbert--Schmidt radius has a power-small Gaussian Markov charge. -/
theorem adaptiveCutoffBandHilbertSchmidtMarkovCharge_le_twoHundredthPower
    (n : ℕ) (hn : n ≠ 0) (rho : ℝ) (hrho : 0 ≤ rho)
    (hcap : rho ≤ 20 * Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 40)) /
      (n : ℝ) ^ ((1 : ℝ) / 40)) :
    (1 / 3 : ℝ) * rho ^ 2 / ((n : ℝ) ^ (-(1 : ℝ) / 100)) ^ 2 ≤
      (400 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 200) := by
  let x := (n : ℝ) ^ ((1 : ℝ) / 40)
  let y := (n : ℝ) ^ (-(1 : ℝ) / 100)
  have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hx : 0 < x := by dsimp only [x]; positivity
  have hy : 0 < y := by dsimp only [y]; positivity
  have hrhocap : 0 ≤ 20 * Real.sqrt x / x := by positivity
  have hsq : rho ^ 2 ≤ (20 * Real.sqrt x / x) ^ 2 :=
    (sq_le_sq₀ hrho hrhocap).mpr (by simpa only [x] using hcap)
  have hpower : x * y ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 200) := by
    dsimp only [x, y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnreal.le, ← Real.rpow_add hnreal]
    congr 1
    norm_num
  calc
    (1 / 3 : ℝ) * rho ^ 2 / y ^ 2 ≤
        (1 / 3 : ℝ) * (20 * Real.sqrt x / x) ^ 2 / y ^ 2 := by gcongr
    _ = (400 / 3 : ℝ) / (x * y ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hx.le]
      field_simp
      ring
    _ = (400 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 200) := by
      rw [hpower, show -(1 : ℝ) / 200 = -((1 : ℝ) / 200) by ring,
        Real.rpow_neg hnreal.le]
      ring

/-- The scalar Hilbert--Schmidt radius appearing in the canonical
positive-cutoff null-field tail. -/
def positiveFineAdaptiveCutoffBandHilbertSchmidtRadius
    (target : RealTrigPolynomial) (R D lambda : ℝ) (n : ℕ) : ℝ :=
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let delta := q / 4
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
  let Henv := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
    (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
  let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
    n N Henv delta
  let Wdisk := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let exposure := (initializationDirectTaylorH10CauchyRemainderEnvelope
    n r N energyBound meshError Wdisk M + renewalScalePositiveStrictCutoff n r M) *
    initializationLowerCutoffFiniteRankGaussianRadius r M delta
  let B := fullEntryGaussianTrainableThreshold n r q
  let highRadius := initializationStrictHighFiniteRankGaussianSourceRadius r M
    (fullEntryGaussianOuterThreshold n r q) delta
  let rowRadius := (r : ℝ) * Wdisk
  rowRadius * (Real.sqrt (r : ℝ) * |(Real.log (n : ℝ)) ^ lambda| *
    (2 * exposure *
      (B + ‖continuousTargetL2 target.eval target.continuous_eval‖ +
        2 * highRadius + exposure)))

/-- The conditional Gaussian null-field charge at radius `n⁻¹ᐟ¹⁰⁰` is
eventually at most `(400/3) n⁻¹ᐟ²⁰⁰`. -/
theorem eventually_positiveFineAdaptiveCutoffBandMarkovCharge_le_twoHundredthPower
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 3 : ℝ) *
          (positiveFineAdaptiveCutoffBandHilbertSchmidtRadius target R D lambda n) ^ 2 /
          ((n : ℝ) ^ (-(1 : ℝ) / 100)) ^ 2 ≤
        (400 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 200) := by
  have hcap := eventually_positiveFineAdaptiveCutoffBandHilbertSchmidtRadius_le
    target hR hD lambda
  filter_upwards [hcap, eventually_ge_atTop 2] with n hcap hn
  change positiveFineAdaptiveCutoffBandHilbertSchmidtRadius target R D lambda n ≤
    20 * Real.sqrt ((n : ℝ) ^ ((1 : ℝ) / 40)) /
      (n : ℝ) ^ ((1 : ℝ) / 40) at hcap
  have hnonneg : 0 ≤ positiveFineAdaptiveCutoffBandHilbertSchmidtRadius
      target R D lambda n := by
    unfold positiveFineAdaptiveCutoffBandHilbertSchmidtRadius
    dsimp only
    let r := logarithmicHiddenRank R n
    let q := logarithmicTailTolerance n (D + 5)
    let delta := q / 4
    let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
      n r delta 1
    let energyBound := complexDiskLatticeEnergyThreshold n r (delta / 2)
    let Henv := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      (complexDiskLatticeNodeThreshold r 7 N (delta / 2)) energyBound
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
    let meshError := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
      n N Henv delta
    let Wdisk := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
      n r delta
    let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
    have hrem : 0 ≤ initializationDirectTaylorH10CauchyRemainderEnvelope
        n r N energyBound meshError Wdisk M := by
      unfold initializationDirectTaylorH10CauchyRemainderEnvelope
      exact Real.sqrt_nonneg _
    have htau : 0 ≤ renewalScalePositiveStrictCutoff n r M :=
      (renewalScalePositiveStrictCutoff_pos n r M (by omega)).le
    have hlower : 0 ≤ initializationLowerCutoffFiniteRankGaussianRadius r M delta := by
      unfold initializationLowerCutoffFiniteRankGaussianRadius
      positivity
    have hhigh : 0 ≤ initializationStrictHighFiniteRankGaussianSourceRadius r M
        (fullEntryGaussianOuterThreshold n r q) delta := by
      unfold initializationStrictHighFiniteRankGaussianSourceRadius
      have hamp : 0 ≤ initializationStrictHighFiniteRankGaussianAmplitudeRadius
          r M delta := Real.sqrt_nonneg _
      have hfactor : 0 ≤ Real.sqrt
          (1 + (r : ℝ) * (fullEntryGaussianOuterThreshold n r q) ^ 2) :=
        Real.sqrt_nonneg _
      nlinarith [mul_nonneg hfactor hamp]
    have hE : 0 ≤
        (initializationDirectTaylorH10CauchyRemainderEnvelope
          n r N energyBound meshError Wdisk M + renewalScalePositiveStrictCutoff n r M) *
          initializationLowerCutoffFiniteRankGaussianRadius r M delta :=
      mul_nonneg (add_nonneg hrem htau) hlower
    have hB : 0 ≤ fullEntryGaussianTrainableThreshold n r q := Real.sqrt_nonneg _
    have hW : 0 ≤ Wdisk := Real.sqrt_nonneg _
    positivity
  exact adaptiveCutoffBandHilbertSchmidtMarkovCharge_le_twoHundredthPower
    n (by omega) _ hnonneg hcap

/-- The power-small conditional Gaussian charge is eventually below a
quarter of any fixed inverse-logarithmic failure allocation. -/
theorem eventually_adaptiveCutoffBandMarkovPower_le_quarterLogTail (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (400 / 3 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 200) ≤
        logarithmicTailTolerance n D / 4 := by
  have hsmallBase :
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ D) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 200)) :=
    (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0 : ℝ) < 1 / 200)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hsmall := hsmallBase.const_mul_left (1600 / 3 : ℝ)
  filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop 1] with n hsmall hn
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  let L := (Real.log (n : ℝ)) ^ D
  let P := (n : ℝ) ^ ((1 : ℝ) / 200)
  have hL : 0 < L := Real.rpow_pos_of_pos hlog _
  have hP : 0 < P := Real.rpow_pos_of_pos hnreal _
  have hbound : (1600 / 3 : ℝ) * L ≤ P := by
    calc
      (1600 / 3 : ℝ) * L ≤ |(1600 / 3 : ℝ) * L| := le_abs_self _
      _ ≤ |P| := by simpa only [L, P, Real.norm_eq_abs] using hsmall
      _ = P := abs_of_pos hP
  have hdiv : (400 / 3 : ℝ) / P ≤ (1 / L) / 4 := by
    rw [show (1 / L) / 4 = 1 / (4 * L) by ring]
    apply (div_le_div_iff₀ hP (by positivity : 0 < 4 * L)).mpr
    nlinarith
  rw [show -(1 : ℝ) / 200 = -((1 : ℝ) / 200) by ring,
    Real.rpow_neg hnreal.le, inv_eq_one_div]
  calc
    (400 / 3 : ℝ) * (1 / (n : ℝ) ^ ((1 : ℝ) / 200)) =
        (400 / 3 : ℝ) / P := by dsimp only [P]; ring
    _ ≤ (1 / L) / 4 := hdiv
    _ = logarithmicTailTolerance n D / 4 := by
      dsimp only [L, logarithmicTailTolerance]
      rw [Real.rpow_neg hlog.le]
      ring

/-- The canonical null-field Markov charge fits one quarter of the shared
inverse-logarithmic failure tolerance. -/
theorem eventually_positiveFineAdaptiveCutoffBandMarkovCharge_le_quarterLogTail
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (lambda : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 3 : ℝ) *
          (positiveFineAdaptiveCutoffBandHilbertSchmidtRadius target R D lambda n) ^ 2 /
          ((n : ℝ) ^ (-(1 : ℝ) / 100)) ^ 2 ≤
        logarithmicTailTolerance n (D + 5) / 4 := by
  have hmarkov :=
    eventually_positiveFineAdaptiveCutoffBandMarkovCharge_le_twoHundredthPower
      target hR hD lambda
  have habsorb := eventually_adaptiveCutoffBandMarkovPower_le_quarterLogTail (D + 5)
  filter_upwards [hmarkov, habsorb] with n hmarkov habsorb
  exact hmarkov.trans habsorb

#print axioms eventually_positiveFineAdaptiveCutoffBandHilbertSchmidtRadius_le
#print axioms adaptiveCutoffBandHilbertSchmidtMarkovCharge_le_twoHundredthPower
#print axioms eventually_positiveFineAdaptiveCutoffBandMarkovCharge_le_twoHundredthPower
#print axioms eventually_adaptiveCutoffBandMarkovPower_le_quarterLogTail
#print axioms eventually_positiveFineAdaptiveCutoffBandMarkovCharge_le_quarterLogTail

end

end MMNNTrain
