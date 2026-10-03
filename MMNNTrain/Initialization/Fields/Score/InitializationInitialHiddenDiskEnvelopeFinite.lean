import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskUniformShell
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenGoodEventCalibration

/-!
# Finite logarithmic bound for the calibrated initial disk envelope

At disk radius `2` and lattice size `n`, three elementary logarithm bounds
imply a uniform envelope proportional to a common logarithmic scale.
-/

namespace MMNNTrain

noncomputable section

/-- A fixed constant for the radius-two, width-sized disk lattice. -/
def initialHiddenDiskEnvelopeLogConstant : ℝ :=
  Real.sqrt ((160 / 3 : ℝ) * Real.exp 4) +
    4 * Real.exp 2 * Real.sqrt (40 / 3) + Real.sqrt (40 / 3)

/-- Once the three calibrated logarithms are at most `20 L`, the full hidden
disk envelope is at most a fixed multiple of `L`. -/
theorem calibratedInitialHiddenDiskEnvelope_le_logScale
    (n r : ℕ) {δ L : ℝ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hnodeLog : Real.log
      (8 * (complexDiskLatticeNodeTailCount r n : ℝ) / (δ / 2)) ≤ 20 * L)
    (henergyLog : Real.log
      (4 * (r : ℝ) * (n : ℝ) / (δ / 2)) ≤ 20 * L)
    (hbiasLogNonneg : 0 ≤ Real.log (4 * (r : ℝ) / δ))
    (hbiasLog : Real.log (4 * (r : ℝ) / δ) ≤ 20 * L) :
    initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
      (complexDiskLatticeNodeThreshold r 2 n (δ / 2))
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ) ≤
        initialHiddenDiskEnvelopeLogConstant * L := by
  let node := complexDiskLatticeNodeThreshold r 2 n (δ / 2)
  let energy := complexDiskLatticeEnergyThreshold n r (δ / 2)
  let bias := initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ
  let knode := Real.sqrt ((160 / 3 : ℝ) * Real.exp 4)
  let krest := Real.sqrt (40 / 3 : ℝ)
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hLpos : 0 ≤ L := by linarith
  have hsqrtL : Real.sqrt L ≤ L :=
    Real.sqrt_le_self_iff.mpr (Or.inr hL)
  have hnode : node ≤ knode * L := by
    unfold node knode complexDiskLatticeNodeThreshold
    have hcoeff : 0 ≤ (8 / 3 : ℝ) * Real.exp (2 * 2) := by positivity
    calc
      Real.sqrt ((8 / 3 : ℝ) * Real.exp (2 * 2) *
          Real.log (8 * (complexDiskLatticeNodeTailCount r n : ℝ) / (δ / 2))) ≤
        Real.sqrt (((8 / 3 : ℝ) * Real.exp (2 * 2)) * (20 * L)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnodeLog hcoeff)
      _ = Real.sqrt ((160 / 3 : ℝ) * Real.exp 4) * Real.sqrt L := by
        convert Real.sqrt_mul (by positivity :
          0 ≤ (160 / 3 : ℝ) * Real.exp 4) L using 1
        ring_nf
      _ ≤ Real.sqrt ((160 / 3 : ℝ) * Real.exp 4) * L :=
        mul_le_mul_of_nonneg_left hsqrtL (Real.sqrt_nonneg _)
  have henergy : Real.sqrt energy ≤ krest * L := by
    unfold energy krest complexDiskLatticeEnergyThreshold
    calc
      Real.sqrt ((2 / 3 : ℝ) *
          Real.log (4 * (r : ℝ) * (n : ℝ) / (δ / 2))) ≤
        Real.sqrt ((40 / 3 : ℝ) * L) :=
        Real.sqrt_le_sqrt (by nlinarith [henergyLog])
      _ = Real.sqrt (40 / 3 : ℝ) * Real.sqrt L := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 40 / 3)]
      _ ≤ Real.sqrt (40 / 3 : ℝ) * L :=
        mul_le_mul_of_nonneg_left hsqrtL (Real.sqrt_nonneg _)
  have hvariance : (trainableVariance n : ℝ) ≤ 1 / 3 := by
    rw [trainableVariance_coe]
    have hnzero : (0 : ℝ) < 3 * (n : ℝ) := by positivity
    apply (div_le_iff₀ hnzero).mpr
    nlinarith
  have hbias : bias ≤ krest * L := by
    unfold bias krest initializationComplexDiskLatticeFullHiddenBiasThreshold
    have hcoeff : 0 ≤ (trainableVariance n : ℝ) := NNReal.coe_nonneg _
    have hrad : 2 * (trainableVariance n : ℝ) *
        Real.log (4 * (r : ℝ) / δ) ≤ (40 / 3 : ℝ) * L := by
      have hfirst := mul_le_mul_of_nonneg_left hbiasLog (by positivity :
        0 ≤ 2 * (trainableVariance n : ℝ))
      have hsecond := mul_le_mul_of_nonneg_right hvariance hbiasLogNonneg
      nlinarith
    calc
      Real.sqrt (2 * (trainableVariance n : ℝ) *
          Real.log (4 * (r : ℝ) / δ)) ≤
        Real.sqrt ((40 / 3 : ℝ) * L) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt (40 / 3 : ℝ) * Real.sqrt L := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 40 / 3)]
      _ ≤ Real.sqrt (40 / 3 : ℝ) * L :=
        mul_le_mul_of_nonneg_left hsqrtL (Real.sqrt_nonneg _)
  have hsqrtn : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hnreal)
  have hquot : Real.sqrt (n : ℝ) * (4 / (n : ℝ)) ≤ 4 := by
    have hdiv : 0 ≤ 4 / (n : ℝ) := by positivity
    calc
      Real.sqrt (n : ℝ) * (4 / (n : ℝ)) ≤
        (n : ℝ) * (4 / (n : ℝ)) := mul_le_mul_of_nonneg_right hsqrtn hdiv
      _ = 4 := by field_simp
  have hmesh :
      (Real.sqrt energy * Real.sqrt (n : ℝ) * Real.exp 2) *
          (2 * (2 : ℝ) / (n : ℝ)) ≤
        (4 * Real.exp 2 * krest) * L := by
    have hstep : Real.sqrt energy * Real.sqrt (n : ℝ) * Real.exp 2 *
        (4 / (n : ℝ)) ≤
        (krest * L) * Real.sqrt (n : ℝ) * Real.exp 2 *
          (4 / (n : ℝ)) := by gcongr
    calc
      (Real.sqrt energy * Real.sqrt (n : ℝ) * Real.exp 2) *
          (2 * (2 : ℝ) / (n : ℝ)) ≤
        (krest * L * Real.exp 2) *
          (Real.sqrt (n : ℝ) * (4 / (n : ℝ))) := by
        convert hstep using 1 <;> ring
      _ ≤ (krest * L * Real.exp 2) * 4 :=
        mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = (4 * Real.exp 2 * krest) * L := by ring
  unfold initializationComplexDiskLatticeFullHiddenEnvelope
    initialHiddenDiskEnvelopeLogConstant
  dsimp only [node, energy, bias, knode, krest] at hnode henergy hbias hmesh
  linarith

/-- At width at least sixteen, a linear rank bound and an inverse-width
failure-budget lower bound control all three calibrated disk logarithms. -/
theorem calibratedInitialHiddenDisk_logThresholds_le
    (n r : ℕ) {δ : ℝ} (hn : 16 ≤ n) (hr : 1 ≤ r)
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    (hδ : 0 < δ) (hδlower : 1 / (n : ℝ) ≤ δ)
    (hδupper : δ ≤ 4 * (r : ℝ))
    (hlog : 1 ≤ Real.log (n : ℝ)) :
    Real.log (8 * (complexDiskLatticeNodeTailCount r n : ℝ) / (δ / 2)) ≤
        20 * Real.log (n : ℝ) ∧
      Real.log (4 * (r : ℝ) * (n : ℝ) / (δ / 2)) ≤
        20 * Real.log (n : ℝ) ∧
      0 ≤ Real.log (4 * (r : ℝ) / δ) ∧
      Real.log (4 * (r : ℝ) / δ) ≤ 20 * Real.log (n : ℝ) := by
  let x : ℝ := n
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < n by omega)
  have hx16 : 16 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hδinv : 1 / δ ≤ x := by
    have hprod : 1 ≤ δ * x := (div_le_iff₀ hx).mp hδlower
    exact (div_le_iff₀ hδ).mpr (by nlinarith)
  have hcount : (complexDiskLatticeNodeTailCount r n : ℝ) ≤ 32 * x ^ 3 := by
    have hnx : x + 1 ≤ 2 * x := by linarith
    simp only [complexDiskLatticeNodeTailCount, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one]
    calc
      4 * ((n : ℝ) + 1) ^ 2 * (r : ℝ) ≤
          4 * (2 * x) ^ 2 * (2 * x) := by gcongr
      _ = 32 * x ^ 3 := by ring
  have h512 : (512 : ℝ) ≤ x ^ 3 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hx16 3
    nlinarith
  have hnodeArg : 8 * (complexDiskLatticeNodeTailCount r n : ℝ) / (δ / 2) ≤
      x ^ 7 := by
    have hrewrite : 8 * (complexDiskLatticeNodeTailCount r n : ℝ) / (δ / 2) =
        16 * (complexDiskLatticeNodeTailCount r n : ℝ) * (1 / δ) := by
      field_simp
      ring
    rw [hrewrite]
    calc
      16 * (complexDiskLatticeNodeTailCount r n : ℝ) * (1 / δ) ≤
          16 * (32 * x ^ 3) * x := by gcongr
      _ = 512 * x ^ 4 := by ring
      _ ≤ x ^ 7 := by
        calc
          512 * x ^ 4 ≤ x ^ 3 * x ^ 4 :=
            mul_le_mul_of_nonneg_right h512 (by positivity)
          _ = x ^ 7 := by ring
  have hcountPos : 0 < (complexDiskLatticeNodeTailCount r n : ℝ) := by
    unfold complexDiskLatticeNodeTailCount
    positivity
  have hnodePos : 0 < 8 * (complexDiskLatticeNodeTailCount r n : ℝ) / (δ / 2) :=
    div_pos (by positivity) (by positivity)
  have hnodeLog : Real.log
      (8 * (complexDiskLatticeNodeTailCount r n : ℝ) / (δ / 2)) ≤
        20 * Real.log (n : ℝ) := by
    calc
      Real.log (8 * (complexDiskLatticeNodeTailCount r n : ℝ) / (δ / 2)) ≤
          Real.log (x ^ 7) := Real.log_le_log hnodePos hnodeArg
      _ = 7 * Real.log (n : ℝ) := by
        rw [Real.log_pow]
        simp only [x]
        ring
      _ ≤ 20 * Real.log (n : ℝ) := by linarith
  have henergyNode : 4 * (r : ℝ) * x / (δ / 2) ≤
      8 * (complexDiskLatticeNodeTailCount r n : ℝ) / (δ / 2) := by
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ δ / 2)
    have hnx : x ≤ (x + 1) ^ 2 := by nlinarith [sq_nonneg x]
    have hmul := mul_le_mul_of_nonneg_left hnx (by positivity : 0 ≤ 4 * (r : ℝ))
    dsimp [x] at hmul ⊢
    unfold complexDiskLatticeNodeTailCount
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ ((n : ℝ) + 1) ^ 2 by positivity)
      (show 0 ≤ (r : ℝ) by positivity)]
  have henergyPos : 0 < 4 * (r : ℝ) * x / (δ / 2) := by positivity
  have henergyLog : Real.log (4 * (r : ℝ) * (n : ℝ) / (δ / 2)) ≤
      20 * Real.log (n : ℝ) := by
    dsimp only [x] at henergyNode
    exact (Real.log_le_log henergyPos henergyNode).trans hnodeLog
  have hbiasEnergy : 4 * (r : ℝ) / δ ≤ 4 * (r : ℝ) * x / (δ / 2) := by
    apply (div_le_div_iff₀ hδ (by positivity : 0 < δ / 2)).mpr
    nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) by positivity)
      (show 0 ≤ x - 1 by linarith)]
  have hbiasPos : 0 < 4 * (r : ℝ) / δ := by positivity
  have hbiasLog : Real.log (4 * (r : ℝ) / δ) ≤
      20 * Real.log (n : ℝ) := by
    exact (Real.log_le_log hbiasPos hbiasEnergy).trans henergyLog
  have hbiasLogNonneg : 0 ≤ Real.log (4 * (r : ℝ) / δ) := by
    exact Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδupper))
  exact ⟨hnodeLog, henergyLog, hbiasLogNonneg, hbiasLog⟩

/-- The calibrated radius-two disk event has a literal logarithmic envelope
under simple width, rank, and failure-budget bounds. -/
theorem calibratedInitialHiddenDiskEnvelope_le_log_width
    (n r : ℕ) {δ : ℝ} (hn : 16 ≤ n) (hr : 1 ≤ r)
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    (hδ : 0 < δ) (hδlower : 1 / (n : ℝ) ≤ δ)
    (hδupper : δ ≤ 4 * (r : ℝ))
    (hlog : 1 ≤ Real.log (n : ℝ)) :
    initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
      (complexDiskLatticeNodeThreshold r 2 n (δ / 2))
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ) ≤
        initialHiddenDiskEnvelopeLogConstant * Real.log (n : ℝ) := by
  obtain ⟨hnode, henergy, hbiasNonneg, hbias⟩ :=
    calibratedInitialHiddenDisk_logThresholds_le n r hn hr hrank hδ hδlower hδupper hlog
  exact calibratedInitialHiddenDiskEnvelope_le_logScale n r (by omega)
    hlog hnode henergy hbiasNonneg hbias

end

end MMNNTrain
