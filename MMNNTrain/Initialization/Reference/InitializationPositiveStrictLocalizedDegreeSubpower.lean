import MMNNTrain.Initialization.Reference.InitializationPositiveStrictLocalizedHighRadiusCap

/-!
# Width growth of the calibrated positive-cutoff Taylor degree

The canonical radius-seven mesh is chosen using a weighted interpolation
term.  A lower bound on that weight turns the mesh certificate into a direct
bound on the hidden envelope, removing the mesh size from the nested output
Gaussian quantile.  The remaining task is a logarithmic bound on the two
scalar Gaussian quantiles and the mesh cardinality.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

/-- On the probability allocations used by the schedule, the Gaussian outer
weight threshold is large enough to remove the weight in the mesh estimate. -/
theorem one_le_rank_mul_outerFeatureTailThreshold
    (n r : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1) :
    1 ≤ (r : ℝ) *
      initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta := by
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hrreal : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hnr : (2 : ℝ) ≤ (n : ℝ) * (r : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnreal) (sub_nonneg.mpr hrreal)]
  have harg : (8 : ℝ) ≤ 4 * (n : ℝ) * (r : ℝ) / delta := by
    apply (le_div_iff₀ hdelta).mpr
    nlinarith
  have hlogEight : (3 / 2 : ℝ) ≤ Real.log 8 := by
    have hlog2 := Real.log_two_gt_d9
    have heq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 3 using 1 <;> norm_num
    rw [heq]
    linarith
  have hlog : (3 / 2 : ℝ) ≤
      Real.log (4 * (n : ℝ) * (r : ℝ) / delta) :=
    hlogEight.trans (Real.log_le_log (by norm_num) harg)
  have hlogNonneg : 0 ≤ Real.log (4 * (n : ℝ) * (r : ℝ) / delta) := by linarith
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hWsq : W ^ 2 =
      (2 / (3 * (r : ℝ))) * Real.log (4 * (n : ℝ) * (r : ℝ) / delta) := by
    dsimp only [W, initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold]
    rw [Real.sq_sqrt (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (NNReal.coe_nonneg (outerWeightVariance r))) hlogNonneg)]
    rw [outerWeightVariance_coe]
    ring
  have hsq : ((r : ℝ) * W) ^ 2 =
      (2 / 3 : ℝ) * (r : ℝ) *
        Real.log (4 * (n : ℝ) * (r : ℝ) / delta) := by
    rw [mul_pow, hWsq]
    field_simp
  have hprod : (3 / 2 : ℝ) ≤ (r : ℝ) *
      Real.log (4 * (n : ℝ) * (r : ℝ) / delta) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrreal) hlogNonneg]
  have hWprod : 0 ≤ (r : ℝ) * W := mul_nonneg hrpos.le hW
  nlinarith [hsq]

/-- The canonical outer-feature mesh bounds the *unweighted* hidden
interpolation term once its outer-weight multiplier is at least one. -/
theorem tailCalibratedMeshChoice_fullHiddenEnvelope_le_node_add_one_add_bias
    (n r : ℕ) (delta : ℝ)
    (houter : 1 ≤ (r : ℝ) *
      initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta) :
    let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
      n r delta 1
    initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
      (complexDiskLatticeEnergyThreshold n r (delta / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta) ≤
      complexDiskLatticeNodeThreshold r 7 N (delta / 2) + 1 +
        initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta := by
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  let E := complexDiskLatticeEnergyThreshold n r (delta / 2)
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hresolution :
      InitializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution
        n r N E W 1 := by
    simpa only [N, E, W,
      initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice] using
      initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolution_of_choice
        n r E W 1 hW (by norm_num)
  let t : ℝ := Real.sqrt E * Real.sqrt (n : ℝ) * Real.exp 7 * (14 / (N : ℝ))
  have hN : (0 : ℝ) < N := by
    exact_mod_cast
      initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos
        n r E W 1
  have ht : 0 ≤ t := by
    dsimp only [t]
    positivity
  have hweighted : ((r : ℝ) * W) * t ≤ 1 := by
    convert hresolution.2 using 1 <;> dsimp only [t] <;> ring
  have hfactor : t ≤ ((r : ℝ) * W) * t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr houter) ht]
  have htOne : t ≤ 1 := hfactor.trans hweighted
  dsimp only [N]
  unfold initializationComplexDiskLatticeFullHiddenEnvelope
  dsimp only [t, E] at htOne
  linarith

/-- The nested output-row Gaussian quantile is bounded using only its node
and bias thresholds and the lattice cardinality logarithm.  The hidden
energy interpolation contribution has been reduced to one. -/
theorem tailCalibratedMeshChoice_outputThreshold_le_nodeBiasLog
    (n r : ℕ) (delta : ℝ)
    (houter : 1 ≤ (r : ℝ) *
      initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta)
    (hlog : 0 ≤ Real.log
      (8 * (n : ℝ) *
        ((complexDiskLatticeMesh 7
          (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
            n r delta 1)).card : ℝ) / delta)) :
    let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
      n r delta 1
    let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
      (complexDiskLatticeEnergyThreshold n r (delta / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
    initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
      n N H delta ≤
      Real.sqrt ((8 / 3 : ℝ) *
        (complexDiskLatticeNodeThreshold r 7 N (delta / 2) + 1 +
          initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta) ^ 2 *
        Real.log (8 * (n : ℝ) * ((complexDiskLatticeMesh 7 N).card : ℝ) / delta)) := by
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  let node := complexDiskLatticeNodeThreshold r 7 N (delta / 2)
  let bias := initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta
  let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N node
    (complexDiskLatticeEnergyThreshold n r (delta / 2)) bias
  have hN : 0 < N :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos
      n r (complexDiskLatticeEnergyThreshold n r (delta / 2))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
          n r delta) 1
  have hH : 0 ≤ H :=
    initializationComplexDiskLatticeFullHiddenEnvelope_nonneg
      n 7 N node (complexDiskLatticeEnergyThreshold n r (delta / 2)) bias
      (by norm_num) hN (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hHS : H ≤ node + 1 + bias := by
    simpa only [N, H, node, bias] using
      tailCalibratedMeshChoice_fullHiddenEnvelope_le_node_add_one_add_bias
        n r delta houter
  have hS : 0 ≤ node + 1 + bias := by
    dsimp only [node, bias]
    exact add_nonneg
      (add_nonneg (Real.sqrt_nonneg _) zero_le_one) (Real.sqrt_nonneg _)
  have hsq : H ^ 2 ≤ (node + 1 + bias) ^ 2 :=
    (sq_le_sq₀ hH hS).mpr hHS
  dsimp only [N, H, node, bias]
  unfold initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
  apply Real.sqrt_le_sqrt
  gcongr

/-- The canonical hidden envelope on the actual inverse-logarithmic schedule
has a unit interpolation contribution. -/
theorem eventually_positiveStrictLocalizedCanonicalEnvelope_le_node_add_one_add_bias
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let delta := logarithmicTailTolerance n (D + 5) / 4
      let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r delta 1
      initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
        (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
        (complexDiskLatticeEnergyThreshold n r (delta / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta) ≤
      complexDiskLatticeNodeThreshold r 7 N (delta / 2) + 1 +
        initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta := by
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (show 0 < R by linarith)).eventually (eventually_ge_atTop 1)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (show 0 < D + 5 by linarith) zero_lt_one
  filter_upwards [eventually_ge_atTop 2, hrank, hqOne] with n hn hrank hqOne
  dsimp only
  have hdeltaPos : 0 < logarithmicTailTolerance n (D + 5) / 4 := by
    have hqPos := logarithmicTailTolerance_pos (by omega : 1 < n) (D + 5)
    positivity
  have hdeltaOne : logarithmicTailTolerance n (D + 5) / 4 ≤ 1 := by linarith
  exact tailCalibratedMeshChoice_fullHiddenEnvelope_le_node_add_one_add_bias
    n (logarithmicHiddenRank R n)
      (logarithmicTailTolerance n (D + 5) / 4)
      (one_le_rank_mul_outerFeatureTailThreshold n
        (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n (D + 5) / 4)
        hn hrank hdeltaPos hdeltaOne)

/-- A coarse but explicit polynomial cap for the exact canonical mesh.
The energy and outer-weight quantiles need only width-sized bounds. -/
theorem tailCalibratedMeshChoice_cast_le_width_pow_six_of_quantileCaps
    (n r : ℕ) (delta : ℝ) (hn : 2 ≤ n)
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    (henergy : complexDiskLatticeEnergyThreshold n r (delta / 2) ≤ (n : ℝ) ^ 2)
    (houter : initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
      n r delta ≤ (n : ℝ))
    (hlarge : 28 * Real.exp 7 + 2 ≤ (n : ℝ)) :
    (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
      n r delta 1 : ℝ) ≤ (n : ℝ) ^ 6 := by
  let E := complexDiskLatticeEnergyThreshold n r (delta / 2)
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  let A : ℝ := (r : ℝ) * W * Real.sqrt E * Real.sqrt (n : ℝ) * Real.exp 7 * 14
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnnonneg : (0 : ℝ) ≤ n := by positivity
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hsqrtE : Real.sqrt E ≤ (n : ℝ) := by
    calc
      Real.sqrt E ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt henergy
      _ = (n : ℝ) := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hnnonneg]
  have hsqrtn : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hA : A ≤ 28 * Real.exp 7 * (n : ℝ) ^ 4 := by
    calc
      A ≤ (2 * (n : ℝ)) * (n : ℝ) * (n : ℝ) * (n : ℝ) * Real.exp 7 * 14 := by
        dsimp only [A]
        gcongr
      _ = 28 * Real.exp 7 * (n : ℝ) ^ 4 := by ring
  have hAn : 0 ≤ A := by dsimp only [A]; positivity
  have hceil :
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r delta 1 : ℝ) < A + 2 := by
    have hraw : (Nat.ceil A : ℝ) + 1 < A + 2 := by
      linarith [Nat.ceil_lt_add_one hAn]
    simpa [initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice,
      initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice,
      A, E, W] using hraw
  have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : (1 : ℝ) ≤ n) 4
    simpa using h
  have hA' : A + 2 ≤ (n : ℝ) ^ 5 := by
    have hcoef : 28 * Real.exp 7 ≤ (n : ℝ) - 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (n : ℝ) ^ 4)
    nlinarith
  have hpow : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : (1 : ℝ) ≤ n) 1
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1))
      (by positivity : 0 ≤ (n : ℝ) ^ 5)]
  exact (le_of_lt hceil).trans (hA'.trans hpow)

/-- Elementary width-sized bounds for both quantiles entering the canonical
mesh.  A reciprocal-width lower bound on the failure allocation suffices. -/
theorem tailCalibratedMeshChoice_energy_outer_caps
    (n r : ℕ) (delta : ℝ) (hn : 20 ≤ n) (hr : 1 ≤ r)
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hdeltaLower : 1 / (n : ℝ) ≤ delta) :
    complexDiskLatticeEnergyThreshold n r (delta / 2) ≤ (n : ℝ) ^ 2 ∧
      initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta ≤ (n : ℝ) := by
  have hnreal : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hdeltaInv : delta⁻¹ ≤ (n : ℝ) := by
    simpa only [one_div, inv_inv] using
      (inv_le_inv₀ hdelta (inv_pos.mpr hnpos)).mpr
        (by simpa only [one_div] using hdeltaLower)
  have houterArg : 4 * (n : ℝ) * (r : ℝ) / delta ≤
      8 * (n : ℝ) ^ 3 := by
    calc
      4 * (n : ℝ) * (r : ℝ) / delta =
          4 * (n : ℝ) * (r : ℝ) * delta⁻¹ := by ring
      _ ≤ 4 * (n : ℝ) * (2 * (n : ℝ)) * (n : ℝ) := by gcongr
      _ = 8 * (n : ℝ) ^ 3 := by ring
  have henergyArg : 4 * (r : ℝ) * (n : ℝ) / (delta / 2) ≤
      16 * (n : ℝ) ^ 3 := by
    have heq : 4 * (r : ℝ) * (n : ℝ) / (delta / 2) =
        2 * (4 * (n : ℝ) * (r : ℝ) / delta) := by field_simp
    rw [heq]
    linarith [houterArg]
  have houterPos : 0 < 4 * (n : ℝ) * (r : ℝ) / delta := by positivity
  have henergyPos : 0 < 4 * (r : ℝ) * (n : ℝ) / (delta / 2) := by positivity
  have houterLog : Real.log (4 * (n : ℝ) * (r : ℝ) / delta) ≤
      4 * Real.log (n : ℝ) := by
    calc
      Real.log (4 * (n : ℝ) * (r : ℝ) / delta) ≤
          Real.log (8 * (n : ℝ) ^ 3) := Real.log_le_log houterPos houterArg
      _ = Real.log 8 + 3 * Real.log (n : ℝ) := by
        rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (pow_ne_zero 3 hnpos.ne'),
          Real.log_pow]
        ring
      _ ≤ 4 * Real.log (n : ℝ) := by
        have hlog8 : Real.log (8 : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by norm_num) (by linarith)
        linarith
  have henergyLog : Real.log (4 * (r : ℝ) * (n : ℝ) / (delta / 2)) ≤
      4 * Real.log (n : ℝ) := by
    calc
      Real.log (4 * (r : ℝ) * (n : ℝ) / (delta / 2)) ≤
          Real.log (16 * (n : ℝ) ^ 3) := Real.log_le_log henergyPos henergyArg
      _ = Real.log 16 + 3 * Real.log (n : ℝ) := by
        rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (pow_ne_zero 3 hnpos.ne'),
          Real.log_pow]
        ring
      _ ≤ 4 * Real.log (n : ℝ) := by
        have hlog16 : Real.log (16 : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by norm_num) (by linarith)
        linarith
  have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hnpos.le
  have hlogCap : (8 / 3 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) - 3)]
  have hE : complexDiskLatticeEnergyThreshold n r (delta / 2) ≤
      (n : ℝ) ^ 2 := by
    unfold complexDiskLatticeEnergyThreshold
    nlinarith
  have hratioOne : 1 ≤ 4 * (n : ℝ) * (r : ℝ) / delta := by
    have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hnr : (1 : ℝ) ≤ (n : ℝ) * (r : ℝ) := by
      calc
        (1 : ℝ) ≤ (n : ℝ) := by linarith
        _ = (n : ℝ) * 1 := by ring
        _ ≤ (n : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left hrOne hnpos.le
    apply (le_div_iff₀ hdelta).mpr
    nlinarith
  have houterLogNonneg : 0 ≤ Real.log (4 * (n : ℝ) * (r : ℝ) / delta) :=
    Real.log_nonneg hratioOne
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  have hWnonneg : 0 ≤ W := Real.sqrt_nonneg _
  have hWsq : W ^ 2 =
      (2 / (3 * (r : ℝ))) * Real.log (4 * (n : ℝ) * (r : ℝ) / delta) := by
    dsimp only [W, initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold]
    rw [Real.sq_sqrt (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (NNReal.coe_nonneg (outerWeightVariance r))) houterLogNonneg)]
    rw [outerWeightVariance_coe]
    ring
  have hWsqCap : W ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [hWsq]
    have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hdiv : 2 / (3 * (r : ℝ)) ≤ (2 / 3 : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 3 * (r : ℝ))).mpr
      nlinarith
    calc
      2 / (3 * (r : ℝ)) * Real.log (4 * (n : ℝ) * (r : ℝ) / delta) ≤
          (2 / 3 : ℝ) * (4 * Real.log (n : ℝ)) := by gcongr
      _ ≤ (n : ℝ) ^ 2 := by nlinarith
  exact ⟨hE, (sq_le_sq₀ hWnonneg hnpos.le).mp hWsqCap⟩

/-- The quarter-share inverse-log failure allocation eventually exceeds
the reciprocal width. -/
theorem eventually_one_div_width_le_positiveStrictLocalizedSourceDelta (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      1 / (n : ℝ) ≤ logarithmicTailTolerance n (D + 5) / 4 := by
  have hsmall :=
    ((isLittleO_log_rpow_rpow_atTop (D + 5)
      (by norm_num : (0 : ℝ) < 1)).comp_tendsto
        tendsto_natCast_atTop_atTop).const_mul_left 4
  filter_upwards [hsmall.eventuallyLE, eventually_ge_atTop 2] with n hsmall hn
  have hnreal : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpower : 4 * (Real.log (n : ℝ)) ^ (D + 5) ≤ (n : ℝ) := by
    have hnonneg : 0 ≤ 4 * (Real.log (n : ℝ)) ^ (D + 5) := by positivity
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hnonneg,
      abs_of_nonneg hnreal.le, Real.rpow_one] using hsmall
  dsimp only [logarithmicTailTolerance]
  rw [Real.rpow_neg hlog.le]
  rw [show ((Real.log (n : ℝ)) ^ (D + 5))⁻¹ / 4 =
      1 / (4 * (Real.log (n : ℝ)) ^ (D + 5)) by field_simp]
  apply (div_le_div_iff₀ hnreal (by positivity : 0 < 4 * (Real.log (n : ℝ)) ^ (D + 5))).mpr
  simpa only [one_mul] using hpower

/-- The actual canonical mesh on the positive-cutoff schedule has polynomial
cardinality: its mesh parameter is eventually at most `n^6`. -/
theorem eventually_positiveStrictLocalizedCanonicalMesh_le_width_pow_six
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let delta := logarithmicTailTolerance n (D + 5) / 4
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r delta 1 : ℝ) ≤ (n : ℝ) ^ 6 := by
  have hrankPos := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_ge_atTop 1)
  have hlarge := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (28 * Real.exp 7 + 2))
  have hqOne := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) zero_lt_one
  filter_upwards [eventually_ge_atTop 20, hrankPos,
    eventually_logarithmicHiddenRank_cast_le_two_mul (R := R),
    eventually_one_div_width_le_positiveStrictLocalizedSourceDelta D,
    hqOne, hlarge] with n hn hr hrank hdeltaLower hqOne hlarge
  dsimp only
  let r := logarithmicHiddenRank R n
  let delta := logarithmicTailTolerance n (D + 5) / 4
  have hdelta : 0 < delta := by
    dsimp only [delta]
    have hq := logarithmicTailTolerance_pos (by omega : 1 < n) (D + 5)
    positivity
  have hdeltaOne : delta ≤ 1 := by dsimp only [delta]; linarith
  have hcaps := tailCalibratedMeshChoice_energy_outer_caps n r delta hn hr
    hrank hdelta hdeltaOne hdeltaLower
  exact tailCalibratedMeshChoice_cast_le_width_pow_six_of_quantileCaps
    n r delta (by omega) hrank hcaps.1 hcaps.2 hlarge

/-- The radius-seven lattice has polynomial cardinality whenever its mesh
parameter has the preceding sixth-power cap. -/
theorem card_complexDiskLatticeMesh_seven_le_sixteen_width_pow_twelve
    (n N : ℕ) (hn : 2 ≤ n) (hN : 0 < N)
    (hNcap : (N : ℝ) ≤ (n : ℝ) ^ 6) :
    ((complexDiskLatticeMesh 7 N).card : ℝ) ≤ 16 * (n : ℝ) ^ 12 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : (1 : ℝ) ≤ n) 6
    simpa using hp
  have hsucc : ((N + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 6 := by
    push_cast
    linarith
  calc
    ((complexDiskLatticeMesh 7 N).card : ℝ) ≤
        4 * (((N + 1 : ℕ) : ℝ) ^ 2) := by
          exact_mod_cast card_complexDiskLatticeMesh_le (R := (7 : ℝ)) hN
    _ ≤ 4 * (2 * (n : ℝ) ^ 6) ^ 2 := by gcongr
    _ = 16 * (n : ℝ) ^ 12 := by ring

/-- Polynomial mesh size and reciprocal-width failure allocation bound all
three union-count logarithms by fixed multiples of `log n`. -/
theorem tailCalibratedMeshChoice_three_logs_le_log_width
    (n r N : ℕ) (delta : ℝ) (hn : 512 ≤ n) (hr : 1 ≤ r) (hN : 0 < N)
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    (hNcap : (N : ℝ) ≤ (n : ℝ) ^ 6)
    (hdelta : 0 < delta) (hdeltaLower : 1 / (n : ℝ) ≤ delta) :
    Real.log (8 * (complexDiskLatticeNodeTailCount r N : ℝ) / (delta / 2)) ≤
        15 * Real.log (n : ℝ) ∧
      Real.log (4 * (r : ℝ) / delta) ≤ 3 * Real.log (n : ℝ) ∧
      Real.log (8 * (n : ℝ) * ((complexDiskLatticeMesh 7 N).card : ℝ) / delta) ≤
        15 * Real.log (n : ℝ) := by
  have hnreal : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hdeltaInv : delta⁻¹ ≤ (n : ℝ) := by
    simpa only [one_div, inv_inv] using
      (inv_le_inv₀ hdelta (inv_pos.mpr hnpos)).mpr
        (by simpa only [one_div] using hdeltaLower)
  have hnpow : (1 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : (1 : ℝ) ≤ n) 6
    simpa using h
  have hNsucc : ((N + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 6 := by
    push_cast
    linarith
  have hNsucc' : (N : ℝ) + 1 ≤ 2 * (n : ℝ) ^ 6 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hNsucc
  have hnodeCount : (complexDiskLatticeNodeTailCount r N : ℝ) ≤
      32 * (n : ℝ) ^ 13 := by
    simp only [complexDiskLatticeNodeTailCount, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one]
    calc
      4 * ((N : ℝ) + 1) ^ 2 * (r : ℝ) ≤
          4 * (2 * (n : ℝ) ^ 6) ^ 2 * (2 * (n : ℝ)) := by gcongr
      _ = 32 * (n : ℝ) ^ 13 := by ring
  have hcard := card_complexDiskLatticeMesh_seven_le_sixteen_width_pow_twelve
    n N (by omega) hN hNcap
  have hnodeArg : 8 * (complexDiskLatticeNodeTailCount r N : ℝ) / (delta / 2) ≤
      (n : ℝ) ^ 15 := by
    have heq : 8 * (complexDiskLatticeNodeTailCount r N : ℝ) / (delta / 2) =
        16 * (complexDiskLatticeNodeTailCount r N : ℝ) * delta⁻¹ := by
      field_simp
      ring
    rw [heq]
    calc
      16 * (complexDiskLatticeNodeTailCount r N : ℝ) * delta⁻¹ ≤
          16 * (32 * (n : ℝ) ^ 13) * (n : ℝ) := by gcongr
      _ = 512 * (n : ℝ) ^ 14 := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ 14 :=
        mul_le_mul_of_nonneg_right hnreal (by positivity)
      _ = (n : ℝ) ^ 15 := by ring
  have hbiasArg : 4 * (r : ℝ) / delta ≤ (n : ℝ) ^ 3 := by
    calc
      4 * (r : ℝ) / delta = 4 * (r : ℝ) * delta⁻¹ := by ring
      _ ≤ 4 * (2 * (n : ℝ)) * (n : ℝ) := by gcongr
      _ = 8 * (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ n) (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have houtputArg : 8 * (n : ℝ) * ((complexDiskLatticeMesh 7 N).card : ℝ) /
      delta ≤ (n : ℝ) ^ 15 := by
    have heq : 8 * (n : ℝ) * ((complexDiskLatticeMesh 7 N).card : ℝ) / delta =
        8 * (n : ℝ) * ((complexDiskLatticeMesh 7 N).card : ℝ) * delta⁻¹ := by ring
    rw [heq]
    calc
      8 * (n : ℝ) * ((complexDiskLatticeMesh 7 N).card : ℝ) * delta⁻¹ ≤
          8 * (n : ℝ) * (16 * (n : ℝ) ^ 12) * (n : ℝ) := by gcongr
      _ = 128 * (n : ℝ) ^ 14 := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ 14 :=
        mul_le_mul_of_nonneg_right (by linarith : (128 : ℝ) ≤ n) (by positivity)
      _ = (n : ℝ) ^ 15 := by ring
  have hnodePos : 0 < 8 * (complexDiskLatticeNodeTailCount r N : ℝ) /
      (delta / 2) := by
    unfold complexDiskLatticeNodeTailCount
    positivity
  have hbiasPos : 0 < 4 * (r : ℝ) / delta := by positivity
  have hcardPos : 0 < ((complexDiskLatticeMesh 7 N).card : ℝ) := by
    obtain ⟨ξ, hξ, _⟩ := complexDiskLatticeMesh_covers (R := (7 : ℝ))
      (by norm_num) hN 0 (by norm_num)
    exact_mod_cast Finset.card_pos.mpr ⟨ξ, hξ⟩
  have houtputPos : 0 < 8 * (n : ℝ) * ((complexDiskLatticeMesh 7 N).card : ℝ) /
      delta := by positivity
  constructor
  · calc
      Real.log (8 * (complexDiskLatticeNodeTailCount r N : ℝ) / (delta / 2)) ≤
          Real.log ((n : ℝ) ^ 15) := Real.log_le_log hnodePos hnodeArg
      _ = 15 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
  constructor
  · calc
      Real.log (4 * (r : ℝ) / delta) ≤ Real.log ((n : ℝ) ^ 3) :=
        Real.log_le_log hbiasPos hbiasArg
      _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
  · calc
      Real.log (8 * (n : ℝ) * ((complexDiskLatticeMesh 7 N).card : ℝ) / delta) ≤
          Real.log ((n : ℝ) ^ 15) := Real.log_le_log houtputPos houtputArg
      _ = 15 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring

/-- A fixed constant for the logarithmic full-hidden envelope. -/
noncomputable def positiveStrictLocalizedEnvelopeLogConstant : ℝ :=
  Real.sqrt (40 * Real.exp 14) + Real.sqrt 2 + 1

/-- The three union-count logarithms give a literal `O(log n)` envelope
and `O((log n)^2)` output-row Gaussian threshold. -/
theorem tailCalibratedMeshChoice_envelope_output_le_log_powers
    (n r N : ℕ) (delta : ℝ) (hn : 512 ≤ n) (hr : 1 ≤ r) (hN : 0 < N)
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    (hNcap : (N : ℝ) ≤ (n : ℝ) ^ 6)
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hdeltaLower : 1 / (n : ℝ) ≤ delta)
    (houter : 1 ≤ (r : ℝ) *
      initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
        n r delta)
    (hNdef : N =
      initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r delta 1)
    (hlogOne : 1 ≤ Real.log (n : ℝ)) :
    let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
      (complexDiskLatticeEnergyThreshold n r (delta / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
    H ≤ positiveStrictLocalizedEnvelopeLogConstant * Real.log (n : ℝ) ∧
      initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
        n N H delta ≤
        Real.sqrt (40 * positiveStrictLocalizedEnvelopeLogConstant ^ 2) *
          (Real.log (n : ℝ)) ^ 2 := by
  let L := Real.log (n : ℝ)
  let node := complexDiskLatticeNodeThreshold r 7 N (delta / 2)
  let bias := initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta
  let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N node
    (complexDiskLatticeEnergyThreshold n r (delta / 2)) bias
  let K := positiveStrictLocalizedEnvelopeLogConstant
  obtain ⟨hnodeLog, hbiasLog, houtputLog⟩ :=
    tailCalibratedMeshChoice_three_logs_le_log_width n r N delta hn hr hN
      hrank hNcap hdelta hdeltaLower
  have hL : 1 ≤ L := hlogOne
  have hLnonneg : 0 ≤ L := by linarith
  have hsqrtL : Real.sqrt L ≤ L := Real.sqrt_le_self_iff.mpr (Or.inr hL)
  have hnode : node ≤ Real.sqrt (40 * Real.exp 14) * L := by
    have hrad : (8 / 3 : ℝ) * Real.exp (2 * 7) *
        Real.log (8 * (complexDiskLatticeNodeTailCount r N : ℝ) / (delta / 2)) ≤
        (40 * Real.exp 14) * L := by
      have hmul := mul_le_mul_of_nonneg_left hnodeLog
        (by positivity : 0 ≤ (8 / 3 : ℝ) * Real.exp (2 * 7))
      norm_num at hmul ⊢
      nlinarith
    dsimp only [node, complexDiskLatticeNodeThreshold]
    calc
      Real.sqrt ((8 / 3 : ℝ) * Real.exp (2 * 7) *
          Real.log (8 * (complexDiskLatticeNodeTailCount r N : ℝ) / (delta / 2))) ≤
          Real.sqrt ((40 * Real.exp 14) * L) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt (40 * Real.exp 14) * Real.sqrt L := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 40 * Real.exp 14)]
      _ ≤ Real.sqrt (40 * Real.exp 14) * L :=
        mul_le_mul_of_nonneg_left hsqrtL (Real.sqrt_nonneg _)
  have hvariance : (trainableVariance n : ℝ) ≤ 1 / 3 := by
    rw [trainableVariance_coe]
    have hnzero : (0 : ℝ) < 3 * (n : ℝ) := by positivity
    apply (div_le_iff₀ hnzero).mpr
    have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hbiasArgOne : 1 ≤ 4 * (r : ℝ) / delta := by
    have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast hr
    apply (le_div_iff₀ hdelta).mpr
    linarith
  have hbiasLogNonneg : 0 ≤ Real.log (4 * (r : ℝ) / delta) :=
    Real.log_nonneg hbiasArgOne
  have hbias : bias ≤ Real.sqrt 2 * L := by
    have hrad : 2 * (trainableVariance n : ℝ) *
        Real.log (4 * (r : ℝ) / delta) ≤ 2 * L := by
      have hmul1 := mul_le_mul_of_nonneg_left hbiasLog
        (by positivity : 0 ≤ 2 * (trainableVariance n : ℝ))
      have hmul2 := mul_le_mul_of_nonneg_right hvariance hbiasLogNonneg
      nlinarith
    dsimp only [bias, initializationComplexDiskLatticeFullHiddenBiasThreshold]
    calc
      Real.sqrt (2 * (trainableVariance n : ℝ) * Real.log (4 * (r : ℝ) / delta)) ≤
          Real.sqrt (2 * L) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt 2 * Real.sqrt L := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ Real.sqrt 2 * L := mul_le_mul_of_nonneg_left hsqrtL (Real.sqrt_nonneg _)
  have hH : H ≤ K * L := by
    have hmesh : H ≤ node + 1 + bias := by
      simpa only [hNdef, H, node, bias] using
        tailCalibratedMeshChoice_fullHiddenEnvelope_le_node_add_one_add_bias
          n r delta houter
    dsimp only [K, positiveStrictLocalizedEnvelopeLogConstant]
    nlinarith
  have hHnonneg : 0 ≤ H :=
    initializationComplexDiskLatticeFullHiddenEnvelope_nonneg
      n 7 N node (complexDiskLatticeEnergyThreshold n r (delta / 2)) bias
      (by norm_num) hN (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hKnonneg : 0 ≤ K := by
    dsimp only [K, positiveStrictLocalizedEnvelopeLogConstant]
    positivity
  have hKLnonneg : 0 ≤ K * L := mul_nonneg hKnonneg hLnonneg
  have hHsq : H ^ 2 ≤ (K * L) ^ 2 := (sq_le_sq₀ hHnonneg hKLnonneg).mpr hH
  have hOutput :
      initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
        n N H delta ≤ Real.sqrt (40 * K ^ 2) * L ^ 2 := by
    let T := Real.log
      (8 * (n : ℝ) * ((complexDiskLatticeMesh 7 N).card : ℝ) / delta)
    have hcardOne : (1 : ℝ) ≤ ((complexDiskLatticeMesh 7 N).card : ℝ) := by
      obtain ⟨ξ, hξ, _⟩ := complexDiskLatticeMesh_covers (R := (7 : ℝ))
        (by norm_num) hN 0 (by norm_num)
      exact_mod_cast Finset.card_pos.mpr ⟨ξ, hξ⟩
    have hnum : (1 : ℝ) ≤ 8 * (n : ℝ) *
        ((complexDiskLatticeMesh 7 N).card : ℝ) := by
      have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith [mul_nonneg (sub_nonneg.mpr hnOne)
        (sub_nonneg.mpr hcardOne)]
    have hT : 0 ≤ T := by
      dsimp only [T]
      apply Real.log_nonneg
      apply (le_div_iff₀ hdelta).mpr
      linarith
    have hrad : (8 / 3 : ℝ) * H ^ 2 * T ≤
        (40 * K ^ 2) * L ^ 4 := by
      have hfirst : (8 / 3 : ℝ) * H ^ 2 * T ≤
          (8 / 3 : ℝ) * (K * L) ^ 2 * (15 * L) := by
        gcongr
      have hLpow : L ^ 3 ≤ L ^ 4 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : 0 ≤ L - 1))
          (by positivity : 0 ≤ L ^ 3)]
      nlinarith [mul_le_mul_of_nonneg_left hLpow
        (by positivity : 0 ≤ 40 * K ^ 2)]
    dsimp only [initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold]
    calc
      Real.sqrt ((8 / 3 : ℝ) * H ^ 2 * T) ≤
          Real.sqrt ((40 * K ^ 2) * L ^ 4) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt (40 * K ^ 2) * L ^ 2 := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 40 * K ^ 2)]
        rw [show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ L ^ 2)]
  exact ⟨hH, hOutput⟩

/-- On the actual schedule, the output-row quantile nested in the canonical
Taylor degree is eventually bounded by a fixed logarithmic square. -/
theorem eventually_positiveStrictLocalizedOutputThreshold_le_log_sq
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let delta := logarithmicTailTolerance n (D + 5) / 4
      let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
        n r delta 1
      let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
        (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
        (complexDiskLatticeEnergyThreshold n r (delta / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
      initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
        n N H delta ≤
          Real.sqrt (40 * positiveStrictLocalizedEnvelopeLogConstant ^ 2) *
            (Real.log (n : ℝ)) ^ 2 := by
  have hrankPos := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_ge_atTop 1)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) zero_lt_one
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 512, hrankPos,
    eventually_logarithmicHiddenRank_cast_le_two_mul (R := R),
    eventually_positiveStrictLocalizedCanonicalMesh_le_width_pow_six hR hD,
    eventually_one_div_width_le_positiveStrictLocalizedSourceDelta D,
    hqOne, hlogAtTop.eventually (eventually_ge_atTop 1)] with
      n hn hr hrank hNcap hdeltaLower hqOne hlogOne
  dsimp only at hNcap ⊢
  let r := logarithmicHiddenRank R n
  let delta := logarithmicTailTolerance n (D + 5) / 4
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  have hdelta : 0 < delta := by
    dsimp only [delta]
    have hq := logarithmicTailTolerance_pos (by omega : 1 < n) (D + 5)
    positivity
  have hdeltaOne : delta ≤ 1 := by dsimp only [delta]; linarith
  have hN : 0 < N :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolutionChoice_pos
      n r (complexDiskLatticeEnergyThreshold n r (delta / 2))
        (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
          n r delta) 1
  have houter := one_le_rank_mul_outerFeatureTailThreshold n r delta
    (by omega : 2 ≤ n) hr hdelta hdeltaOne
  exact (tailCalibratedMeshChoice_envelope_output_le_log_powers
    n r N delta hn hr hN hrank hNcap hdelta hdeltaOne hdeltaLower houter rfl
      hlogOne).2

/-- A fixed coefficient for the `O((log n)^2)` degree estimate. -/
noncomputable def positiveStrictLocalizedDegreeLogConstant : ℝ :=
  let K₀ : ℝ := (4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) * Real.sqrt 11 * 2
  let K₁ : ℝ := Real.sqrt (40 * positiveStrictLocalizedEnvelopeLogConstant ^ 2)
  12 + 4 * (K₀ + Real.pi + 1 + 22 + K₁)

/-- A width-sized outer quantile and a logarithmic-square output quantile
force the exact scalar degree selector to have logarithmic-square growth. -/
theorem invTwoPowElevenLogDegree_meshCoefficient_le_log_sq
    (n r : ℕ) (O W : ℝ) (hn : 2 ≤ n)
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    (hWnonneg : 0 ≤ W) (hW : W ≤ (n : ℝ))
    (hO : 0 ≤ O)
    (hOcap : O ≤ Real.sqrt (40 * positiveStrictLocalizedEnvelopeLogConstant ^ 2) *
      (Real.log (n : ℝ)) ^ 2)
    (hlogOne : 1 ≤ Real.log (n : ℝ)) :
    ((invTwoPowElevenLogDegree
      (√(11 : ℝ) * Real.exp (Real.pi + O + 1) *
        √(1 + (r : ℝ) * W ^ 2)) (1 / (n : ℝ) ^ 20) + 1 : ℕ) : ℝ) ≤
      positiveStrictLocalizedDegreeLogConstant * (Real.log (n : ℝ)) ^ 2 := by
  let L := Real.log (n : ℝ)
  let K₀ : ℝ := (4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) * Real.sqrt 11 * 2
  let K₁ : ℝ := Real.sqrt (40 * positiveStrictLocalizedEnvelopeLogConstant ^ 2)
  let C : ℝ := Real.sqrt 11 * Real.exp (Real.pi + O + 1) *
    Real.sqrt (1 + (r : ℝ) * W ^ 2)
  let arg : ℝ := ((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) * C) /
    (1 / (n : ℝ) ^ 20)
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hL : 1 ≤ L := hlogOne
  have hLnonneg : 0 ≤ L := by linarith
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  have hnpow3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1))
      (by positivity : 0 ≤ (n : ℝ) ^ 3)]
  have hnpow4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : (1 : ℝ) ≤ n) 4
    simpa using hp
  have hscale : 1 + (r : ℝ) * W ^ 2 ≤ (2 * (n : ℝ) ^ 2) ^ 2 := by
    have hwsq : W ^ 2 ≤ (n : ℝ) ^ 2 := (sq_le_sq₀ hWnonneg hnpos.le).mpr hW
    have hraw : 1 + (r : ℝ) * W ^ 2 ≤ 1 + (2 * (n : ℝ)) * (n : ℝ) ^ 2 := by
      gcongr
    nlinarith
  have hsqrtScale : Real.sqrt (1 + (r : ℝ) * W ^ 2) ≤ 2 * (n : ℝ) ^ 2 := by
    calc
      Real.sqrt (1 + (r : ℝ) * W ^ 2) ≤
          Real.sqrt ((2 * (n : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hscale
      _ = 2 * (n : ℝ) ^ 2 := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hsqrtScaleOne : (1 : ℝ) ≤ Real.sqrt (1 + (r : ℝ) * W ^ 2) := by
    have hbase : (1 : ℝ) ≤ 1 + (r : ℝ) * W ^ 2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) (sq_nonneg W)]
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt hbase)
  have hsqrtEleven : (1 : ℝ) ≤ Real.sqrt 11 := by
    have hs := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 11 by norm_num)
    simpa only [Real.sqrt_one] using hs
  have hexpOne : (1 : ℝ) ≤ Real.exp (Real.pi + O + 1) := by
    have harg : (0 : ℝ) ≤ Real.pi + O + 1 := by positivity
    simpa using (Real.exp_le_exp.mpr harg)
  have hC : (1 : ℝ) ≤ C := by
    dsimp only [C]
    calc
      (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.sqrt 11 * Real.exp (Real.pi + O + 1) *
          Real.sqrt (1 + (r : ℝ) * W ^ 2) := by gcongr
  have hKraw : (1 : ℝ) ≤ (4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) := by norm_num
  have hnumerator : (1 : ℝ) ≤
      (4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) * C := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hKraw) (sub_nonneg.mpr hC)]
  have htolPos : 0 < 1 / (n : ℝ) ^ 20 := by positivity
  have htolOne : 1 / (n : ℝ) ^ 20 ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 20)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : (1 : ℝ) ≤ n) 20
    simpa using h
  have hargOne : (1 : ℝ) ≤ arg := by
    dsimp only [arg]
    apply (le_div_iff₀ htolPos).mpr
    linarith
  have hargPos : 0 < arg := by linarith
  have hK₀pos : 0 < K₀ := by dsimp only [K₀]; positivity
  have hargUpper : arg ≤ K₀ * (n : ℝ) ^ 22 * Real.exp (Real.pi + O + 1) := by
    have heq : arg =
        ((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) * C) * (n : ℝ) ^ 20 := by
      dsimp only [arg]
      field_simp
    rw [heq]
    dsimp only [C, K₀]
    calc
      ((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) *
        (Real.sqrt 11 * Real.exp (Real.pi + O + 1) *
          Real.sqrt (1 + (r : ℝ) * W ^ 2))) * (n : ℝ) ^ 20 ≤
        ((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) *
          (Real.sqrt 11 * Real.exp (Real.pi + O + 1) *
            (2 * (n : ℝ) ^ 2))) * (n : ℝ) ^ 20 := by gcongr
      _ = ((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) * Real.sqrt 11 * 2) *
          (n : ℝ) ^ 22 * Real.exp (Real.pi + O + 1) := by ring
  have hlogArg : Real.log arg ≤ K₀ + 22 * L + Real.pi + O + 1 := by
    have hupperPos : 0 < K₀ * (n : ℝ) ^ 22 * Real.exp (Real.pi + O + 1) := by
      positivity
    calc
      Real.log arg ≤ Real.log (K₀ * (n : ℝ) ^ 22 *
          Real.exp (Real.pi + O + 1)) := Real.log_le_log hargPos hargUpper
      _ = Real.log K₀ + 22 * L + Real.pi + O + 1 := by
        rw [Real.log_mul (mul_ne_zero hK₀pos.ne' (pow_ne_zero 22 hnpos.ne'))
          (Real.exp_ne_zero _),
          Real.log_mul hK₀pos.ne' (pow_ne_zero 22 hnpos.ne'),
          Real.log_pow, Real.log_exp]
        dsimp only [L]
        ring
      _ ≤ K₀ + 22 * L + Real.pi + O + 1 := by
        linarith [Real.log_le_self hK₀pos.le]
  have hdegree := invTwoPowElevenLogDegree_succ_le_absLog C (1 / (n : ℝ) ^ 20)
  have hlogNonneg : 0 ≤ Real.log arg := Real.log_nonneg hargOne
  have hbound : ((invTwoPowElevenLogDegree C (1 / (n : ℝ) ^ 20) + 1 : ℕ) : ℝ) ≤
      12 + 4 * (K₀ + 22 * L + Real.pi + O + 1) := by
    have hraw : ((invTwoPowElevenLogDegree C (1 / (n : ℝ) ^ 20) + 1 : ℕ) : ℝ) ≤
        12 + 4 * Real.log arg := by
      simpa only [arg, abs_of_nonneg hlogNonneg] using hdegree
    exact hraw.trans (by nlinarith [hlogArg])
  have hK₁nonneg : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hfinal : 12 + 4 * (K₀ + 22 * L + Real.pi + O + 1) ≤
      positiveStrictLocalizedDegreeLogConstant * L ^ 2 := by
    change 12 + 4 * (K₀ + 22 * L + Real.pi + O + 1) ≤
      (12 + 4 * (K₀ + Real.pi + 1 + 22 + K₁)) * L ^ 2
    have hOcap' : O ≤ K₁ * L ^ 2 := hOcap
    have hLLsq : L ≤ L ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : 0 ≤ L - 1)) hLnonneg]
    have hApos : 0 ≤ K₀ + Real.pi + 1 + 22 + K₁ := by positivity
    have hbasePos : 0 ≤ K₀ + Real.pi + 1 := by positivity
    have hbase := mul_le_mul_of_nonneg_left hLsq hbasePos
    calc
      12 + 4 * (K₀ + 22 * L + Real.pi + O + 1) ≤
          12 + 4 * ((K₀ + Real.pi + 1 + 22 + K₁) * L ^ 2) := by
            nlinarith [hOcap', hLLsq, hbase]
      _ ≤ (12 + 4 * (K₀ + Real.pi + 1 + 22 + K₁)) * L ^ 2 := by
        nlinarith [hLsq]
  exact hbound.trans hfinal

/-- The actual canonical Taylor degree selected by the positive-cutoff event
is eventually smaller than `n^(1/200)`.  No alternative degree schedule or
conditional rate hypothesis is used. -/
theorem eventually_positiveStrictLocalizedCanonicalDegree_le_twoHundredthPower
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let delta := logarithmicTailTolerance n (D + 5) / 4
      ((generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20) + 1 : ℕ) : ℝ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 200) := by
  let K := positiveStrictLocalizedDegreeLogConstant
  have hK : 0 ≤ K := by
    dsimp only [K, positiveStrictLocalizedDegreeLogConstant]
    positivity
  have hsmall :=
    ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 200)).comp_tendsto
        tendsto_natCast_atTop_atTop).const_mul_left K
  have hrankPos := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_ge_atTop 1)
  have hqOne := eventually_logarithmicTailTolerance_lt
    (by linarith : 0 < D + 5) zero_lt_one
  have hlogAtTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.eventuallyLE, eventually_ge_atTop 512, hrankPos,
    eventually_logarithmicHiddenRank_cast_le_two_mul (R := R),
    eventually_one_div_width_le_positiveStrictLocalizedSourceDelta D,
    eventually_positiveStrictLocalizedOutputThreshold_le_log_sq hR hD,
    hqOne, hlogAtTop.eventually (eventually_ge_atTop 1)] with
      n hsmall hn hr hrank hdeltaLower hOcap hqOne hlogOne
  dsimp only at hOcap ⊢
  let r := logarithmicHiddenRank R n
  let delta := logarithmicTailTolerance n (D + 5) / 4
  let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
    n r delta 1
  let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
    (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
    (complexDiskLatticeEnergyThreshold n r (delta / 2))
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
  let O := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
    n N H delta
  let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
    n r delta
  have hdelta : 0 < delta := by
    dsimp only [delta]
    have hq := logarithmicTailTolerance_pos (by omega : 1 < n) (D + 5)
    positivity
  have hdeltaOne : delta ≤ 1 := by dsimp only [delta]; linarith
  have hcaps := tailCalibratedMeshChoice_energy_outer_caps n r delta
    (by omega : 20 ≤ n) hr hrank hdelta hdeltaOne hdeltaLower
  have hWnonneg : 0 ≤ W := Real.sqrt_nonneg _
  have hOnonneg : 0 ≤ O := Real.sqrt_nonneg _
  have hdegree :
      ((generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20) + 1 : ℕ) : ℝ) ≤
        K * (Real.log (n : ℝ)) ^ 2 := by
    simpa only [K, generalDeltaStrictTailDegree,
      initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree,
      initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree] using
      invTwoPowElevenLogDegree_meshCoefficient_le_log_sq n r O W
        (by omega : 2 ≤ n) hrank hWnonneg hcaps.2 hOnonneg hOcap hlogOne
  have hsubpower : K * (Real.log (n : ℝ)) ^ 2 ≤
      (n : ℝ) ^ ((1 : ℝ) / 200) := by
    have hleft : 0 ≤ K * (Real.log (n : ℝ)) ^ 2 := by positivity
    have hright : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 200) := by positivity
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hleft,
      abs_of_nonneg hright, Real.rpow_two] using hsmall
  exact hdegree.trans hsubpower

/-- The explicit positive-cutoff high-source radius itself now obeys the
subpower cap required by the scheduled covariance-shell transfer. -/
theorem eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let W := fullEntryGaussianOuterThreshold n r q
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      initializationStrictHighFiniteRankGaussianSourceRadius r M W (q / 4) ≤
        (n : ℝ) ^ ((1 : ℝ) / 40) :=
  eventually_scheduledFiniteRankGaussianSourceRadius_le_fortiethPower_of_degree
    hR hD (eventually_positiveStrictLocalizedCanonicalDegree_le_twoHundredthPower hR hD)

/-- The exact canonical degree is at most a logarithm of its explicit
radius-seven Cauchy coefficient.  This removes the natural-number ceiling
without replacing the selected degree by a different schedule. -/
theorem generalDeltaStrictTailDegree_succ_le_explicitLog
    (n r : ℕ) (delta D tolerance : ℝ) :
    let N := initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
      n r delta D
    let H := initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
      (complexDiskLatticeNodeThreshold r 7 N (delta / 2))
      (complexDiskLatticeEnergyThreshold n r (delta / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)
    let O := initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold
      n N H delta
    let W := initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
      n r delta
    ((generalDeltaStrictTailDegree n r delta D tolerance + 1 : ℕ) : ℝ) ≤
      12 + 4 * |Real.log
        (((4 : ℝ) ^ 11 * ((11 : ℕ).factorial : ℝ) *
          (√(11 : ℝ) * Real.exp (Real.pi + O + D) *
            √(1 + (r : ℝ) * W ^ 2))) / tolerance)| := by
  dsimp only
  simpa only [generalDeltaStrictTailDegree,
    initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoiceLogDegree,
    initializationComplexDiskLatticeFullHiddenOuterFeatureMeshResolvedLogDegree] using
    invTwoPowElevenLogDegree_succ_le_absLog
      (√(11 : ℝ) * Real.exp
        (Real.pi +
          initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n
            (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
              n r delta D)
            (initializationComplexDiskLatticeFullHiddenEnvelope n 7
              (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
                n r delta D)
              (complexDiskLatticeNodeThreshold r 7
                (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedMeshChoice
                  n r delta D) (delta / 2))
              (complexDiskLatticeEnergyThreshold n r (delta / 2))
              (initializationComplexDiskLatticeFullHiddenBiasThreshold n r delta)) delta + D) *
        √(1 + (r : ℝ) *
          (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold
            n r delta) ^ 2)) tolerance

#print axioms tailCalibratedMeshChoice_fullHiddenEnvelope_le_node_add_one_add_bias
#print axioms one_le_rank_mul_outerFeatureTailThreshold
#print axioms generalDeltaStrictTailDegree_succ_le_explicitLog
#print axioms tailCalibratedMeshChoice_outputThreshold_le_nodeBiasLog
#print axioms eventually_positiveStrictLocalizedCanonicalEnvelope_le_node_add_one_add_bias
#print axioms tailCalibratedMeshChoice_cast_le_width_pow_six_of_quantileCaps
#print axioms tailCalibratedMeshChoice_energy_outer_caps
#print axioms eventually_one_div_width_le_positiveStrictLocalizedSourceDelta
#print axioms eventually_positiveStrictLocalizedCanonicalMesh_le_width_pow_six
#print axioms card_complexDiskLatticeMesh_seven_le_sixteen_width_pow_twelve
#print axioms tailCalibratedMeshChoice_three_logs_le_log_width
#print axioms tailCalibratedMeshChoice_envelope_output_le_log_powers
#print axioms eventually_positiveStrictLocalizedOutputThreshold_le_log_sq
#print axioms invTwoPowElevenLogDegree_meshCoefficient_le_log_sq
#print axioms eventually_positiveStrictLocalizedCanonicalDegree_le_twoHundredthPower
#print axioms eventually_positiveStrictLocalizedHighSourceRadius_le_fortiethPower

end

end MMNNTrain
