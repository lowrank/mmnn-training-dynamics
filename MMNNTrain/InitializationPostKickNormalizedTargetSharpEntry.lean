import MMNNTrain.InitializationPostKickMixedKernelSharpEnergyEvent

/-!
# Sharp post-kick entry energy for a normalized target

The manuscript normalizes the target in source `L²`.  The target/bias part of
the exact post-kick residual therefore costs its actual Hilbert norm, rather
than the generally larger sum of absolute Fourier coefficients.
-/

namespace MMNNTrain

open Filter Set

noncomputable section

namespace RealTrigPolynomial

/-- The manuscript's unit population norm gives the unit Hilbert norm used
by the sharp entry-energy calculation. -/
theorem norm_evalL2_eq_one_of_populationNormSq_eq_one
    (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) : ‖target.evalL2‖ = 1 := by
  have hsq : ‖target.evalL2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, target.evalL2_inner_self_eq_populationNormSq]
    exact htarget
  nlinarith [norm_nonneg target.evalL2]

/-- Full entry controls the amplitude-free offset by the output-bias cap and
the exact target `L²` norm. -/
theorem norm_initialResidualL2Offset_le_fullEntry_add_targetNorm
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target‖ ≤
      B + ‖target.evalL2‖ := by
  have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hz
  rw [initialResidualL2Offset]
  calc
    ‖initialOutputBiasFromEnvironment (nonAmplitudeEnvironmentTuple n r z) • oneL2 -
        target.evalL2‖ ≤
      ‖initialOutputBiasFromEnvironment (nonAmplitudeEnvironmentTuple n r z) • oneL2‖ +
        ‖target.evalL2‖ := norm_sub_le _ _
    _ = |(decodeInitialization z).2.outputBias| * ‖oneL2‖ + ‖target.evalL2‖ := by
      rw [initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple, norm_smul,
        Real.norm_eq_abs]
    _ ≤ B + ‖target.evalL2‖ := by
      have hmul : |(decodeInitialization z).2.outputBias| * ‖oneL2‖ ≤ B := by
        calc
        |(decodeInitialization z).2.outputBias| * ‖oneL2‖ ≤
            |(decodeInitialization z).2.outputBias| * 1 :=
          mul_le_mul_of_nonneg_left norm_oneL2_le_one (abs_nonneg _)
        _ = |(decodeInitialization z).2.outputBias| := by ring
        _ ≤ B := houtput.1
      exact add_le_add hmul (le_refl _)

/-- The literal target/bias part meets the sharp `9/8` entry budget for a
unit-`L²` target and an output-bias cap at most `1/8`. -/
theorem norm_initializationPostFirstKickTargetBiasResidual_le_of_normalized
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (hB : B ≤ 1 / 8) (htarget : ‖target.evalL2‖ ≤ 1)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    ‖initializationPostFirstKickTargetBiasResidual target z‖ ≤ 9 / 8 := by
  have hraw := target.norm_initialResidualL2Offset_le_fullEntry_add_targetNorm
    B A W H z hz
  have heq : initializationPostFirstKickTargetBiasResidual target z =
      initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target := by
    unfold initializationPostFirstKickTargetBiasResidual initialResidualL2Offset
    rw [initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple]
  rw [heq]
  linarith

end RealTrigPolynomial

/-- The scheduled shared Gaussian output-bias cap eventually fits the sharp
`1/8` target/bias allocation. -/
theorem eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_one_eighth
    {R D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n D) ≤ 1 / 8 := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards
    [eventually_fullEntryGaussianTrainableThreshold_le_four_div_quarter hD,
      hpow.eventually (eventually_ge_atTop 32), eventually_ge_atTop (1 : ℕ)]
      with n hB hpow hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpowpos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnpos _
  calc
    fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
        (logarithmicTailTolerance n D) ≤ 4 / (n : ℝ) ^ (1 / 4 : ℝ) := hB
    _ ≤ 1 / 8 := (div_le_iff₀ hpowpos).mpr (by nlinarith)

/-- A normalized target removes the coefficient-sum restriction from the
mixed-kernel sharp-entry theorem. The mixed-kernel cap remains an event input. -/
theorem initializedMMNNPostEntryLoss_zero_le_two_of_mem_mixedKernelSharpEnergyEvent_normalized
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (B W expansion etaInfinity residualCap kappa : ℝ)
    (hB : B ≤ 1 / 8) (htarget : ‖target.evalL2‖ ≤ 1)
    (hkappa : 0 ≤ kappa)
    (hamplitudeScale :
      |etaKick n r expansion| * (n : ℝ) * kappa * residualCap ≤ 1 / 16)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickMixedKernelSharpEnergyEvent target n r
      B W expansion residualCap kappa)
    (hbias :
      ‖initializationPostFirstKickOutputBiasCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16) :
    initializedMMNNPostEntryLoss target (etaKick n r expansion) etaInfinity z 0 ≤ 2 := by
  have hentry : z ∈ fullEntryEvent n r B B W B := hz.1.1
  have htargetBias :
      ‖initializationPostFirstKickTargetBiasResidual target z‖ ≤ 9 / 8 :=
    target.norm_initializationPostFirstKickTargetBiasResidual_le_of_normalized
      B B W B hB htarget z hentry
  have hinitialized :
      ‖initializationPostFirstKickOutputInitialAmplitudeField target
        (etaKick n r expansion) z‖ ≤ 3 / 4 := le_of_not_gt hz.1.2
  have hamplitude :=
    norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_uniform_mixedKernel
      hn target expansion z hkappa hz.2.2
  have hamplitude' :
      ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤ 1 / 16 := by
    calc
      _ ≤ |etaKick n r expansion| * (n : ℝ) * kappa *
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ := hamplitude
      _ ≤ |etaKick n r expansion| * (n : ℝ) * kappa * residualCap := by
        gcongr
        exact hz.2.1
      _ ≤ 1 / 16 := hamplitudeScale
  apply initializedMMNNPostEntryLoss_zero_le_two_of_component_norms
    target hn (etaKick n r expansion) etaInfinity z htargetBias hinitialized
  linarith

/-- At logarithmic rank, the shared trainable quantile and the exact bias
correction supply both deterministic sharp-entry allocations for a normalized
target. The mixed-kernel cap and its probability still require proof. -/
theorem eventually_initializedMMNNPostEntryLoss_zero_le_two_of_normalized_mixedKernelEvent
    (target : RealTrigPolynomial) {R D lambda : ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (htarget : ‖target.evalL2‖ ≤ 1)
    (residualCap kappa : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n D
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ lambda
      0 ≤ kappa n →
      |etaKick n r expansion| * (n : ℝ) * kappa n * residualCap n ≤ 1 / 16 →
      ∀ etaInfinity z,
        z ∈ initializationPostKickMixedKernelSharpEnergyEvent target n r
          B W expansion (residualCap n) (kappa n) →
        initializedMMNNPostEntryLoss target (etaKick n r expansion)
          etaInfinity z 0 ≤ 2 := by
  have hbias := eventually_fullEntryEvent_norm_outputBiasCorrection_le_one_sixteenth
    target hR hD (lambda := lambda)
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_one_eighth
    (R := R) hD
  filter_upwards [hbias, hB, eventually_ge_atTop (1 : ℕ)]
    with n hbias hB hn
  dsimp only at hbias hB ⊢
  intro hkappa hamplitudeScale etaInfinity z hz
  exact initializedMMNNPostEntryLoss_zero_le_two_of_mem_mixedKernelSharpEnergyEvent_normalized
    target (by omega : n ≠ 0) _ _ _ _ _ _ hB htarget hkappa
      hamplitudeScale hz (hbias z hz.1.1)

#print axioms RealTrigPolynomial.norm_initialResidualL2Offset_le_fullEntry_add_targetNorm
#print axioms RealTrigPolynomial.norm_evalL2_eq_one_of_populationNormSq_eq_one
#print axioms RealTrigPolynomial.norm_initializationPostFirstKickTargetBiasResidual_le_of_normalized
#print axioms eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_one_eighth
#print axioms initializedMMNNPostEntryLoss_zero_le_two_of_mem_mixedKernelSharpEnergyEvent_normalized
#print axioms eventually_initializedMMNNPostEntryLoss_zero_le_two_of_normalized_mixedKernelEvent

end

end MMNNTrain
