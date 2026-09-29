import MMNNTrain.InitializationStrictLocalizedCovarianceFineShrinkingShell
import MMNNTrain.InitializationPostKickSharpEntryGaussianScalarSchedule

/-!
# Unconditional Gaussian reference tail on the shrinking fine shell

The Borel shrinking shell permits conditional Gaussian integration.  Its
reference-field failure is power-small, while leaving the shell costs ten
inverse-logarithmic tolerances.  This does not yet bound the strict-high or
actual/reference comparison components of the complete initialized field.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The canonical Gaussian charge at covariance `(log n)⁻²/64` is absorbed
by any fixed inverse-logarithmic tolerance. -/
theorem eventually_fineShrinkingGaussianCharge_le_logarithmicTailTolerance
    (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-(1 / (200 * Real.sqrt (logarithmicTailTolerance n 2 / 64)))) ≤
        logarithmicTailTolerance n D := by
  have hsmallBase :
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ D) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 25)) :=
    (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0 : ℝ) < 1 / 25)).comp_tendsto
      tendsto_natCast_atTop_atTop
  filter_upwards [hsmallBase.eventuallyLE, eventually_ge_atTop 3] with n hsmall hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast
    (show 1 < n by omega))
  let L := Real.log (n : ℝ)
  let P := (n : ℝ) ^ ((1 : ℝ) / 25)
  have hP : 0 < P := Real.rpow_pos_of_pos hnpos _
  have hLpow : 0 < L ^ D := Real.rpow_pos_of_pos hlog _
  have hpow : L ^ D ≤ P := by
    calc
      L ^ D ≤ |L ^ D| := le_abs_self _
      _ ≤ |P| := by simpa only [L, P, Real.norm_eq_abs] using hsmall
      _ = P := abs_of_pos hP
  have hroot : Real.sqrt (logarithmicTailTolerance n 2 / 64) = 1 / (8 * L) := by
    have heq : logarithmicTailTolerance n 2 / 64 = (1 / (8 * L)) ^ 2 := by
      dsimp only [logarithmicTailTolerance, L]
      rw [Real.rpow_neg hlog.le, ← one_div, Real.rpow_two]
      field_simp
      ring
    rw [heq, Real.sqrt_sq_eq_abs, abs_of_pos (by positivity : 0 < 1 / (8 * L))]
  have hexp : Real.exp (-(1 / (200 * Real.sqrt
      (logarithmicTailTolerance n 2 / 64)))) = 1 / P := by
    rw [hroot]
    have harg : -(1 / (200 * (1 / (8 * L)))) = -(L / 25) := by
      field_simp
      ring
    rw [harg]
    dsimp only [P]
    rw [one_div, ← Real.rpow_neg hnpos.le, Real.rpow_def_of_pos hnpos]
    congr 1
    ring
  rw [hexp]
  dsimp only [logarithmicTailTolerance]
  rw [Real.rpow_neg hlog.le, ← one_div]
  change 1 / P ≤ 1 / L ^ D
  exact one_div_le_one_div_of_le hLpow hpow

/-- The unconditional frozen-reference Gaussian norm tail is inverse-log
small on the zero-cutoff schedule.  The actual field's other components are
not included in this statement. -/
theorem eventually_measure_fineStrictReferenceGaussianTail_le_elevenLogTail
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20)
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
          target n r M (etaKick n r expansion) 0 (2 / 3)) ≤
        ENNReal.ofReal (11 * logarithmicTailTolerance n D) := by
  have hmeas := measurableSet_strictLocalizedCovarianceFineShrinkingEnvironmentShell
    target Dnet R D
  have hcov := eventually_fineShrinkingEnvironmentShell_covariance_le_inverseLogSq
    target Dnet hR hD
  have hshell := eventually_measure_fineShrinkingEnvironmentShell_failure_le_tenLogTail
    target Dnet hR hD
  have hcharge := eventually_fineShrinkingGaussianCharge_le_logarithmicTailTolerance D
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 3, hcov, hshell, hcharge, hlog] with
    n hn hcov hshell hcharge hlog
  dsimp only at hcov hshell ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20)
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let κ := logarithmicTailTolerance n 2 / 64
  let E := strictLocalizedCovarianceFineShrinkingEnvironmentShell target Dnet R D n
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let A := initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
    target n r M (etaKick n r expansion) 0 (2 / 3)
  let G : Set (InitializationCoordinate n r → ℝ) :=
    {z | initializationActualStrictEnvironmentHigh M 0 z ∈ E}
  have hn0 : n ≠ 0 := by omega
  have hκ : 0 < κ := div_pos (logarithmicTailTolerance_pos (by omega) 2)
    (by norm_num)
  have hκsmall : κ ≤ 1 / 64 := by
    have hδ : logarithmicTailTolerance n 2 ≤ 1 := by
      dsimp only [logarithmicTailTolerance]
      have hp : 1 ≤ (Real.log (n : ℝ)) ^ (2 : ℝ) := by
        have hsq : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
        simpa only [Real.rpow_two] using hsq
      rw [Real.rpow_neg (by linarith : 0 ≤ Real.log (n : ℝ)), ← one_div]
      exact (div_le_iff₀ (by positivity : 0 < (Real.log (n : ℝ)) ^ (2 : ℝ))).2
        (by simpa using hp)
    dsimp only [κ]
    linarith
  have href : μ (A ∩ G) ≤
      ENNReal.ofReal (Real.exp (-(1 / (200 * Real.sqrt κ)))) := by
    exact measure_initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent_inter_environmentHigh_le_canonical
      target hn0 (etaKick n r expansion) 0 κ hκ hκsmall E
        (by simpa only [E] using hmeas n)
        (by intro e high heh; exact hcov e high heh)
  have houtside : μ Gᶜ ≤ ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
    simpa only [μ, G, E, M, r, q, Set.compl_ofPred] using hshell
  have hδ : 0 ≤ logarithmicTailTolerance n D :=
    (logarithmicTailTolerance_pos (by omega) D).le
  have htotal : 10 * logarithmicTailTolerance n D +
      Real.exp (-(1 / (200 * Real.sqrt κ))) ≤
        11 * logarithmicTailTolerance n D := by
    have hcharge' : Real.exp (-(1 / (200 * Real.sqrt κ))) ≤
        logarithmicTailTolerance n D := by simpa only [κ] using hcharge
    linarith
  have hsubset : A ⊆ (A ∩ G) ∪ Gᶜ := by
    intro z hz
    by_cases hG : z ∈ G
    · exact Or.inl ⟨hz, hG⟩
    · exact Or.inr hG
  calc
    μ A ≤ μ ((A ∩ G) ∪ Gᶜ) := measure_mono hsubset
    _ ≤ μ (A ∩ G) + μ Gᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(1 / (200 * Real.sqrt κ)))) +
        ENNReal.ofReal (10 * logarithmicTailTolerance n D) := add_le_add href houtside
    _ = ENNReal.ofReal (10 * logarithmicTailTolerance n D +
        Real.exp (-(1 / (200 * Real.sqrt κ)))) := by
      rw [add_comm, ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (11 * logarithmicTailTolerance n D) :=
      ENNReal.ofReal_le_ofReal htotal

/-- The same fine shell gives the exact localized ridge-energy event needed
by the half-ridge splice. Its Gaussian charge is one inverse-log tolerance;
the ten-tolerance shell-selection failure remains a separate ledger term. -/
theorem eventually_measure_fineStrictReferenceHalfRidgeEnergyTail_le_logarithmicTailTolerance
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20)
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      let covarianceBound := logarithmicTailTolerance n 2 / 64
      let environmentShell :=
        strictLocalizedCovarianceFineShrinkingEnvironmentShell target Dnet R D n
      ∃ hcovarianceBound : 0 < covarianceBound,
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementCovarianceResolventEnergyEvent
            (n := n) (r := r) (M := M)
            (fun (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) ↦
              initializationPostFirstKickStrictReferenceCandidateFeatureMap
                (n := n) (r := r) target (etaKick n r expansion) e high)
            0 (sharpEntryReferenceRidge covarianceBound / 2)
              (div_pos (Real.sqrt_pos.2 hcovarianceBound) (by norm_num))
              (sharpEntryReferenceHalfRidgeEnergyThreshold covarianceBound) ∩
            {z | initializationActualStrictEnvironmentHigh (n := n) (r := r) M 0 z ∈
              environmentShell}) ≤
          ENNReal.ofReal (logarithmicTailTolerance n D) := by
  have hmeas := measurableSet_strictLocalizedCovarianceFineShrinkingEnvironmentShell
    target Dnet R D
  have hcov := eventually_fineShrinkingEnvironmentShell_covariance_le_inverseLogSq
    target Dnet hR hD
  have hcharge := eventually_fineShrinkingGaussianCharge_le_logarithmicTailTolerance D
  have hsmall := eventually_logarithmicTailTolerance_lt
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [eventually_ge_atTop 3, hcov, hcharge, hsmall] with
    n hn hcov hcharge hsmall
  dsimp only at hcov ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let M := generalDeltaStrictTailDegree n r q 1 (1 / (n : ℝ) ^ 20)
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let covarianceBound := logarithmicTailTolerance n 2 / 64
  let environmentShell := strictLocalizedCovarianceFineShrinkingEnvironmentShell
    target Dnet R D n
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energyTail := initializationActualStrictComplementCovarianceResolventEnergyEvent
    (n := n) (r := r) (M := M)
    (fun (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) ↦
      initializationPostFirstKickStrictReferenceCandidateFeatureMap
        (n := n) (r := r) target (etaKick n r expansion) e high)
    0 (sharpEntryReferenceRidge covarianceBound / 2)
      (div_pos (Real.sqrt_pos.2 (div_pos
        (logarithmicTailTolerance_pos (by omega) 2) (by norm_num))) (by norm_num))
      (sharpEntryReferenceHalfRidgeEnergyThreshold covarianceBound)
  let environmentEvent := {z | initializationActualStrictEnvironmentHigh
    (n := n) (r := r) M 0 z ∈ environmentShell}
  have hn0 : n ≠ 0 := by omega
  have hnlarge : 1 < n := by omega
  have hcovarianceBound : 0 < covarianceBound := by
    dsimp only [covarianceBound]
    exact div_pos (logarithmicTailTolerance_pos hnlarge 2) (by norm_num)
  have hcovarianceSmall : covarianceBound ≤ 1 / 256 := by
    dsimp only [covarianceBound]
    nlinarith
  have htail : μ (energyTail ∩ environmentEvent) ≤ ENNReal.ofReal
      (Real.exp (-(1 / (200 * sharpEntryReferenceRidge covarianceBound)))) := by
    simpa only [μ, energyTail, environmentEvent] using
      measure_initializationPostFirstKickStrictReferenceCandidate_energyTail_inter_environmentHigh_le_halfRidge_canonical
        target (n := n) (r := r) (M := M) hn0 (etaKick n r expansion) 0 covarianceBound
        hcovarianceBound hcovarianceSmall environmentShell
        (by simpa only [environmentShell] using hmeas n)
        (by intro e high he; exact hcov e high he)
  have hcharge' : Real.exp (-(1 / (200 * sharpEntryReferenceRidge covarianceBound))) ≤
      logarithmicTailTolerance n D := by
    simpa only [covarianceBound, sharpEntryReferenceRidge] using hcharge
  refine ⟨hcovarianceBound, ?_⟩
  simpa only [μ, energyTail, environmentEvent, r, q, M, expansion, covarianceBound,
    environmentShell] using
      htail.trans (ENNReal.ofReal_le_ofReal hcharge')

#print axioms eventually_fineShrinkingGaussianCharge_le_logarithmicTailTolerance
#print axioms eventually_measure_fineStrictReferenceGaussianTail_le_elevenLogTail
#print axioms
  eventually_measure_fineStrictReferenceHalfRidgeEnergyTail_le_logarithmicTailTolerance

end

end MMNNTrain
