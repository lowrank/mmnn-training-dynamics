import MMNNTrain.InitializationPositiveStrictLocalizedFineUnconditionalCovarianceTail
import MMNNTrain.InitializationStrictLocalizedCovarianceFineReferenceGaussianTail

/-!
# Positive-cutoff frozen-reference Gaussian tail

The positive-cutoff shrinking environment shell is measurable and has an
unconditional ten-tolerance failure bound. Conditional Gaussian integration
on that shell costs one further inverse-logarithmic tolerance.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The positive-cutoff frozen-reference Gaussian complement norm is small
outside an eleven-tolerance event. The strict-high and comparison components
of the actual field are not included. -/
theorem eventually_measure_positiveFineStrictReferenceGaussianTail_le_elevenLogTail
    (target : RealTrigPolynomial) (Dnet : ℕ)
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
          target n r M (etaKick n r expansion) tau (2 / 3)) ≤
        ENNReal.ofReal (11 * logarithmicTailTolerance n D) := by
  have hmeas := measurableSet_strictLocalizedCovarianceFineShrinkingEnvironmentShell
    target Dnet R D
  have hcov := eventually_fineShrinkingEnvironmentShell_covariance_le_inverseLogSq
    target Dnet hR hD
  have hshell := eventually_measure_positiveFineShrinkingEnvironmentShell_failure_le_tenLogTail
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
  let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent (D + 4) 1 1)
  let κ := logarithmicTailTolerance n 2 / 64
  let E := strictLocalizedCovarianceFineShrinkingEnvironmentShell target Dnet R D n
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let A := initializationPostFirstKickStrictReferenceCandidateComplementNormTailEvent
    target n r M (etaKick n r expansion) tau (2 / 3)
  let G : Set (InitializationCoordinate n r → ℝ) :=
    {z | initializationActualStrictEnvironmentHigh M tau z ∈ E}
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
      target hn0 (etaKick n r expansion) tau κ hκ hκsmall E
        (by simpa only [E] using hmeas n)
        (by intro e high heh; exact hcov e high heh)
  have houtside : μ Gᶜ ≤ ENNReal.ofReal (10 * logarithmicTailTolerance n D) := by
    simpa only [μ, G, E, M, tau, r, q, Set.compl_ofPred] using hshell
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

#print axioms eventually_measure_positiveFineStrictReferenceGaussianTail_le_elevenLogTail

end

end MMNNTrain
