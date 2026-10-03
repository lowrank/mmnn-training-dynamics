import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedFrozenAtlasFullScoreNode
import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentScoreFamilyComparison
import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScaledFactorialScoreComparisonErrorEnvelope
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordScoreEnergySplice

/-!
# Literal versus frozen compactified-score norm

The scalar scaled-factorial Taylor comparison controls every hidden-output
coordinate. Its Euclidean loss is exactly the square root of the width.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The full frozen score, viewed in the Euclidean row space. -/
def initializationCompactifiedFrozenFullScoreEuclidean (n r M : ℕ)
    (target : ℝ → ℝ) (p : CompactifiedChordEndpoint)
    (z : InitializationCoordinate n r → ℝ) : EuclideanSpace ℝ (Fin r) :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm
    (initializationCompactifiedFrozenFullScore n r M target p z)

/-- Coordinatewise error at most `ε` implies Euclidean error at most `√r ε`. -/
theorem norm_actualCompactifiedScore_sub_frozen_le_of_coordinate_bound
    {n r M : ℕ} (z : InitializationCoordinate n r → ℝ) (target : ℝ → ℝ)
    (p : CompactifiedChordEndpoint) {ε : ℝ} (hε : 0 ≤ ε)
    (hcoordinate : ∀ i : Fin r,
      |initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2 i -
        initializationCompactifiedFrozenFullScore n r M target p z i| ≤ ε) :
    ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2 -
      initializationCompactifiedFrozenFullScoreEuclidean n r M target p z‖ ≤
        Real.sqrt (r : ℝ) * ε := by
  have hnormsq :
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2 -
        initializationCompactifiedFrozenFullScoreEuclidean n r M target p z‖ ^ 2 ≤
          (r : ℝ) * ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin r, ‖(initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2 -
        initializationCompactifiedFrozenFullScoreEuclidean n r M target p z) i‖ ^ 2 ≤
          ∑ _i : Fin r, ε ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by
              simpa only [PiLp.sub_apply,
                initialHiddenKickCompactifiedChordScoreEuclideanVector_apply,
                initializationCompactifiedFrozenFullScoreEuclidean, EuclideanSpace.equiv,
                PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
                using hcoordinate i) 2
      _ = (r : ℝ) * ε ^ 2 := by simp
  have hright : 0 ≤ Real.sqrt (r : ℝ) * ε :=
    mul_nonneg (Real.sqrt_nonneg _) hε
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg r), norm_nonneg
    (initialHiddenKickCompactifiedChordScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        p.1.1 p.1.2 -
      initializationCompactifiedFrozenFullScoreEuclidean n r M target p z)]

/-- On the scaled-factorial event, the literal compactified score differs
from the full frozen score by at most `√r` times the scalar Taylor envelope. -/
theorem norm_actualCompactifiedScore_sub_frozen_le_of_scaledFactorialGood
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial)
    (p : CompactifiedChordEndpoint) {L : ℝ} (z : InitializationCoordinate n r → ℝ)
    (hn : n ≠ 0) (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (hfrequency : ∀ k, |(decodeInitialization z).1.innerFrequency k| ≤ 1) :
    ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2 -
      initializationCompactifiedFrozenFullScoreEuclidean n r M target.eval p z‖ ≤
        Real.sqrt (r : ℝ) *
          initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H (B + target.coefficientSum) 1 := by
  let v := outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
    n r r p.1.1 p.1.2
  let ε := initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
    n r M A L W H (B + target.coefficientSum) 1
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL
  have hcenter0 : 0 ≤ ((n : ℝ) + 1) * H := le_trans (by norm_num) hcenter
  have hR0 : 0 ≤ B + target.coefficientSum :=
    add_nonneg hB target.coefficientSum_nonneg
  have hε : 0 ≤ ε := by
    unfold ε initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
      initializationScoreComparisonErrorOfTail
      initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail
      initializationFullEntryHiddenTaylorPhaseTail
    positivity
  apply norm_actualCompactifiedScore_sub_frozen_le_of_coordinate_bound z target.eval p hε
  intro i
  have hsection : ∀ j : Fin r, ∀ u ∈ Icc (-1 : ℝ) 1,
      |v (outerWeightMatrixEnvironmentTuple n r z) j u| ≤ 1 := by
    intro j u _
    simp only [v, outerWeightMatrixEnvironmentCompactifiedChordSectionFamily]
    rw [outerWeightMatrixEnvironmentCompactifiedChordSection_apply p.1.1 p.1.2 z]
    exact abs_innerKernelCompactifiedChord_le_one (decodeInitialization z).1
      (Nat.pos_of_ne_zero hn)
      hfrequency p.1.1 p.1.2 u
  have hraw :=
    abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_scaledFactorialCandidate_le
      B A W H (B + target.coefficientSum) 1 hL hcenter hW
      hR0 hz M target.eval v
      (fun j : Fin r ↦ j) target.continuous_eval
      (fun e j ↦ continuous_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
        n r r p.1.1 p.1.2 e j)
      (fun u hu ↦
        fullEntryEvent_abs_initialResidualOffset_le_target_envelope B A W H z hz.1
          target.eval (fun s ↦ by
            simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
              target.norm_eval_le_coefficient_sum s) u)
      hsection i
  have henvelope :=
    fullEntryEvent_initializationScoreComparisonErrorOfTail_le_scaledFactorialCauchyEnvelope
      B A W H (B + target.coefficientSum) 1 hA hW hH
      hR0 (by norm_num) hL z hz.1 M
  have hraw' := hraw.trans henvelope
  have hcov : initializationCoordinateCovectorFamily (fun j : Fin r ↦ j) =
      (fun j ↦ Pi.single j (1 : ℝ)) := by
    funext j k
    by_cases h : k = j
    · subst k
      simp [initializationCoordinateCovectorFamily]
    · simp [initializationCoordinateCovectorFamily, h]
  simpa only [v, ε, initializationEnvironmentDependentActualScore_eq_compactifiedChordScore,
    initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily,
    initializationCompactifiedFrozenFullScore,
    initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamilyWithCovectors,
    hcov] using hraw'

/-- The norm of the literal score is at least the frozen norm minus the
Euclidean Taylor error, with no probabilistic premise. -/
theorem norm_actualCompactifiedScore_ge_frozen_sub_scaledFactorialEnvelope
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial)
    (p : CompactifiedChordEndpoint) {L : ℝ} (z : InitializationCoordinate n r → ℝ)
    (hn : n ≠ 0) (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (hfrequency : ∀ k, |(decodeInitialization z).1.innerFrequency k| ≤ 1) :
    ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2‖ ≥
      ‖initializationCompactifiedFrozenFullScoreEuclidean n r M target.eval p z‖ -
        Real.sqrt (r : ℝ) *
          initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H (B + target.coefficientSum) 1 := by
  have h := norm_actualCompactifiedScore_sub_frozen_le_of_scaledFactorialGood
    B A W H M target p z hn hL hcenter hB hA hW hH hz hfrequency
  let actual := initialHiddenKickCompactifiedChordScoreEuclideanVector
    (nonAmplitudeEnvironmentTuple n r z) target.eval
    (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
      p.1.1 p.1.2
  let frozen := initializationCompactifiedFrozenFullScoreEuclidean n r M target.eval p z
  have htriangle : ‖frozen‖ ≤ ‖actual - frozen‖ + ‖actual‖ := by
    calc
      ‖frozen‖ = ‖(frozen - actual) + actual‖ := by simp
      _ ≤ ‖frozen - actual‖ + ‖actual‖ := norm_add_le _ _
      _ = ‖actual - frozen‖ + ‖actual‖ := by rw [norm_sub_rev]
  change ‖actual‖ ≥ ‖frozen‖ - _
  linarith

#print axioms norm_actualCompactifiedScore_sub_frozen_le_of_coordinate_bound
#print axioms norm_actualCompactifiedScore_sub_frozen_le_of_scaledFactorialGood
#print axioms norm_actualCompactifiedScore_ge_frozen_sub_scaledFactorialEnvelope

end

end MMNNTrain
