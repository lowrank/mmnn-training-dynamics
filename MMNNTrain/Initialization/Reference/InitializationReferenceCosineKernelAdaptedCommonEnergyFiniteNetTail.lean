import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedExactScoreFiniteNetTail
import MMNNTrain.Initialization.Reference.InitializationReferenceCosineKernelAdaptedCommonEnergyScoreTail

/-!
Finite-grid closure of the manuscript-faithful kernel-adapted common-energy
score tail.  Each grid node retains its measurable environment event, exact
adapted singular margin, and common-energy upper-tail charge.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The exact-score radius after moving to an endpoint-grid node. -/
def kernelAdaptedCommonEnergyFiniteNetRadius {n r : ℕ} (N : ℕ)
    (B A W : ℝ) (target : RealTrigPolynomial) (scoreRadius : ℝ) : ℝ :=
  scoreRadius + Real.sqrt (r : ℝ) *
    ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N)

/-- The fixed-node charge in the kernel-adapted common-energy route. -/
def kernelAdaptedCommonEnergyNodeFailureCharge
    {n r : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial)
    (E : Set (NonAmplitudeEnvironment n r))
    (covarianceRadius envelopeRadius sigma coefficientRadius scoreThreshold : ℝ)
    (energyUpperFailure : ℝ≥0∞) : ℝ≥0∞ :=
  (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r) Eᶜ +
    (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
      ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * coefficientRadius)) ^ 5) + energyUpperFailure +
    ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
      (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
    (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
      ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
        (scoreThreshold + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
          n r M A W H (B + target.coefficientSum) 1)))) ^ 5

/-- Gridwise measurable environment events, adapted singular margins, and
common-energy upper tails imply a uniform exact-score tail.  The ledger is
the literal finite sum of the node charges. -/
theorem measure_compactifiedExactScoreEndpointSmallEvent_le_of_kernelAdaptedCommonEnergy_grid
    {n r N : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial)
    (E : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} →
      Set (NonAmplitudeEnvironment n r))
    (d : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} → ℝ≥0∞)
    {covarianceRadius biasCap envelopeRadius energyFloor energyCeiling sigma
      scoreRadius coefficientRadius : ℝ}
    (hn : 0 < n) (hN : 0 < N)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r) (henergyFloor : 0 ≤ energyFloor)
    (hsigmaSq : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling)
    (hscoreRadius : 0 ≤ scoreRadius)
    (hthreshold : 0 ≤
      kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
          N B A W target scoreRadius +
        initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
          (B + target.coefficientSum) 1)
    (hE : ∀ p, MeasurableSet (E p))
    (hfrequency : ∀ p, ∀ e ∈ E p,
      e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ p, ∀ e ∈ E p, |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
    (hcoefficientRadius : 0 ≤ coefficientRadius) (hsigma : 0 < sigma)
    (hbudget : energyFloor + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ coefficientRadius ^ 2 / 3)
    (hsingular : ∀ p, ∀ e ∈ E p, sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
        trigonometricFiveTests) 4)
    (hupper : ∀ p,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | energyCeiling <
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
            target.eval (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
              n r 5 p.1.1 p.1.2)
            (outerWeightMatrixEnvironmentTuple n r z,
              (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
                n r M z).fst)} ≤ d p) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ +
        ∑ p, kernelAdaptedCommonEnergyNodeFailureCharge B A W H M target (E p)
          covarianceRadius envelopeRadius sigma coefficientRadius
          (kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
            N B A W target scoreRadius) (d p) := by
  let t := kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
    N B A W target scoreRadius
  let failure : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} → ℝ≥0∞ := fun p ↦
    kernelAdaptedCommonEnergyNodeFailureCharge B A W H M target (E p)
      covarianceRadius envelopeRadius sigma coefficientRadius t (d p)
  have ht : 0 ≤ t := by
    dsimp only [t, kernelAdaptedCommonEnergyFiniteNetRadius]
    have hcoefficient : 0 ≤
        (B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W) := by
      exact mul_nonneg
        (add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg n) hA))
          target.coefficientSum_nonneg)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hA) hW)
    exact add_nonneg hscoreRadius
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hcoefficient) (by positivity))
  apply measure_compactifiedExactScoreEndpointSmallEvent_le_of_grid
    B A W H hB hA hW target hn hN scoreRadius failure
  intro p
  have htail :=
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_kernelAdapted_on
      B A W H M target p.1.1 p.1.2 (E p) (hE p) (Nat.ne_of_gt hn) hcenter
      hB hA hW hH hrank henergyFloor hsigmaSq hT ht hthreshold (hfrequency p)
      hcovarianceRadius hbiasCap (hbias p) henvelopeRadius hcoefficientRadius hsigma hbudget
      (hsingular p) (hupper p)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreGridNodeSmallEvent B A W target scoreRadius p) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | ∑ i, (initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2 i) ^ 2 ≤ t ^ 2} := by
      apply measure_mono
      intro z hz
      change ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          p.1.1 p.1.2‖ ≤ t at hz
      have hsquare := pow_le_pow_left₀
        (norm_nonneg (initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2)) hz 2
      have hsum_nonneg : 0 ≤ ∑ i, (initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2 i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc
        ∑ i, (initialHiddenKickCompactifiedChordScore
            (nonAmplitudeEnvironmentTuple n r z) target.eval
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
              p.1.1 p.1.2 i) ^ 2 =
            (Real.sqrt (∑ i, (initialHiddenKickCompactifiedChordScore
              (nonAmplitudeEnvironmentTuple n r z) target.eval
              (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
                p.1.1 p.1.2 i) ^ 2)) ^ 2 := (Real.sq_sqrt hsum_nonneg).symm
        _ = ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
            (nonAmplitudeEnvironmentTuple n r z) target.eval
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
              p.1.1 p.1.2‖ ^ 2 := by
          rw [norm_initialHiddenKickCompactifiedChordScoreEuclideanVector]
        _ ≤ t ^ 2 := hsquare
    _ ≤ failure p := by
      simpa only [failure, t, kernelAdaptedCommonEnergyNodeFailureCharge] using htail

end

end MMNNTrain
