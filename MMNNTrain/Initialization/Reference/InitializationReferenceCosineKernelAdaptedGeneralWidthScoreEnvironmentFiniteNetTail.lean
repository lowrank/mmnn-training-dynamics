import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthScoreEnvironment
import MMNNTrain.Initialization.Reference.InitializationReferenceCosineKernelAdaptedCommonEnergyFiniteNetTail
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordConditionalAmplitudeResidualUpperTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTailRate
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank

/-!
# Finite-net score tail on the literal general-width score environment

This module instantiates the common-energy finite-net theorem with the
measurable intersection of the actual-section determinant margin, frequency
support, and output-bias cap.  Thus all geometric/environmental premises of
the score theorem are discharged; only scalar energy calibration and the
independent common-energy upper tail remain visible.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

noncomputable section

/-- The common-energy finite-net score bound with every structural event
premise discharged by the literal general-width score environment. -/
theorem
    measure_compactifiedExactScoreEndpointSmallEvent_le_of_generalWidthScoreEnvironment_grid
    {n r N : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial)
    (d : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} → ℝ≥0∞)
    (determinantFloor : ℝ)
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
    (hdeterminantFloor : 0 < determinantFloor)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
    (hcoefficientRadius : 0 ≤ coefficientRadius) (hsigma : 0 < sigma)
    (hsigmaDet : sigma ^ 2 ≤ determinantFloor / 5 ^ 4)
    (hbudget : energyFloor + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ coefficientRadius ^ 2 / 3)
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
        ∑ p, kernelAdaptedCommonEnergyNodeFailureCharge B A W H M target
          (generalWidthActualSectionAdaptedScoreEnvironment
            n r M p.1.1 p.1.2 determinantFloor biasCap)
          covarianceRadius envelopeRadius sigma coefficientRadius
          (kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
            N B A W target scoreRadius) (d p) := by
  let E : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} →
      Set (NonAmplitudeEnvironment n r) := fun p ↦
    generalWidthActualSectionAdaptedScoreEnvironment
      n r M p.1.1 p.1.2 determinantFloor biasCap
  apply measure_compactifiedExactScoreEndpointSmallEvent_le_of_kernelAdaptedCommonEnergy_grid
    B A W H M target E d hn hN hcenter hB hA hW hH hrank henergyFloor hsigmaSq hT
      hscoreRadius hthreshold
  · intro p
    exact measurableSet_generalWidthActualSectionAdaptedScoreEnvironment
      n r M p.1.1 p.1.2 determinantFloor biasCap
  · intro p e he
    exact generalWidthActualSectionAdaptedScoreEnvironment_frequency
      (by simpa only [E] using he)
  · exact hcovarianceRadius
  · exact hbiasCap
  · intro p e he
    exact generalWidthActualSectionAdaptedScoreEnvironment_bias
      (by simpa only [E] using he)
  · exact henvelopeRadius
  · exact hcoefficientRadius
  · exact hsigma
  · exact hbudget
  · intro p e he
    exact generalWidthActualSectionAdaptedScoreEnvironment_singularValue_four_lower
      (Nat.ne_of_gt hn) hdeterminantFloor hsigma hsigmaDet
        (by simpa only [E] using he)
  · exact hupper

/-- The fixed Taylor order rank-admissibility condition is automatic along
every positive logarithmic-rank schedule. -/
theorem eventually_kernelAdaptedCommonEnergy_rankAdmissible_logarithmicHiddenRank
    {R : ℝ} (hR : 0 < R) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 * (M + 3) < logarithmicHiddenRank R n := by
  exact (tendsto_logarithmicHiddenRank_atTop hR).eventually
    (eventually_gt_atTop (2 * (M + 3)))

/-- Canonical coefficient radius making the common-energy lower-band budget
automatic. -/
def kernelAdaptedCommonEnergyCanonicalCoefficientRadius
    (energyFloor covarianceRadius biasCap targetCoefficientSum envelopeRadius : ℝ) : ℝ :=
  Real.sqrt (3 * (energyFloor + covarianceRadius *
    (biasCap + targetCoefficientSum + envelopeRadius) ^ 2))

theorem kernelAdaptedCommonEnergyCanonicalCoefficientRadius_nonneg
    (energyFloor covarianceRadius biasCap targetCoefficientSum envelopeRadius : ℝ) :
    0 ≤ kernelAdaptedCommonEnergyCanonicalCoefficientRadius
      energyFloor covarianceRadius biasCap targetCoefficientSum envelopeRadius :=
  Real.sqrt_nonneg _

theorem kernelAdaptedCommonEnergy_budget_canonical
    {energyFloor covarianceRadius biasCap targetCoefficientSum envelopeRadius : ℝ}
    (henergyFloor : 0 ≤ energyFloor) (hcovarianceRadius : 0 ≤ covarianceRadius) :
    energyFloor + covarianceRadius *
        (biasCap + targetCoefficientSum + envelopeRadius) ^ 2 ≤
      kernelAdaptedCommonEnergyCanonicalCoefficientRadius
          energyFloor covarianceRadius biasCap targetCoefficientSum envelopeRadius ^ 2 / 3 := by
  have hsum : 0 ≤ energyFloor + covarianceRadius *
      (biasCap + targetCoefficientSum + envelopeRadius) ^ 2 :=
    add_nonneg henergyFloor (mul_nonneg hcovarianceRadius (sq_nonneg _))
  have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hsum)
  dsimp only [kernelAdaptedCommonEnergyCanonicalCoefficientRadius]
  nlinarith

/-- The largest scalar square simultaneously allowed by the actual adapted
determinant and the common-energy volume estimate. -/
def kernelAdaptedCommonEnergySigmaSquareCap
    (r : ℕ) (determinantFloor energyFloor energyCeiling : ℝ) : ℝ :=
  min (determinantFloor / 5 ^ 4)
    (((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
      (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4)

/-- A strict interior choice below both scalar square caps. -/
def kernelAdaptedCommonEnergyCanonicalSigma
    (r : ℕ) (determinantFloor energyFloor energyCeiling : ℝ) : ℝ :=
  Real.sqrt (kernelAdaptedCommonEnergySigmaSquareCap
    r determinantFloor energyFloor energyCeiling) / 2

theorem kernelAdaptedCommonEnergyCanonicalSigma_calibration
    {r : ℕ} (hr : 0 < r) {determinantFloor energyFloor energyCeiling : ℝ}
    (hdeterminantFloor : 0 < determinantFloor) (henergyFloor : 0 < energyFloor)
    (henergyCeiling : 0 < energyCeiling) :
    0 < kernelAdaptedCommonEnergyCanonicalSigma
        r determinantFloor energyFloor energyCeiling ∧
      kernelAdaptedCommonEnergyCanonicalSigma
          r determinantFloor energyFloor energyCeiling ^ 2 ≤ determinantFloor / 5 ^ 4 ∧
      kernelAdaptedCommonEnergyCanonicalSigma
          r determinantFloor energyFloor energyCeiling ^ 2 ≤
        ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
          (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 := by
  have hvariance : 0 < (outerWeightVariance r : ℝ) := by
    unfold outerWeightVariance
    positivity
  have hdetCap : 0 < determinantFloor / (5 : ℝ) ^ 4 := by positivity
  have henergyCap : 0 <
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 := by positivity
  have hcap : 0 < kernelAdaptedCommonEnergySigmaSquareCap
      r determinantFloor energyFloor energyCeiling := by
    exact lt_min hdetCap henergyCap
  have hsqrt : Real.sqrt (kernelAdaptedCommonEnergySigmaSquareCap
      r determinantFloor energyFloor energyCeiling) ^ 2 =
      kernelAdaptedCommonEnergySigmaSquareCap
        r determinantFloor energyFloor energyCeiling := Real.sq_sqrt hcap.le
  have hcapDet : kernelAdaptedCommonEnergySigmaSquareCap
      r determinantFloor energyFloor energyCeiling ≤ determinantFloor / 5 ^ 4 :=
    min_le_left _ _
  have hcapEnergy : kernelAdaptedCommonEnergySigmaSquareCap
      r determinantFloor energyFloor energyCeiling ≤
        ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * (1 / 32 : ℝ) /
          (5 * (outerWeightVariance r : ℝ) * energyCeiling) ^ 4 := min_le_right _ _
  constructor
  · exact div_pos (Real.sqrt_pos.2 hcap) (by norm_num)
  constructor <;>
    dsimp only [kernelAdaptedCommonEnergyCanonicalSigma] <;> nlinarith

/-- Positivity of the common-energy trace scale follows from positive rank
and a positive energy ceiling. -/
theorem kernelAdaptedCommonEnergy_traceScale_pos
    {r : ℕ} (hr : 0 < r) {energyCeiling : ℝ} (henergyCeiling : 0 < energyCeiling) :
    0 < 5 * (outerWeightVariance r : ℝ) * energyCeiling := by
  have hvariance : 0 < (outerWeightVariance r : ℝ) := by
    unfold outerWeightVariance
    positivity
  positivity

/-- Fully canonical scalar calibration of the structural finite-net theorem.
The remaining hypotheses are the endpoint-independent upper-energy tail and
the manuscript's elementary schedule inequalities. -/
theorem
    measure_compactifiedExactScoreEndpointSmallEvent_le_of_generalWidthScoreEnvironment_canonical_grid
    {n r N : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial)
    (d : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} → ℝ≥0∞)
    {determinantFloor covarianceRadius biasCap envelopeRadius energyFloor energyCeiling
      scoreRadius : ℝ}
    (hn : 0 < n) (hN : 0 < N)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r)
    (henergyFloor : 0 < energyFloor) (henergyCeiling : 0 < energyCeiling)
    (hscoreRadius : 0 ≤ scoreRadius)
    (hthreshold : 0 ≤
      kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
          N B A W target scoreRadius +
        initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
          (B + target.coefficientSum) 1)
    (hdeterminantFloor : 0 < determinantFloor)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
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
        ∑ p, kernelAdaptedCommonEnergyNodeFailureCharge B A W H M target
          (generalWidthActualSectionAdaptedScoreEnvironment
            n r M p.1.1 p.1.2 determinantFloor biasCap)
          covarianceRadius envelopeRadius
          (kernelAdaptedCommonEnergyCanonicalSigma
            r determinantFloor energyFloor energyCeiling)
          (kernelAdaptedCommonEnergyCanonicalCoefficientRadius energyFloor covarianceRadius
            biasCap target.coefficientSum envelopeRadius)
          (kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
            N B A W target scoreRadius) (d p) := by
  have hr : 0 < r := by omega
  have hsigma := kernelAdaptedCommonEnergyCanonicalSigma_calibration
    hr hdeterminantFloor henergyFloor henergyCeiling
  apply
    measure_compactifiedExactScoreEndpointSmallEvent_le_of_generalWidthScoreEnvironment_grid
      B A W H M target d determinantFloor hn hN hcenter hB hA hW hH hrank
        henergyFloor.le hsigma.2.2
        (kernelAdaptedCommonEnergy_traceScale_pos hr henergyCeiling) hscoreRadius hthreshold
        hdeterminantFloor hcovarianceRadius hbiasCap henvelopeRadius
        (kernelAdaptedCommonEnergyCanonicalCoefficientRadius_nonneg _ _ _ _ _)
        hsigma.1 hsigma.2.1
        (kernelAdaptedCommonEnergy_budget_canonical henergyFloor.le hcovarianceRadius.le)
  exact hupper

/-- The explicit output-bias, standardized-amplitude, and residual-radius
charge for the common-energy upper tail at one endpoint-grid node. -/
def kernelAdaptedCommonEnergyUpperFailureCharge
    (n : ℕ) (amplitudeCap biasCap radius : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
      (2 * (trainableVariance n : ℝ)))) +
    ENNReal.ofReal (∑ _k : Fin n,
      2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
    ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2)

/-- The literal general-width finite-net score tail with the independent
common-energy upper tail discharged by the existing amplitude-coordinate and
residual-envelope estimate. -/
theorem
    measure_compactifiedExactScoreEndpointSmallEvent_le_of_generalWidthScoreEnvironment_canonical_grid_outputBias
    {n r N : ℕ} (B A W H : ℝ) (M : ℕ) (target : RealTrigPolynomial)
    {determinantFloor covarianceRadius biasCap envelopeRadius energyFloor scoreRadius
      amplitudeCap radius : ℝ}
    (hn : 0 < n) (hN : 0 < N)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hrank : 2 * (M + 3) < r)
    (henergyFloor : 0 < energyFloor) (hscoreRadius : 0 ≤ scoreRadius)
    (hthreshold : 0 ≤
      kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
          N B A W target scoreRadius +
        initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
          (B + target.coefficientSum) 1)
    (hdeterminantFloor : 0 < determinantFloor)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
    (hamplitudeCap : 0 < amplitudeCap) (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ +
        ∑ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
          kernelAdaptedCommonEnergyNodeFailureCharge B A W H M target
          (generalWidthActualSectionAdaptedScoreEnvironment
            n r M p.1.1 p.1.2 determinantFloor biasCap)
          covarianceRadius envelopeRadius
          (kernelAdaptedCommonEnergyCanonicalSigma r determinantFloor energyFloor
            (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2))
          (kernelAdaptedCommonEnergyCanonicalCoefficientRadius energyFloor covarianceRadius
            biasCap target.coefficientSum envelopeRadius)
          (kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
            N B A W target scoreRadius)
          (kernelAdaptedCommonEnergyUpperFailureCharge n amplitudeCap biasCap radius) := by
  have henergyCeiling :
      0 < amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2 := by
    have hsum : 0 < biasCap + target.coefficientSum + radius := by
      nlinarith [target.coefficientSum_nonneg]
    positivity
  apply
    measure_compactifiedExactScoreEndpointSmallEvent_le_of_generalWidthScoreEnvironment_canonical_grid
      B A W H M target
        (fun _ ↦ kernelAdaptedCommonEnergyUpperFailureCharge n amplitudeCap biasCap radius)
        hn hN hcenter hB hA hW hH hrank henergyFloor henergyCeiling hscoreRadius hthreshold
        hdeterminantFloor hcovarianceRadius hbiasCap henvelopeRadius
  intro p
  exact
    measure_initializationCommonSectionEnergy_compactifiedChord_lt_le_frequencyUnit_outputBias
      (M := M) (Nat.ne_of_gt hn) target p.1.1 p.1.2 hamplitudeCap.le hbiasCap hradius

/-- At the manuscript endpoint grid and logarithmic hidden rank, all width,
rank, center, score-threshold, and energy-scale side conditions in the literal
general-width score estimate are eventually automatic.  The remaining scalar
assumptions are precisely the fixed positive truncation/margin parameters. -/
theorem
    eventually_measure_compactifiedExactScoreEndpointSmallEvent_le_of_generalWidthScoreEnvironment_logarithmicRank
    (M : ℕ) {R : ℝ} (hR : 0 < R) (B A W H : ℝ) (target : RealTrigPolynomial)
    (determinantFloor covarianceRadius biasCap envelopeRadius amplitudeCap radius : ℝ)
    (energyExponent scoreExponent : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 < H)
    (hdeterminantFloor : 0 < determinantFloor)
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius)
    (hamplitudeCap : 0 < amplitudeCap) (hradius : 0 < radius) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let N := n - 1
      let energyFloor := logarithmicTailTolerance n energyExponent
      let scoreRadius := logarithmicTailTolerance n scoreExponent
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            (fullEntryEvent n r B A W H)ᶜ +
          ∑ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
            kernelAdaptedCommonEnergyNodeFailureCharge B A W H M target
              (generalWidthActualSectionAdaptedScoreEnvironment
                n r M p.1.1 p.1.2 determinantFloor biasCap)
              covarianceRadius envelopeRadius
              (kernelAdaptedCommonEnergyCanonicalSigma r determinantFloor energyFloor
                (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2))
              (kernelAdaptedCommonEnergyCanonicalCoefficientRadius energyFloor covarianceRadius
                biasCap target.coefficientSum envelopeRadius)
              (kernelAdaptedCommonEnergyFiniteNetRadius (n := n) (r := r)
                N B A W target scoreRadius)
              (kernelAdaptedCommonEnergyUpperFailureCharge n amplitudeCap biasCap radius) := by
  have hrank := eventually_kernelAdaptedCommonEnergy_rankAdmissible_logarithmicHiddenRank hR M
  have hcenterBase : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * H :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hH).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_gt_atTop 1, hrank, hcenterBase] with n hn hrank hcenterBase
  dsimp only
  have hcenter : 1 ≤ ((n : ℝ) + 1) * H := by
    have hHnonneg : 0 ≤ H := hH.le
    nlinarith
  have henergyFloor : 0 < logarithmicTailTolerance n energyExponent :=
    logarithmicTailTolerance_pos hn energyExponent
  have hscoreRadius : 0 ≤ logarithmicTailTolerance n scoreExponent :=
    (logarithmicTailTolerance_pos hn scoreExponent).le
  have hthreshold : 0 ≤
      kernelAdaptedCommonEnergyFiniteNetRadius
          (n := n) (r := logarithmicHiddenRank R n)
          (n - 1) B A W target (logarithmicTailTolerance n scoreExponent) +
        initializationFullEntryHiddenTaylorScoreComparisonEnvelope
          n (logarithmicHiddenRank R n) M A W H (B + target.coefficientSum) 1 := by
    have hphase : 0 ≤ initializationFullEntryHiddenTaylorPhaseTail
        n (logarithmicHiddenRank R n) W H M := by
      unfold initializationFullEntryHiddenTaylorPhaseTail
      positivity
    have hN : 0 < (((n - 1 : ℕ) : ℝ)) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    have hfinite : 0 ≤ kernelAdaptedCommonEnergyFiniteNetRadius
        (n := n) (r := logarithmicHiddenRank R n)
        (n - 1) B A W target (logarithmicTailTolerance n scoreExponent) := by
      unfold kernelAdaptedCommonEnergyFiniteNetRadius
      have hBA : 0 ≤ B + (n : ℝ) * A + target.coefficientSum :=
        add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg n) hA))
          target.coefficientSum_nonneg
      have hNAW : 0 ≤ (n : ℝ) * A * W :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hA) hW
      exact add_nonneg hscoreRadius
        (mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hBA hNAW))
          (div_nonneg (by norm_num) hN.le))
    have henvelope : 0 ≤ initializationFullEntryHiddenTaylorScoreComparisonEnvelope
        n (logarithmicHiddenRank R n) M A W H (B + target.coefficientSum) 1 := by
      unfold initializationFullEntryHiddenTaylorScoreComparisonEnvelope
      have hX : 0 ≤ (n : ℝ) * A := mul_nonneg (Nat.cast_nonneg n) hA
      have hXW : 0 ≤ (n : ℝ) * A * W := mul_nonneg hX hW
      have hresidual : 0 ≤ B + target.coefficientSum :=
        add_nonneg hB target.coefficientSum_nonneg
      exact mul_nonneg (by norm_num)
        (add_nonneg
          (mul_nonneg (mul_nonneg hX hphase)
            (add_nonneg hXW (mul_nonneg hXW hphase)))
          (mul_nonneg (add_nonneg hresidual hX) (mul_nonneg hXW hphase)))
    exact add_nonneg hfinite henvelope
  exact
    measure_compactifiedExactScoreEndpointSmallEvent_le_of_generalWidthScoreEnvironment_canonical_grid_outputBias
      B A W H M target (Nat.zero_lt_of_lt hn) (by omega) hcenter hB hA hW hH.le hrank
        henergyFloor hscoreRadius hthreshold hdeterminantFloor hcovarianceRadius hbiasCap
        henvelopeRadius hamplitudeCap hradius

end

end MMNNTrain
