import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskStrictLocalizedSharpTail
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceTail
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2FiniteTestGaussian
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2AmplitudeEnergyCeiling

/-!
# Measurable exact initial-residual cap and its Gaussian tail

The exact normalized source residual is the affine sum of the output-bias
offset and the standardized source output. Full entry caps the first term;
the conditional Gaussian synthesis tail controls the second.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

/-- The literal exact initial residual is a Borel `L²`-norm random variable. -/
theorem measurable_initialization_exactResidualL2_norm
    (n r : ℕ) (target : RealTrigPolynomial) (hn : n ≠ 0) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖) := by
  have he : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have ha : Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
    have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
      change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
        fun k ↦ z (.outputAmplitude k))
      exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      ((initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp
        hphysical)
  let P : InitialAmplitudeL2HilbertField r →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    PiLp.proj 2 (fun _ : Option (Fin r) ↦ Lp ℝ 2 normalizedIntervalMeasure) none
  have hsource : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) := by
    exact (P.continuous.measurable.comp
      (measurable_uncurry_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap.comp
        (he.prodMk ha)))
  have hoffset : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target) := by
    unfold initialResidualL2Offset
    exact ((measurable_initialOutputBiasFromEnvironment.comp he).smul measurable_const).sub
      measurable_const
  have hfield : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      target.sourceInitialResidualL2Field (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) := by
    exact hoffset.add hsource
  have heq : (fun z : InitializationCoordinate n r → ℝ ↦
      ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
        target.continuous_eval‖) =
      fun z ↦ ‖target.sourceInitialResidualL2Field (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ := by
    funext z
    rw [target.sourceInitialResidualL2Field_initialized_eq_residualL2 hn z]
  rw [heq]
  exact hfield.norm

/-- The exact residual cap event needed by the mixed-kernel sharp-energy
condition. -/
def initializationExactResidualL2CapEvent (n r : ℕ)
    (target : RealTrigPolynomial) (cap : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
    target.continuous_eval‖ ≤ cap}

theorem measurableSet_initializationExactResidualL2CapEvent
    (n r : ℕ) (target : RealTrigPolynomial) (hn : n ≠ 0) (cap : ℝ) :
    MeasurableSet (initializationExactResidualL2CapEvent n r target cap) := by
  unfold initializationExactResidualL2CapEvent
  exact measurableSet_le (measurable_initialization_exactResidualL2_norm n r target hn)
    measurable_const

/-- Full-entry failure plus the source-output Markov tail control the exact
initial-residual cap failure, with no independence assumption. -/
theorem measure_initializationExactResidualL2CapEvent_compl_le
    (n r : ℕ) (target : RealTrigPolynomial) (hn : n ≠ 0)
    (B A W H sourceOutputCap : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hsourceOutputCap : 0 < sourceOutputCap) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationExactResidualL2CapEvent n r target
        (B + target.coefficientSum + sourceOutputCap))ᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal ((1 / 3 : ℝ) / sourceOutputCap ^ 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let full := fullEntryEvent n r B A W H
  let sourceBad := initializationSourceInitialAmplitudeOutputL2NormTailEvent
    n r sourceOutputCap
  let cap := initializationExactResidualL2CapEvent n r target
    (B + target.coefficientSum + sourceOutputCap)
  have hsubset : capᶜ ⊆ fullᶜ ∪ sourceBad := by
    intro z hz
    by_cases hfull : z ∈ full
    · right
      by_contra hnot
      have hsource : sourceInitialAmplitudeOutputL2Norm
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤
            sourceOutputCap := le_of_lt (not_le.mp hnot)
      have hcap := target.norm_residualL2_le_fullEntry_add_sourceOutputCap
        B A W H hn z hfull hsource
      exact hz hcap
    · exact Or.inl hfull
  have hfullTail : μ fullᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) :=
    measure_fullEntryEvent_compl_le_gaussianBudget n r B A W H hB hA hW hH
  have hsourceReal : μ.real sourceBad ≤ (1 / 3 : ℝ) / sourceOutputCap ^ 2 :=
    measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_le
      n r hn measurable_uncurry_sourceInitialAmplitudeOutputL2Norm hsourceOutputCap
  have hsourceTail : μ sourceBad ≤
      ENNReal.ofReal ((1 / 3 : ℝ) / sourceOutputCap ^ 2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ sourceBad)]
    exact ENNReal.ofReal_le_ofReal hsourceReal
  calc
    μ capᶜ ≤ μ (fullᶜ ∪ sourceBad) := measure_mono hsubset
    _ ≤ μ fullᶜ + μ sourceBad := measure_union_le _ _
    _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal ((1 / 3 : ℝ) / sourceOutputCap ^ 2) :=
      add_le_add hfullTail hsourceTail

/-- The initial-residual cap has a Gaussian, rather than merely Markov,
source-output tail (TeX `lem: initial residual`). The deterministic offset
uses the target's actual normalized `L²` norm; the Hilbert--Schmidt trace
bound is uniform in the frozen environment, so conditioning costs no extra
failure probability. -/
theorem measure_initializationExactResidualL2CapEvent_compl_le_gaussian
    (n r : ℕ) (target : RealTrigPolynomial) (hn : n ≠ 0)
    (B A W H threshold : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hthreshold : 0 ≤ threshold) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationExactResidualL2CapEvent n r target
        (B + ‖target.evalL2‖ + Real.sqrt threshold))ᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal (Real.exp (-(threshold / 2) + 1 / 3)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let full := fullEntryEvent n r B A W H
  let Y := fun z : InitializationCoordinate n r → ℝ ↦
    sourceInitialAmplitudeOutputL2Norm (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let sourceBad := {z | Real.sqrt threshold ≤ Y z}
  let cap := initializationExactResidualL2CapEvent n r target
    (B + ‖target.evalL2‖ + Real.sqrt threshold)
  have hsubset : capᶜ ⊆ fullᶜ ∪ sourceBad := by
    intro z hz
    by_cases hfull : z ∈ full
    · right
      by_contra hnot
      have hsource : Y z ≤ Real.sqrt threshold := le_of_lt (not_le.mp hnot)
      have hoffset :
          ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target‖ ≤
            B + ‖target.evalL2‖ := by
        rw [initialResidualL2Offset]
        have houtput := fullEntryEvent_decoded_outputBlock_bounds B A W H z hfull
        calc
              ‖initialOutputBiasFromEnvironment (nonAmplitudeEnvironmentTuple n r z) •
                  RealTrigPolynomial.oneL2 -
              target.evalL2‖ ≤
              ‖initialOutputBiasFromEnvironment (nonAmplitudeEnvironmentTuple n r z) •
                  RealTrigPolynomial.oneL2‖ +
                ‖target.evalL2‖ := norm_sub_le _ _
          _ = |(decodeInitialization z).2.outputBias| * ‖RealTrigPolynomial.oneL2‖ +
              ‖target.evalL2‖ := by
            rw [initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple, norm_smul,
              Real.norm_eq_abs]
          _ ≤ B + ‖target.evalL2‖ := by
            calc
              |(decodeInitialization z).2.outputBias| *
                  ‖RealTrigPolynomial.oneL2‖ + ‖target.evalL2‖ ≤
                  |(decodeInitialization z).2.outputBias| * 1 +
                    ‖target.evalL2‖ := by
                    exact add_le_add_left
                      (mul_le_mul_of_nonneg_left
                        RealTrigPolynomial.norm_oneL2_le_one (abs_nonneg _)) _
              _ ≤ B + ‖target.evalL2‖ := by
                simpa only [mul_one] using
                  add_le_add_left houtput.1 ‖target.evalL2‖
      have hresidual :
          ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
            target.continuous_eval‖ ≤ B + ‖target.evalL2‖ + Real.sqrt threshold := by
        rw [← target.sourceInitialResidualL2Field_initialized_eq_residualL2 hn z]
        change ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target +
            sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ _
        calc
          _ ≤ ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target‖ +
              ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ :=
                norm_add_le _ _
          _ ≤ B + ‖target.evalL2‖ + Real.sqrt threshold := by
            rw [← sourceInitialAmplitudeOutputL2Norm_eq]
            exact add_le_add hoffset hsource
      exact hz hresidual
    · exact Or.inl hfull
  have hfullTail : μ fullᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) :=
    measure_fullEntryEvent_compl_le_gaussianBudget n r B A W H hB hA hW hH
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(threshold / 2) + 1 / 3))
  have hsourceMeasurable : Measurable
      (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        sourceInitialAmplitudeOutputL2Norm ex.1 ex.2) :=
    measurable_uncurry_sourceInitialAmplitudeOutputL2Norm
  have hsourceTailReal : μ.real sourceBad ≤ Real.exp (-(threshold / 2) + 1 / 3) := by
    simpa only [μ, sourceBad] using
      measureReal_initializationSourceInitialAmplitudeOutputL2NormTailEvent_exp
        n r hn hsourceMeasurable hthreshold
  have hsourceTail : μ sourceBad ≤ c := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hsourceTailReal
  calc
    μ capᶜ ≤ μ (fullᶜ ∪ sourceBad) := measure_mono hsubset
    _ ≤ μ fullᶜ + μ sourceBad := measure_union_le _ _
    _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal (Real.exp (-(threshold / 2) + 1 / 3)) := by
      simpa only [c] using add_le_add hfullTail hsourceTail

#print axioms measurable_initialization_exactResidualL2_norm
#print axioms measurableSet_initializationExactResidualL2CapEvent
#print axioms measure_initializationExactResidualL2CapEvent_compl_le
#print axioms measure_initializationExactResidualL2CapEvent_compl_le_gaussian

end

end MMNNTrain
