import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2FiniteTestGaussian
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputContraction
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedAmplitudeEnergyShell
import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputConditionalTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryBounds
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionDirectTaylorHighShellBridge
import MMNNTrain.Model.Target.TargetPopulationBounds

/-!
An upper residual ceiling from the standard output-amplitude energy shell.

The affine source representation separates the only random unbounded term
from the deterministic offset.  Thus an existing Euclidean energy shell and
the already-proved source-output contraction give the sharp `sqrt n` scale;
no coordinatewise `n * A` envelope is used here.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The normalized `L²` norm of a finite trigonometric target is bounded by
its existing coefficient `ℓ¹` envelope. -/
theorem norm_evalL2_le_coefficientSum (target : RealTrigPolynomial) :
    ‖target.evalL2‖ ≤ target.coefficientSum := by
  apply (sq_le_sq₀ (norm_nonneg _) target.coefficientSum_nonneg).mp
  rw [← real_inner_self_eq_norm_sq, target.evalL2_inner_self_eq_populationNormSq]
  simpa only [coefficientSum] using target.populationNormSq_eval_le_coefficient_sum_sq

/-- Full entry bounds the amplitude-free affine residual offset by the
output-bias cap plus the target's deterministic `L²` envelope. -/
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
      apply add_le_add
      · calc
          |(decodeInitialization z).2.outputBias| * ‖oneL2‖ ≤
              |(decodeInitialization z).2.outputBias| * 1 :=
            mul_le_mul_of_nonneg_left norm_oneL2_le_one (abs_nonneg _)
          _ = |(decodeInitialization z).2.outputBias| := by ring
          _ ≤ B := houtput.1
      · exact le_rfl

/-- The same offset bound with the target's coefficient envelope. -/
theorem norm_initialResidualL2Offset_le_fullEntry
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H) :
    ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target‖ ≤
      B + target.coefficientSum := by
  calc
    ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target‖ ≤
        B + ‖target.evalL2‖ :=
      target.norm_initialResidualL2Offset_le_fullEntry_add_targetNorm B A W H z hz
    _ ≤ B + target.coefficientSum := by
      linarith [target.norm_evalL2_le_coefficientSum]

/-- On the standard output-amplitude energy shell, a deterministic bound for
the amplitude-free initial residual offset gives a sharp upper normalized
`L²` residual ceiling. -/
theorem norm_residualL2_le_offset_add_sqrt_mul_amplitudeCap_of_mem_energyShell
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) {offsetCeiling amplitudeCap : ℝ}
    (hoffset : ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target‖ ≤
      offsetCeiling)
    (henergy : z ∈ initializationStandardizedOutputAmplitudeEnergyShellEvent
      n r amplitudeCap) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤ offsetCeiling + Real.sqrt (n : ℝ) * amplitudeCap := by
  change ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤
    Real.sqrt (n : ℝ) * amplitudeCap at henergy
  rw [← target.sourceInitialResidualL2Field_initialized_eq_residualL2 hn z]
  change ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target +
      sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
    offsetCeiling + Real.sqrt (n : ℝ) * amplitudeCap
  calc
    ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target +
        sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
        ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target‖ +
          ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ :=
      norm_add_le _ _
    _ ≤ offsetCeiling +
        ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ := by
      gcongr
      exact norm_sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply_le
        hn (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
    _ ≤ offsetCeiling + Real.sqrt (n : ℝ) * amplitudeCap := by
      exact add_le_add_right henergy _

/-- Combining full entry with the preserved standard amplitude-energy shell
replaces the old `n * A` residual cap by the sharper `sqrt n` amplitude
scale. -/
theorem norm_residualL2_le_fullEntry_add_sqrt_mul_amplitudeCap_of_mem_energyShell
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ) (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    {amplitudeCap : ℝ}
    (henergy : z ∈ initializationStandardizedOutputAmplitudeEnergyShellEvent
      n r amplitudeCap) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤
      B + target.coefficientSum + Real.sqrt (n : ℝ) * amplitudeCap := by
  exact target.norm_residualL2_le_offset_add_sqrt_mul_amplitudeCap_of_mem_energyShell hn z
    (target.norm_initialResidualL2Offset_le_fullEntry B A W H z hz) henergy

/-- A cap for the actual normalized source output, rather than a cap for
the ambient amplitude vector, gives the width-free affine residual ceiling.
This is the interface consumed by the conditional second-moment tail. -/
theorem norm_residualL2_le_fullEntry_add_sourceOutputCap
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H : ℝ) (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    {sourceOutputCap : ℝ}
    (hsource : sourceInitialAmplitudeOutputL2Norm (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ sourceOutputCap) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤ B + target.coefficientSum + sourceOutputCap := by
  rw [← target.sourceInitialResidualL2Field_initialized_eq_residualL2 hn z]
  change ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target +
      sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
      B + target.coefficientSum + sourceOutputCap
  calc
    ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target +
        sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤
        ‖initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target‖ +
          ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ :=
      norm_add_le _ _
    _ ≤ B + target.coefficientSum + sourceOutputCap := by
      rw [← sourceInitialAmplitudeOutputL2Norm_eq]
      gcongr
      exact target.norm_initialResidualL2Offset_le_fullEntry B A W H z hz

/-- The projected-high shell retains full entry in its first component; if
the accompanying energy shell is retained as well, it directly supplies the
sharp residual ceiling used by the Cauchy stopped-ball bridge. -/
theorem norm_residualL2_le_fullEntry_add_sqrt_mul_amplitudeCap_of_mem_highShell_inter_energy
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H delta tau highRadius amplitudeRadius : ℝ)
    (residualFloor amplitudeCap : ℝ) (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryDirectTaylorHighResidualShellEvent target B A W H delta tau
      highRadius amplitudeRadius residualFloor ∩
      initializationStandardizedOutputAmplitudeEnergyShellEvent n r amplitudeCap) :
    ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
      target.continuous_eval‖ ≤
      B + target.coefficientSum + Real.sqrt (n : ℝ) * amplitudeCap := by
  exact target.norm_residualL2_le_fullEntry_add_sqrt_mul_amplitudeCap_of_mem_energyShell
    B A W H hn z hz.1.1 hz.2

end RealTrigPolynomial

end

end MMNNTrain
