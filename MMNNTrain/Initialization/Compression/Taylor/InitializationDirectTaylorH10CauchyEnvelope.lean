import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureCauchyH10Field
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureDirectTaylorExplicitTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterFeatureGoodEventMeasurable
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10Operator
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeLiftMeasurable

/-!
The direct-Taylor `H^10` Cauchy envelope on the conditional environment.

The existing radius-seven Cauchy certificate is stated on raw initialization
coordinates.  The strict Gaussian split instead exposes a non-amplitude
environment.  Pulling the certificate back along the canonical zero-amplitude
lift provides the exact measurable event and the same geometric remainder
envelope on that conditional base space.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The radius-seven full-hidden Cauchy event viewed on non-amplitude
environments through their canonical zero-amplitude representatives. -/
def initializationDirectTaylorH10CauchyEnvironmentEvent
    (n r N : ℕ) (nodeBound energyBound biasBound ε W : ℝ) :
    Set (NonAmplitudeEnvironment n r) :=
  (nonAmplitudeEnvironmentLift n r) ⁻¹'
    initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε W

/-- The finite native-`H^10` Cauchy envelope for the direct-Taylor remainder.
This local name records the quantity used by the strict conditional kernel. -/
def initializationDirectTaylorH10CauchyRemainderEnvelope
    (n r N : ℕ) (energyBound ε W : ℝ) (M : ℕ) : ℝ :=
  initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
    n r N energyBound ε W M

/-- The conditional-environment Cauchy event is measurable. -/
theorem measurableSet_initializationDirectTaylorH10CauchyEnvironmentEvent
    (n r N : ℕ) (nodeBound energyBound biasBound ε W : ℝ) :
    MeasurableSet
      (initializationDirectTaylorH10CauchyEnvironmentEvent
        n r N nodeBound energyBound biasBound ε W) := by
  unfold initializationDirectTaylorH10CauchyEnvironmentEvent
  exact
    (measurableSet_initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε W).preimage
      (measurable_nonAmplitudeEnvironmentLift n r)

/-- On the pulled-back Cauchy event, the native direct-Taylor remainder
Hilbert--Schmidt norm has the existing finite Cauchy envelope. -/
theorem initializationDirectTaylorH10CauchyEnvironmentEvent_remainderHSNorm_le
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    (e : NonAmplitudeEnvironment n r) (hN : 0 < N)
    (he : e ∈ initializationDirectTaylorH10CauchyEnvironmentEvent
      n r N nodeBound energyBound biasBound ε W)
    (M : ℕ) (hM : 10 ≤ M) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM ≤
      initializationDirectTaylorH10CauchyRemainderEnvelope n r N energyBound ε W M := by
  unfold initializationDirectTaylorH10CauchyRemainderEnvelope
  rw [sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm_eq]
  exact
    initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm_le_of_complex
      N nodeBound energyBound biasBound ε W (nonAmplitudeEnvironmentLift n r e) hN he M hM

/-- The conditional-environment Cauchy event gives the displayed
geometric-times-polynomial `H^10` Hilbert--Schmidt remainder bound. -/
theorem initializationDirectTaylorH10CauchyEnvironmentEvent_remainderHSNorm_le_explicit
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    (e : NonAmplitudeEnvironment n r) (hN : 0 < N)
    (he : e ∈ initializationDirectTaylorH10CauchyEnvironmentEvent
      n r N nodeBound energyBound biasBound ε W)
    (M : ℕ) (hn : n ≠ 0) (hM : 10 ≤ M) (hW : 0 ≤ W) :
    sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM ≤
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (√(11 : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
            n r N energyBound ε W *
          (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) :=
  (initializationDirectTaylorH10CauchyEnvironmentEvent_remainderHSNorm_le
    N nodeBound energyBound biasBound ε W e hN he M hM).trans
    (initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_le_explicit
      n r N energyBound ε W M hn hM hW)

/-- The direct-Taylor conditional Markov charge is uniformly bounded by the
same charge with the Cauchy remainder envelope on the environment event. -/
theorem initializationDirectTaylorH10CauchyEnvironmentEvent_markovCharge_le
    {n r M : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W tau : ℝ)
    (e : NonAmplitudeEnvironment n r) (hN : 0 < N)
    (he : e ∈ initializationDirectTaylorH10CauchyEnvironmentEvent
      n r N nodeBound energyBound biasBound ε W)
    (hM : 10 ≤ M) (htau : 0 ≤ tau) {radius : ℝ} (hradius : 0 < radius) :
    ENNReal.ofReal ((1 / 3 : ℝ) *
      (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
        sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) ^ 2 /
        radius ^ 2) ≤
      ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          initializationDirectTaylorH10CauchyRemainderEnvelope
            n r N energyBound ε W M) ^ 2 /
          radius ^ 2) := by
  apply ENNReal.ofReal_le_ofReal
  have hremainder :=
    initializationDirectTaylorH10CauchyEnvironmentEvent_remainderHSNorm_le
      N nodeBound energyBound biasBound ε W e hN he M hM
  have htauRoot : 0 ≤ tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) :=
    mul_nonneg htau (Real.sqrt_nonneg _)
  have hraw : 0 ≤ sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM := by
    unfold sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm
    exact Real.sqrt_nonneg _
  have henvelope : 0 ≤
      initializationDirectTaylorH10CauchyRemainderEnvelope n r N energyBound ε W M := by
    unfold initializationDirectTaylorH10CauchyRemainderEnvelope
    exact Real.sqrt_nonneg _
  have hsum : tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
      sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM ≤
      tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
        initializationDirectTaylorH10CauchyRemainderEnvelope n r N energyBound ε W M :=
    by
      simpa only [add_comm, add_left_comm, add_assoc] using
        (add_le_add_left hremainder
          (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ)))
  have hsq : (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
      sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) ^ 2 ≤
      (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
        initializationDirectTaylorH10CauchyRemainderEnvelope n r N energyBound ε W M) ^ 2 :=
    (sq_le_sq₀ (add_nonneg htauRoot hraw) (add_nonneg htauRoot henvelope)).mpr hsum
  calc
    (1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) ^ 2 /
          radius ^ 2 =
        (1 / 3 : ℝ) *
          ((tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
            sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) ^ 2 /
            radius ^ 2) := by ring
    _ ≤ (1 / 3 : ℝ) *
        ((tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          initializationDirectTaylorH10CauchyRemainderEnvelope n r N energyBound ε W M) ^ 2 /
          radius ^ 2) :=
      mul_le_mul_of_nonneg_left
        (div_le_div₀ (sq_nonneg _) hsq (sq_pos_of_pos hradius) le_rfl)
        (by norm_num)
    _ = (1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          initializationDirectTaylorH10CauchyRemainderEnvelope n r N energyBound ε W M) ^ 2 /
          radius ^ 2 := by ring

end

end MMNNTrain
