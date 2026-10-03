import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandNullFieldGlobalTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreHSEventMeasurable

/-!
# Real-valued null-field tail from the Hilbert--Schmidt event

The conditional Gaussian null field is controlled by the finite squared-column
event. A nonnegative Hilbert--Schmidt event implies that event, so its real
failure ledger can be used directly in the literal null-field tail.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The literal cutoff-band null-field tail costs the real Hilbert--Schmidt
event failure plus its conditional Gaussian second-moment charge. -/
theorem measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_norm_ge_le_hs
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (hn : n ≠ 0) (sigma rho : ℝ) (hsigma : 0 ≤ sigma) (hsigma_tau : sigma ≤ tau)
    (hrho : 0 ≤ rho) {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖initializationPostFirstKickHighSmallNullErrorField target eta
        (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionLowerCutoffComplementVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖} ≤
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma)).real
        (initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho)ᶜ +
      (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := initializationActualStrictEnvironmentHigh (n := n) (r := r) M sigma
  let E := initializationAdaptiveCutoffBandCoreHSEvent condition sigma rho
  let F := initializationAdaptiveCutoffBandCoreHSSquaredEvent condition sigma rho
  let T : Set (InitializationCoordinate n r → ℝ) :=
    {z | radius ≤ ‖initializationPostFirstKickHighSmallNullErrorField target eta
      (nonAmplitudeEnvironmentTuple n r z)
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (sourceActualCompressionStrictCutoffBandVector (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau (sigma ^ 2)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (sourceActualCompressionLowerCutoffComplementVector (M := M)
        (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖}
  let q : ℝ := (1 / 3 : ℝ) * rho ^ 2 / radius ^ 2
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have htail : μ.real T ≤ (μ.map X).real Fᶜ + q := by
    have h := measure_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_norm_ge_le
      condition hreference hn sigma rho hsigma hsigma_tau hrho hradius
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h
    change (μ T).toReal ≤ ((μ.map X) Fᶜ + ENNReal.ofReal q).toReal at hreal
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq] at hreal
    exact hreal
  have hsubset : Fᶜ ⊆ Eᶜ := by
    intro x hx hE
    exact hx (initializationAdaptiveCutoffBandCoreHSEvent_subset_hsSquaredEvent
      condition sigma rho hrho hE)
  have hF : (μ.map X).real Fᶜ ≤ (μ.map X).real Eᶜ := measureReal_mono hsubset
  change μ.real T ≤ (μ.map X).real Eᶜ + q
  linarith

#print axioms
  measureReal_initializationPostFirstKickHighSmallNullErrorField_cutoffBand_norm_ge_le_hs

end

end MMNNTrain
