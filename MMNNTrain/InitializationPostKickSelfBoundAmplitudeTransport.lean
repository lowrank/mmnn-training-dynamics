import MMNNTrain.InitializationOuterWeightUniformProjectedEnergySelfBound
import MMNNTrain.InitializationPostKickProjectedRowAmplitudeTransport
import MMNNTrain.InitializationSharpTargetOperatorPL
import MMNNTrain.InitializationProjectedRowNetScaleBudget

/-!
# Uniform projected-row event to the literal stopped-ball amplitude block

The self-bounded sphere-net event replaces the earlier row-truncated event in
the concrete amplitude-synthesis motion and deterministic PL handoff.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The self-bounded net event gives the manuscript-scale motion of the
literal output-amplitude synthesis on the stopped ball. -/
theorem initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_selfBound
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (z : InitializationCoordinate n r → ℝ) (T ρ : ℝ)
    (hgood : z ∉ initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent n r T)
    (hcalibration : 4 * T * ((n : ℝ) + 1) ≤
      4 * (n : ℝ) ^ 2 / (r : ℝ))
    (center parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance center parameters ≤ ρ) :
    ‖normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 parameters -
        normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 center‖ ≤
      2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ := by
  have hsharp : z ∉
      initializationOuterWeightUniformProjectedEnergySharpBadEvent n r 0 (2 * T) := by
    intro hs
    obtain ⟨w, hw, hlarge⟩ := hs
    apply hgood
    refine ⟨w, hw, ?_⟩
    convert hlarge using 1; ring
  apply initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_manuscriptScale
    hn hr z 0 (2 * T) ρ hsharp ?_ center parameters hball
  convert hcalibration using 1; ring

/-- The finite-net size condition directly supplies the manuscript-scale
amplitude motion, without a separately postulated row-energy calibration. -/
theorem initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_netSize
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (z : InitializationCoordinate n r → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsize : (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) +
      Real.log δ⁻¹ ≤ (n : ℝ) / 40)
    (hgood : z ∉ initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent n r
      (initializationOuterWeightProjectedEnergyNetThreshold n r δ))
    (ρ : ℝ) (center parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance center parameters ≤ ρ) :
    ‖normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 parameters -
        normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 center‖ ≤
      2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ := by
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hrReal : (0 : ℝ) < r := by exact_mod_cast hr
  have hT := initializationOuterWeightProjectedEnergyNetThreshold_le_half_div_of_size
    n r hr hδ hsize
  have hmul := mul_le_mul_of_nonneg_right hT
    (show 0 ≤ 4 * ((n : ℝ) + 1) by positivity)
  have hcalibration :
      4 * initializationOuterWeightProjectedEnergyNetThreshold n r δ *
        ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ 2 / (r : ℝ) := by
    calc
      _ ≤ 4 * ((n : ℝ) / (2 * (r : ℝ))) * ((n : ℝ) + 1) := by
        nlinarith [hmul]
      _ ≤ 4 * (n : ℝ) ^ 2 / (r : ℝ) := by
        rw [show 4 * ((n : ℝ) / (2 * (r : ℝ))) * ((n : ℝ) + 1) =
          (2 * (n : ℝ) * ((n : ℝ) + 1)) / (r : ℝ) by ring]
        apply (div_le_div_iff₀ hrReal hrReal).2 ?_
        nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
          (show 0 ≤ (n : ℝ) - 1 by linarith)]
  exact initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_selfBound
    hn hr z (initializationOuterWeightProjectedEnergyNetThreshold n r δ) ρ
    hgood hcalibration center parameters hball

/-- Failure of manuscript-scale amplitude-synthesis motion somewhere in a
trainable ball, allowing even the center to depend on the random sample. -/
def initializationPostKickAmplitudeMotionBadEvent (n r : ℕ) (ρ : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ center parameters : TrainableParameters n r,
    trainableEuclideanDistance center parameters ≤ ρ ∧
      2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ <
        ‖normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 parameters -
          normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 center‖}

/-- The concrete stopped-ball amplitude motion inherits the single finite-net
failure budget, assuming the explicit net entropy fits the sample count. -/
theorem initializationPostKickAmplitudeMotionBadEvent_measureReal_le
    (n r : ℕ) (hn : n ≠ 0) (hr : 0 < r) (ρ : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hsize : (r : ℝ) * Real.log ((8 * r + 1 : ℕ) : ℝ) +
      Real.log δ⁻¹ ≤ (n : ℝ) / 40) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickAmplitudeMotionBadEvent n r ρ) ≤ δ := by
  have hsubset : initializationPostKickAmplitudeMotionBadEvent n r ρ ⊆
      initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent n r
        (initializationOuterWeightProjectedEnergyNetThreshold n r δ) := by
    intro z hz
    by_contra hgood
    obtain ⟨center, parameters, hball, hlarge⟩ := hz
    have hmotion :=
      initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_netSize
        hn hr z hδ hsize hgood ρ center parameters hball
    exact (not_lt_of_ge hmotion) hlarge
  exact (measureReal_mono hsubset).trans
    (initializationOuterWeightUniformProjectedEnergySelfBound_badEvent_measureReal_le
      n r hr hδ)

/-- Under the separate target-ridge and relative-residual inputs, the same
finite-net event supplies the literal stopped-ball product-tangent PL field. -/
theorem RealTrigPolynomial.productTangentKernelEnergyLowerOnTrainableBall_of_selfBound
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (z : InitializationCoordinate n r → ℝ) (T ρ kappa relativeError : ℝ)
    (hgood : z ∉ initializationOuterWeightUniformProjectedEnergySelfBoundBadEvent n r T)
    (hcalibration : 4 * T * ((n : ℝ) + 1) ≤
      4 * (n : ℝ) ^ 2 / (r : ℝ))
    (hkappa : 0 ≤ kappa) (hrelativeError : 0 ≤ relativeError)
    (hrelativeError_lt_one : relativeError < 1)
    (center : TrainableParameters n r)
    (htarget : ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
      kappa * ‖f‖ ^ 2 ≤
        inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1 center f) f)
    (hresidual : ∀ parameters, trainableEuclideanDistance center parameters ≤ ρ →
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
        target.targetL2StarProjection
          (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        relativeError *
          ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖) :
    ProductTangentKernelEnergyLowerOnTrainableBall
      (decodeInitialization z).1 center target.eval ρ
      ((n : ℝ) * (2 * ((kappa * (1 - relativeError) ^ 2 - 2 * relativeError) -
        4 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ))) := by
  have hmotion (parameters : TrainableParameters n r)
      (hball : trainableEuclideanDistance center parameters ≤ ρ) :
      ‖normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 center -
        normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 parameters‖ ≤
          2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ := by
    rw [norm_sub_rev]
    exact initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_selfBound
      hn hr z T ρ hgood hcalibration center parameters hball
  have hpl := target.productTangentKernelEnergyLowerOnTrainableBall_of_amplitudeSynthesisMotion
    (decodeInitialization z).1 center ρ kappa relativeError
      (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ)
      hkappa hrelativeError hrelativeError_lt_one hn htarget hresidual hmotion
  convert hpl using 1; ring

#print axioms initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_selfBound
#print axioms initialization_norm_sub_normalizedOutputFeatureEuclideanSynthesis_le_of_netSize
#print axioms initializationPostKickAmplitudeMotionBadEvent_measureReal_le
#print axioms RealTrigPolynomial.productTangentKernelEnergyLowerOnTrainableBall_of_selfBound

end

end MMNNTrain
