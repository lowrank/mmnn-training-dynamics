import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
import MMNNTrain.InitializationComplexOuterCauchyH10Tail

/-!
The radius-two source-circle Cauchy bridge for the row-energy full-hidden
outer-feature event.

The event supplies a disk bound at radius seven with the sharper outer-row
energy modulus.  Every source circle of radius two over `[0,1]` maps into
that disk under `z ↦ 2z - 1`, so the bound gives per-column geometric `H^10`
Taylor tails.  This file deliberately has no field aggregation, probability,
or training-rate conclusion.
-/

namespace MMNNTrain

open Metric Set MeasureTheory

noncomputable section

/-- The radius-two source-circle amplitude supplied by the row-energy
full-hidden outer-feature event. -/
def initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) : ℝ :=
  Real.exp (initializationComplexDiskLatticeFullHiddenOuterRowEnergyPhaseEnvelope
    n r 7 N energyBound ε σ)

/-- The corresponding radius-two amplitude for one cosine--outer-weight
response column. -/
def initializationComplexDiskLatticeFullHiddenOuterRowEnergyWeightCosineFeatureCauchyAmplitude
    (n r : ℕ) (N : ℕ) (energyBound ε σ : ℝ) : ℝ :=
  √σ * initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
    n r N energyBound ε σ

private theorem norm_sourceCircle_image_le_seven
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ sphere (y : ℂ) 2) : ‖2 * z - 1‖ ≤ 7 := by
  have hdist : ‖z - (y : ℂ)‖ = 2 := by
    simpa only [mem_sphere, dist_eq_norm] using hz
  have hy_norm : ‖(y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  have hz_norm : ‖z‖ ≤ 3 := by
    calc
      ‖z‖ = ‖(z - (y : ℂ)) + y‖ := by
        congr 1
        ring
      _ ≤ ‖z - (y : ℂ)‖ + ‖(y : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 + 1 := add_le_add (le_of_eq hdist) hy_norm
      _ = 3 := by norm_num
  calc
    ‖2 * z - 1‖ ≤ ‖2 * z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 * ‖z‖ + 1 := by norm_num [norm_mul]
    _ ≤ 2 * 3 + 1 := by gcongr
    _ = 7 := by norm_num

/-- The row-energy full-hidden outer-feature event gives a radius-two source
circle bound for every initialized outer sine feature. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_sourceTaylorRescaledComplexOuterFeature_circle_bound
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    {z : InitializationCoordinate n r → ℝ} (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (k : Fin n) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (ζ : ℂ) (hζ : ζ ∈ sphere (y : ℂ) 2) :
    ‖sourceTaylorRescaledComplexOuterFeature
      (decodeInitialization z).1 (decodeInitialization z).2 k ζ‖ ≤
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
        n r N energyBound ε σ := by
  unfold sourceTaylorRescaledComplexOuterFeature
  simpa only [initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude]
    using initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_complexOuterFeature_bound
      (R := 7) N nodeBound energyBound biasBound ε σ (by norm_num) hN hz k
      (norm_sourceCircle_image_le_seven hy hζ)

/-- The same row-energy event gives a radius-two source-circle bound for
every cosine--outer-weight response column. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_sourceTaylorRescaledComplexOuterWeightCosineFeature_circle_bound
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    {z : InitializationCoordinate n r → ℝ} (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (k : Fin n) (i : Fin r) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (ζ : ℂ) (hζ : ζ ∈ sphere (y : ℂ) 2) :
    ‖sourceTaylorRescaledComplexOuterWeightCosineFeature
      (decodeInitialization z).1 (decodeInitialization z).2 k i ζ‖ ≤
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyWeightCosineFeatureCauchyAmplitude
        n r N energyBound ε σ := by
  unfold sourceTaylorRescaledComplexOuterWeightCosineFeature
  simpa only [initializationComplexDiskLatticeFullHiddenOuterRowEnergyWeightCosineFeatureCauchyAmplitude,
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude]
    using initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_complexOuterWeightCosineFeature_bound
      (R := 7) N nodeBound energyBound biasBound ε σ (by norm_num) hN hz k i
      (norm_sourceCircle_image_le_seven hy hζ)

/-- The source-circle bound gives the per-column outer-feature direct-Taylor
`H^10` tail with geometric factor `1/2`. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_of_complex
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    {z : InitializationCoordinate n r → ℝ} (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    normalizedIntervalH10Norm
      (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k -
        sourcePolynomialTest (sourceTaylorPolynomial
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) M))
      ((contDiff_of_contDiff_sourceTaylorRescaled
        (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) 10
        ((contDiff_sourceTaylorRescaled_outerFeature (M + 1)
          (decodeInitialization z).1 (decodeInitialization z).2 k).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest (sourceTaylorPolynomial
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) M) 10)) ≤
      √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
          n r N energyBound ε σ) (2 : ℝ)⁻¹ m ^ 2) := by
  exact normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_of_complex
    (decodeInitialization z).1 (decodeInitialization z).2 k M hM
    (A := initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureCauchyAmplitude
      n r N energyBound ε σ) (R := 2) (by norm_num) fun y hy ζ hζ =>
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_sourceTaylorRescaledComplexOuterFeature_circle_bound
        N nodeBound energyBound biasBound ε σ hN hz k y hy ζ hζ

/-- The same source-circle estimate gives the per-column cosine--outer-weight
response direct-Taylor `H^10` tail with geometric factor `1/2`. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le_of_complex
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    {z : InitializationCoordinate n r → ℝ} (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε σ)
    (k : Fin n) (i : Fin r) (M : ℕ) (hM : 10 ≤ M) :
    normalizedIntervalH10Norm
      (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i -
        sourcePolynomialTest (sourceTaylorPolynomial
          (outerWeightCosineFeature (decodeInitialization z).1
            (decodeInitialization z).2 k i) M))
      ((contDiff_of_contDiff_sourceTaylorRescaled
        (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i) 10
        ((contDiff_sourceTaylorRescaled_outerWeightCosineFeature (M + 1)
          (decodeInitialization z).1 (decodeInitialization z).2 k i).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest (sourceTaylorPolynomial
          (outerWeightCosineFeature (decodeInitialization z).1
            (decodeInitialization z).2 k i) M) 10)) ≤
      √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyWeightCosineFeatureCauchyAmplitude
          n r N energyBound ε σ) (2 : ℝ)⁻¹ m ^ 2) := by
  exact normalizedIntervalH10Norm_sub_outerWeightCosineFeature_sourceTaylorPolynomial_le_of_complex
    (decodeInitialization z).1 (decodeInitialization z).2 k i M hM
    (A := initializationComplexDiskLatticeFullHiddenOuterRowEnergyWeightCosineFeatureCauchyAmplitude
      n r N energyBound ε σ) (R := 2) (by norm_num) fun y hy ζ hζ =>
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_sourceTaylorRescaledComplexOuterWeightCosineFeature_circle_bound
        N nodeBound energyBound biasBound ε σ hN hz k i y hy ζ hζ

end

end MMNNTrain
