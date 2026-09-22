import MMNNTrain.InitializationFullEntryCompactifiedExactScoreFiniteNetTail
import MMNNTrain.InitializationFrozenResidualCompactifiedChordExplicitScoreTail

/-!
The explicit determinant-event score tail, union-bounded over the concrete
compactified endpoint grid.

All analytic determinant and conditional-amplitude premises remain visible.
The only new bookkeeping is the exact conversion between Euclidean norm
squared and coordinate energy, followed by the `(N+1)^2` finite ledger.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- Radius paid when the exact-score endpoint modulus moves an arbitrary
endpoint to the `N`-grid. -/
def compactifiedExactScoreFiniteNetInflatedRadius {n r : ℕ} (N : ℕ)
    (B A W : ℝ) (target : RealTrigPolynomial) (scoreRadius : ℝ) : ℝ :=
  scoreRadius + Real.sqrt (r : ℝ) *
    ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * (4 / N)

/-- The common explicit failure charge at one endpoint-grid node. -/
def compactifiedExactScoreExplicitNodeFailureCharge
    (n r M sourceMesh kernelMesh : ℕ) (B A W H : ℝ)
    (target : RealTrigPolynomial)
    (sectionEpsilon centeredEpsilon profileEpsilon deviation tau : ℝ)
    (amplitudeFailure : ℝ≥0∞)
    (coefficientRadius coefficientSigma amplitudeCap biasCap radius atlasSigma
      scoreThreshold : ℝ) : ℝ≥0∞ :=
  (compactifiedChordDeterminantFailureChargeENNReal n r sourceMesh kernelMesh
      B A W H sectionEpsilon centeredEpsilon profileEpsilon deviation tau +
    (amplitudeFailure +
      (ENNReal.ofReal ((√(2 * Real.pi) * coefficientSigma)⁻¹) *
        ENNReal.ofReal (2 * coefficientRadius)) ^ 5) +
    (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
        (2 * (trainableVariance n : ℝ)))) +
      ENNReal.ofReal (∑ _j : Fin n,
        2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
      ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2))) +
  ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
    (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
  (ENNReal.ofReal ((√(2 * Real.pi) * atlasSigma)⁻¹) *
    ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
      (scoreThreshold + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
        n r M A W H (B + target.coefficientSum) 1)))) ^ 5

/-- Instantiating the fixed-node explicit score tail at every endpoint-grid
node gives the uniform exact-score tail with the literal `(N+1)^2` ledger. -/
theorem measure_compactifiedExactScoreEndpointSmallEvent_le_of_explicit_detEvent_grid
    {n r N M sourceMesh kernelMesh : ℕ} (k : Fin n)
    (B A W H : ℝ) (target : RealTrigPolynomial)
    (G : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N} →
      NonAmplitudeEnvironment n r → Set (InitialAmplitudeEuclideanSpace n))
    {kappa coefficientRadius referenceFloor rho coefficientSigma : ℝ}
    {amplitudeFailure : ℝ≥0∞}
    {sectionEpsilon centeredEpsilon profileEpsilon deviation tau : ℝ}
    {amplitudeCap biasCap radius atlasSigma scoreRadius : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hN : 0 < N)
    (hsourceMesh : 0 < sourceMesh) (hkernelMesh : 0 < kernelMesh)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hcenteredEpsilon : 0 ≤ centeredEpsilon)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ s ∈ compactifiedChordSourceGrid kernelMesh,
      ∀ q ∈ compactifiedChordSourceGrid kernelMesh,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r s q)
    (htau : 0 ≤ tau)
    (hsectionError : 0 ≤ sectionEpsilon + 4 / (sourceMesh : ℝ))
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hrho : 0 ≤ rho)
    (hbudget : 8 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) +
      (centeredEpsilon + 4 *
        (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r kernelMesh tau))) ≤ rho)
    (hreferenceFloor : ∀ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
      referenceFloor ≤ Matrix.det
        (initializationGaussianChordReferenceWeightedFiveTestMatrix n r
          (uniformSineFeatureLimitCompactifiedChordCompactSection p.1.1 p.1.2)))
    (hrank : 2 * (M + 3) < r)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) *
      (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2))
    (hatlasSigmaSq : atlasSigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * (kappa * coefficientRadius ^ 2)) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2)) ^ 4)
    (hscoreRadius : 0 ≤ scoreRadius)
    (hthreshold : 0 ≤
      compactifiedExactScoreFiniteNetInflatedRadius (n := n) (r := r)
        N B A W target scoreRadius +
        initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
          (B + target.coefficientSum) 1)
    (hatlasSigma : 0 < atlasSigma)
    (hkappa : 0 < kappa) (hcoefficientRadius : 0 ≤ coefficientRadius)
    (hcoefficientSigma : 0 < coefficientSigma)
    (hcoefficientSigmaLower : coefficientSigma ^ 2 ≤ (1 / 3 : ℝ) *
      ((referenceFloor - 600 * rho * (2 + rho) ^ 4) / (5 : ℝ) ^ 4))
    (hgood : ∀ p, ∀ e ∈
      frozenResidualFiveRowGramDeterminantEvent n r M p.1.1 p.1.2
          (referenceFloor - 600 * rho * (2 + rho) ^ 4) ∩
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r,
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) (G p e)ᶜ ≤
          amplitudeFailure)
    (hlower : ∀ p, ∀ e ∈
      frozenResidualFiveRowGramDeterminantEvent n r M p.1.1 p.1.2
          (referenceFloor - 600 * rho * (2 + rho) ^ 4) ∩
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r, ∀ xi ∈ G p e,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
        target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)‖ ^ 2 ≤
        compactifiedChordConditionalCoefficientEnergy n r M target p.1.1 p.1.2 e xi)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hbiasCap : 0 ≤ biasCap)
    (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target scoreRadius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (fullEntryEvent n r B A W H)ᶜ +
        ((N + 1) ^ 2 : ℝ≥0∞) *
          compactifiedExactScoreExplicitNodeFailureCharge n r M sourceMesh kernelMesh
            B A W H target sectionEpsilon centeredEpsilon profileEpsilon deviation tau
            amplitudeFailure coefficientRadius coefficientSigma amplitudeCap biasCap radius
            atlasSigma
            (compactifiedExactScoreFiniteNetInflatedRadius (n := n) (r := r)
              N B A W target scoreRadius) := by
  let t := compactifiedExactScoreFiniteNetInflatedRadius (n := n) (r := r)
    N B A W target scoreRadius
  let failure := compactifiedExactScoreExplicitNodeFailureCharge
    n r M sourceMesh kernelMesh B A W H target sectionEpsilon centeredEpsilon profileEpsilon
      deviation tau amplitudeFailure coefficientRadius coefficientSigma amplitudeCap biasCap radius
      atlasSigma t
  have ht : 0 ≤ t := by
    dsimp only [t, compactifiedExactScoreFiniteNetInflatedRadius]
    have hcoefficient : 0 ≤
        (B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W) := by
      exact mul_nonneg
        (add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg n) hA))
          target.coefficientSum_nonneg)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hA) hW)
    exact add_nonneg hscoreRadius
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hcoefficient)
        (by positivity))
  apply measure_compactifiedExactScoreEndpointSmallEvent_le_of_grid_uniform
    B A W H hB hA hW target hn hN scoreRadius failure
  intro p
  have htail :=
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_explicit_detEvent_tail
      k B A W H target p.1.1 p.1.2 (G p) (Nat.ne_of_gt hn) hr hsourceMesh hkernelMesh
      hcenter hB hA hW hH hsectionEpsilon hcenteredEpsilon hprofileEpsilon hdeviation
      hdeviation_lt_reference htau hsectionError hsmall hrho hbudget (hreferenceFloor p)
      hrank hT hatlasSigmaSq ht hthreshold hatlasSigma hkappa hcoefficientRadius
      hcoefficientSigma hcoefficientSigmaLower (hgood p) (hlower p) hamplitudeCap hbiasCap
      hradius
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
            p.1.1 p.1.2 i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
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
    _ ≤ failure := by
      simpa only [failure, t, compactifiedExactScoreExplicitNodeFailureCharge] using htail

end

end MMNNTrain
