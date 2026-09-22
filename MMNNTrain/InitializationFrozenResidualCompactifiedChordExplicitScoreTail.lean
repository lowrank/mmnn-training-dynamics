import MMNNTrain.InitializationFrozenResidualCompactifiedChordScoreTail
import MMNNTrain.InitializationFrozenResidualCompactifiedChordDeterminantEventTail
import MMNNTrain.InitializationFrozenResidualFiveRowGramDeterminantEventMeasurability

/-!
The compactified-chord score tail with the determinant-event failure replaced
by its explicit initialization charge.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The literal determinant route to the small-score tail, with no abstract
non-amplitude-environment failure parameter. -/
theorem
    measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_explicit_detEvent_tail
    {n r M sourceMesh kernelMesh : ℕ} (k : Fin n)
    (B A W H : ℝ) (target : RealTrigPolynomial) (x y : ℝ)
    (G : NonAmplitudeEnvironment n r → Set (InitialAmplitudeEuclideanSpace n))
    {kappa u referenceFloor rho coefficientSigma : ℝ}
    {amplitudeFailure : ℝ≥0∞}
    {sectionEpsilon centeredEpsilon profileEpsilon deviation tau : ℝ}
    {amplitudeCap biasCap radius atlasSigma t : ℝ}
    (hn : n ≠ 0) (hr : 0 < r)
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
    (hreferenceFloor : referenceFloor ≤ Matrix.det
      (initializationGaussianChordReferenceWeightedFiveTestMatrix n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y)))
    (hrank : 2 * (M + 3) < r)
    (hT : 0 < 5 * (outerWeightVariance r : ℝ) *
      (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2))
    (hatlasSigmaSq : atlasSigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * (kappa * u ^ 2)) ^ 5 * (1 / 32 : ℝ) /
        (5 * (outerWeightVariance r : ℝ) *
          (amplitudeCap ^ 2 * (biasCap + target.coefficientSum + radius) ^ 2)) ^ 4)
    (ht : 0 ≤ t)
    (hthreshold : 0 ≤
      t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
        (B + target.coefficientSum) 1)
    (hatlasSigma : 0 < atlasSigma)
    (hkappa : 0 < kappa) (hu : 0 ≤ u) (hcoefficientSigma : 0 < coefficientSigma)
    (hcoefficientSigmaLower : coefficientSigma ^ 2 ≤ (1 / 3 : ℝ) *
      ((referenceFloor - 600 * rho * (2 + rho) ^ 4) / (5 : ℝ) ^ 4))
    (hgood : ∀ e ∈
      frozenResidualFiveRowGramDeterminantEvent n r M x y
          (referenceFloor - 600 * rho * (2 + rho) ^ 4) ∩
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r,
      ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r)) (G e)ᶜ ≤
          amplitudeFailure)
    (hlower : ∀ e ∈
      frozenResidualFiveRowGramDeterminantEvent n r M x y
          (referenceFloor - 600 * rho * (2 + rho) ^ 4) ∩
        nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r, ∀ xi ∈ G e,
      kappa * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target.eval
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) target.continuous_eval
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)‖ ^ 2 ≤
        compactifiedChordConditionalCoefficientEnergy n r M target x y e xi)
    (hamplitudeCap : 0 ≤ amplitudeCap) (hbiasCap : 0 ≤ biasCap)
    (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2 ≤
          t ^ 2} ≤
      (compactifiedChordDeterminantFailureChargeENNReal n r sourceMesh kernelMesh
          B A W H sectionEpsilon centeredEpsilon profileEpsilon deviation tau +
        (amplitudeFailure +
          (ENNReal.ofReal ((√(2 * Real.pi) * coefficientSigma)⁻¹) *
            ENNReal.ofReal (2 * u)) ^ 5) +
        (ENNReal.ofReal (2 * Real.exp (-biasCap ^ 2 /
            (2 * (trainableVariance n : ℝ)))) +
          ENNReal.ofReal (∑ _j : Fin n,
            2 * Real.exp (-amplitudeCap ^ 2 / (2 * (1 / 3 : ℝ)))) +
          ENNReal.ofReal ((1 / 3 : ℝ) / radius ^ 2))) +
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
      (ENNReal.ofReal ((√(2 * Real.pi) * atlasSigma)⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) *
          (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope n r M A W H
            (B + target.coefficientSum) 1)))) ^ 5 := by
  apply measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_frozenResidualFiveGram_detEvent
    B A W H target x y G hn hcenter hB hA hW hH hrank hT hatlasSigmaSq ht hthreshold
      hatlasSigma hkappa hu hcoefficientSigma
  · exact measure_map_frozenResidualFiveRowGramDeterminantEvent_compl_le
      k B A W H x y
        (measurableSet_frozenResidualFiveRowGramDeterminantEvent n r M x y _)
        hn hr hsourceMesh hkernelMesh hB hA hW hH hsectionEpsilon hcenteredEpsilon
        hprofileEpsilon hdeviation hdeviation_lt_reference htau hcenter hsectionError
        hsmall hrho hbudget hreferenceFloor
  · exact hcoefficientSigmaLower
  · exact hgood
  · exact hlower
  · exact hamplitudeCap
  · exact hbiasCap
  · exact hradius

end

end MMNNTrain
