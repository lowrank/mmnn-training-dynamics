import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalReferenceCosineCommonEvent
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
The finite matrix underlying the full reference-cosine residual analysis map.

The exact small-ball map has a finite Euclidean domain and codomain.  This
module identifies it with its literal cosine--sine-section coefficient
matrix, without asserting a margin or a probability estimate for that matrix.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The all-cosine analysis coefficient of one amplitude-linear frozen
residual section.  Rows are cosine tests and columns are amplitude
coordinates. -/
def frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i k ↦ Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ *
    (Real.sqrt (n : ℝ))⁻¹ *
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) i)
        (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k)

/-- The Euclidean linear map represented by the literal all-cosine analysis
coefficient matrix. -/
noncomputable def frozenHiddenTaylorConditionalAllCosineResidualAnalysisEuclideanLinearMap
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
    (n := n) (r := r) (M := M) e v hv).toEuclideanLin

/-- Coordinate formula for the finite all-cosine analysis map. -/
theorem frozenHiddenTaylorConditionalAllCosineResidualAnalysisEuclideanLinearMap_apply
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (xi : InitialAmplitudeEuclideanSpace n) (i : Fin n) :
    frozenHiddenTaylorConditionalAllCosineResidualAnalysisEuclideanLinearMap
      (n := n) (r := r) (M := M) e v hv xi i =
      ∑ k,
        frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
          (n := n) (r := r) (M := M) e v hv i k * xi k := by
  change (Matrix.toLin' (frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
    (n := n) (r := r) (M := M) e v hv)
    ((EuclideanSpace.equiv (Fin n) ℝ) xi)) i = _
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro k _
  rfl

/-- Pairing one frozen cosine row with the amplitude-linear residual section
has its explicit sine-section coordinate expansion. -/
theorem inner_frozenHiddenTaylorConditionalCosineFeature_amplitudeLinearMap_apply
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v)
    (xi : InitialAmplitudeEuclideanSpace n) (i : Fin n) :
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) i)
      (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv xi) =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ k, (EuclideanSpace.equiv (Fin n) ℝ xi k) *
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) i)
          (frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k) := by
  rw [frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap_apply, inner_smul_right,
    inner_sum]
  simp only [inner_smul_right]

/-- The finite all-cosine matrix is exactly the covariance-scaled map in the
reference-cosine fifth-small-ball calculation. -/
theorem frozenHiddenTaylorConditionalAllCosineResidualAnalysisEuclideanLinearMap_eq_exact
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ) (hv : Continuous v) :
    frozenHiddenTaylorConditionalAllCosineResidualAnalysisEuclideanLinearMap
      (n := n) (r := r) (M := M) e v hv =
      (Real.sqrt (1 / 3 : ℝ) •
        (RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
          (frozenHiddenTaylorConditionalReferenceCosineAllTests
            (n := n) (r := r) (M := M) e)).comp
          (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap
            n r M e v hv)).toLinearMap := by
  apply LinearMap.ext
  intro xi
  ext i
  rw [frozenHiddenTaylorConditionalAllCosineResidualAnalysisEuclideanLinearMap_apply]
  symm
  change Real.sqrt (1 / 3 : ℝ) *
      RealTrigPolynomial.sourceInitialAmplitudeOutputFiniteTestPostcompose
        (frozenHiddenTaylorConditionalReferenceCosineAllTests (n := n) (r := r) (M := M) e)
        (frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv xi) i = _
  rw [frozenHiddenTaylorConditionalReferenceCosineAllTests,
    sourceInitialAmplitudeOutputFiniteTestPostcompose_referenceCosineRowCombination_apply]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [inner_frozenHiddenTaylorConditionalCosineFeature_amplitudeLinearMap_apply]
  unfold frozenHiddenTaylorConditionalAllCosineResidualAnalysisMatrix
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = _ * (EuclideanSpace.equiv (Fin n) ℝ xi k)
  ring

/-- The common-event tail with the full cosine family can be stated directly
in terms of its finite coefficient matrix. -/
theorem
    measure_compactifiedChordConditionalCoefficientEnergy_le_of_allCosineMatrix_frequencyUnit_on
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (x y : ℝ)
    (E : Set (NonAmplitudeEnvironment n r)) (hE : MeasurableSet E)
    (hfrequency : ∀ e ∈ E, e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {covarianceRadius biasCap envelopeRadius q sigma u : ℝ}
    (hcovarianceRadius : 0 < covarianceRadius) (hbiasCap : 0 ≤ biasCap)
    (hbias : ∀ e ∈ E, |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (henvelopeRadius : 0 < envelopeRadius) (hu : 0 ≤ u) (hsigma : 0 < sigma)
    (hbudget : q + covarianceRadius *
      (biasCap + target.coefficientSum + envelopeRadius) ^ 2 ≤ u ^ 2 / 3)
    (hsingular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      (frozenHiddenTaylorConditionalAllCosineResidualAnalysisEuclideanLinearMap
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)) 4) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | compactifiedChordConditionalCoefficientEnergy n r M target x y
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) ≤ q} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r) Eᶜ +
        (ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / covarianceRadius ^ 2) +
          ENNReal.ofReal ((1 / 3 : ℝ) / envelopeRadius ^ 2) +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5) := by
  apply measure_compactifiedChordConditionalCoefficientEnergy_le_of_allCosine_frequencyUnit_on
    hn target x y E hE hfrequency hcovarianceRadius hbiasCap hbias henvelopeRadius hu hsigma
    hbudget
  intro e he
  rw [← frozenHiddenTaylorConditionalAllCosineResidualAnalysisEuclideanLinearMap_eq_exact]
  exact hsingular e he

end

end MMNNTrain
