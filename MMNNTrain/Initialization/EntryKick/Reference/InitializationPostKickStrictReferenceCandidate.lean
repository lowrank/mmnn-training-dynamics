import MMNNTrain.Initialization.EntryKick.Output.InitializationActualPostKickStrictSplitBridge
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationNonAmplitudeAmplitudeReconstruction
import MMNNTrain.Model.Operators.OuterFeatureSynthesis

/-!
The literal frozen-high reference candidate for the post-first-kick covariance.

For a non-amplitude environment and an exposed strict-high standardized
amplitude, we reinsert that high amplitude with zero complement, take the
actual simultaneous population-gradient step, and use the output-feature
synthesis at those updated parameters as a linear map of a fresh complementary
Euclidean source vector.  Thus its covariance is exactly the ordinary
normalized output-feature covariance of this frozen-high one-kick network.

This construction does not prove that the actual post-kick covariance is close
to the frozen-high covariance, that the candidate is jointly measurable in its
conditioning variables, or that it has small effective dimension.  Those are
kept as explicit assumptions when it is installed in
`InitializationPostFirstKickStrictReferenceCondition`.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The Euclidean source map whose covariance is the normalized covariance of
an arbitrary finite family of MMNN output features. -/
noncomputable def normalizedOutputFeatureEuclideanSynthesis
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (Real.sqrt (n : ℝ))⁻¹ •
    ({
      toFun := fun xi ↦ outerFeatureSynthesis fixed parameters
        (EuclideanSpace.equiv (Fin n) ℝ xi)
      map_add' := by
        intro xi zeta
        unfold outerFeatureSynthesis
        simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c xi
        unfold outerFeatureSynthesis
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
        rfl
    } : InitialAmplitudeEuclideanSpace n →ₗ[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure).toContinuousLinearMap

/-- Expanding the normalized output-feature source map gives the expected
`n⁻¹ᐟ²`-scaled synthesis. -/
theorem normalizedOutputFeatureEuclideanSynthesis_apply
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    normalizedOutputFeatureEuclideanSynthesis fixed parameters xi =
      (Real.sqrt (n : ℝ))⁻¹ • outerFeatureSynthesis fixed parameters
        (EuclideanSpace.equiv (Fin n) ℝ xi) :=
  rfl

/-- On a Euclidean coordinate vector, normalized synthesis is the associated
normalized output feature. -/
theorem normalizedOutputFeatureEuclideanSynthesis_basisFun
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (k : Fin n) :
    normalizedOutputFeatureEuclideanSynthesis fixed parameters
        (EuclideanSpace.basisFun (Fin n) ℝ k) =
      (Real.sqrt (n : ℝ))⁻¹ • outerFeatureL2 fixed parameters k := by
  rw [normalizedOutputFeatureEuclideanSynthesis_apply]
  simp [outerFeatureSynthesis]

private theorem normalizedOutputFeatureEuclideanSynthesis_apply_eq_sum_basisFun
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    normalizedOutputFeatureEuclideanSynthesis fixed parameters xi =
      ∑ k, xi k • normalizedOutputFeatureEuclideanSynthesis fixed parameters
        (EuclideanSpace.basisFun (Fin n) ℝ k) := by
  nth_rw 1 [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr xi]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr]

/-- The adjoint of normalized synthesis is the vector of normalized feature
correlations. -/
theorem normalizedOutputFeatureEuclideanSynthesis_adjoint_apply
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    ContinuousLinearMap.adjoint
      (normalizedOutputFeatureEuclideanSynthesis fixed parameters) f k =
      (Real.sqrt (n : ℝ))⁻¹ * inner ℝ (outerFeatureL2 fixed parameters k) f := by
  calc
    ContinuousLinearMap.adjoint
        (normalizedOutputFeatureEuclideanSynthesis fixed parameters) f k =
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
          (ContinuousLinearMap.adjoint
            (normalizedOutputFeatureEuclideanSynthesis fixed parameters) f) := by
          rw [EuclideanSpace.basisFun_inner]
    _ = inner ℝ
        (normalizedOutputFeatureEuclideanSynthesis fixed parameters
          (EuclideanSpace.basisFun (Fin n) ℝ k)) f := by
          rw [ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by
          rw [normalizedOutputFeatureEuclideanSynthesis_basisFun]
          simp only [inner_smul_left, starRingEnd_apply, star_trivial]

/-- The covariance of normalized Euclidean synthesis is the normalized finite
output-feature covariance. -/
theorem finiteSourceFeatureCovariance_normalizedOutputFeatureEuclideanSynthesis
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    finiteSourceFeatureCovariance
      (normalizedOutputFeatureEuclideanSynthesis fixed parameters) =
      normalizedOutputFeatureCovariance fixed parameters := by
  apply ContinuousLinearMap.ext
  intro f
  rw [finiteSourceFeatureCovariance, ContinuousLinearMap.comp_apply,
    normalizedOutputFeatureEuclideanSynthesis_apply_eq_sum_basisFun,
    normalizedOutputFeatureCovariance_apply_eq_outerFeatureL2]
  simp_rw [normalizedOutputFeatureEuclideanSynthesis_adjoint_apply,
    normalizedOutputFeatureEuclideanSynthesis_basisFun]
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let phi : Fin n → Lp ℝ 2 normalizedIntervalMeasure := fun k ↦
    outerFeatureL2 fixed parameters k
  change ∑ k, (c * inner ℝ (phi k) f) • c • phi k =
    (n : ℝ)⁻¹ • ∑ k, (inner ℝ (phi k) f) • phi k
  have hscale : c ^ 2 = (n : ℝ)⁻¹ := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hterm (k : Fin n) :
      (c * inner ℝ (phi k) f) • c • phi k =
        c ^ 2 • ((inner ℝ (phi k) f) • phi k) := by
    simp only [smul_smul]
    congr 1
    ring
  simp_rw [hterm]
  rw [← Finset.smul_sum, hscale]

/-- The actual initialization sample formed from a frozen environment and an
exposed standardized strict-high amplitude, with all complementary amplitudes
set to zero. -/
noncomputable def initializationPostFirstKickStrictFrozenHighSample
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    InitializationCoordinate n r → ℝ :=
  nonAmplitudeEnvironmentAmplitudeLift n r e
    ((Real.sqrt (n : ℝ))⁻¹ • EuclideanSpace.equiv (Fin n) ℝ high)

/-- Removing amplitudes from the frozen-high sample recovers its prescribed
non-amplitude environment. -/
theorem nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    nonAmplitudeEnvironmentTuple n r (initializationPostFirstKickStrictFrozenHighSample e high) =
      e :=
  nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentAmplitudeLift e _

/-- At nonzero width, the standardized amplitude of the frozen-high sample is
the exposed Euclidean high component itself. -/
theorem initializationStandardizedOutputAmplitudeEuclideanVector_postFirstKickStrictFrozenHighSample
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (high : InitialAmplitudeEuclideanSpace n) :
    initializationStandardizedOutputAmplitudeEuclideanVector n r
      (initializationPostFirstKickStrictFrozenHighSample e high) = high := by
  have hpos : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  change (EuclideanSpace.equiv (Fin n) ℝ).symm
      (Real.sqrt (n : ℝ) •
        ((Real.sqrt (n : ℝ))⁻¹ • EuclideanSpace.equiv (Fin n) ℝ high)) = high
  rw [smul_smul, mul_inv_cancel₀ hsqrt]
  simp

/-- The literal one-kick trainable parameters based at the frozen-high sample. -/
noncomputable def initializationPostFirstKickStrictFrozenHighParameters
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    TrainableParameters n r :=
  simultaneousStep
    (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).2
    (populationGradient
      (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).1
      (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).2
      target.eval)
    eta

/-- The literal post-kick covariance of the frozen-high network. -/
noncomputable def initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  normalizedOutputFeatureCovariance
    (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).1
    (initializationPostFirstKickStrictFrozenHighParameters target eta e high)

/-- The candidate high-conditioned feature map: freeze the actual high
amplitude, take its literal first kick, and synthesize a fresh complementary
standardized source vector through the resulting output features. -/
noncomputable def initializationPostFirstKickStrictReferenceCandidateFeatureMap
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  normalizedOutputFeatureEuclideanSynthesis
    (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).1
    (initializationPostFirstKickStrictFrozenHighParameters target eta e high)

/-- The candidate map applied to a complementary source vector is exactly
the normalized output-feature synthesis at the frozen-high one-kick network. -/
theorem initializationPostFirstKickStrictReferenceCandidateFeatureMap_apply
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high xi : InitialAmplitudeEuclideanSpace n) :
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high xi =
      (Real.sqrt (n : ℝ))⁻¹ • outerFeatureSynthesis
        (decodeInitialization (initializationPostFirstKickStrictFrozenHighSample e high)).1
        (initializationPostFirstKickStrictFrozenHighParameters target eta e high)
        (EuclideanSpace.equiv (Fin n) ℝ xi) := by
  rw [initializationPostFirstKickStrictReferenceCandidateFeatureMap,
    normalizedOutputFeatureEuclideanSynthesis_apply]

/-- With the environment and strict-high amplitude fixed, the candidate is a
continuous linear map of the remaining complementary source vector.  The
stronger joint measurability in the conditioning variables is intentionally
not inferred from this fiberwise fact. -/
theorem continuous_initializationPostFirstKickStrictReferenceCandidateFeatureMap
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    Continuous (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) :=
  (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high).continuous

/-- The candidate covariance is not an auxiliary operator: at nonzero width
it is exactly the literal output-feature covariance of the frozen-high first
kick. -/
theorem finiteSourceFeatureCovariance_postFirstKickStrictReferenceCandidate
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n) :
    finiteSourceFeatureCovariance
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) =
      initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta e high := by
  exact finiteSourceFeatureCovariance_normalizedOutputFeatureEuclideanSynthesis hn _ _

/-- Installing the literal frozen-high candidate in the strict-reference
interface requires exactly three remaining inputs: joint measurability of the
candidate, a shellwise comparison with the actual post-kick covariance, and
the finite-source effective-dimension bound. -/
noncomputable def initializationPostFirstKickStrictReferenceConditionOfCandidate
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ) (M : ℕ)
    (tau mu : ℝ) (hmu : 0 < mu) (shell : Set (InitializationCoordinate n r → ℝ))
    (dimensionBound covarianceError : ℝ)
    (hmeasurable : ∀ u : InitialAmplitudeEuclideanSpace n,
      Measurable (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2 u))
    (hcomparison : ∀ z, z ∈ shell →
      ‖initializationPostFirstKickOutputFeatureCovariance target eta z -
          initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta
            (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
        covarianceError)
    (heffectiveDimension : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      finiteSourceRidgeEffectiveDimension
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        mu hmu ≤ dimensionBound) :
    InitializationPostFirstKickStrictReferenceCondition target eta M tau mu hmu shell
      dimensionBound covarianceError where
  referenceFeatureMap := initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
  measurable_referenceFeatureMap_apply := hmeasurable
  covarianceApproximation := by
    intro z hz
    rw [finiteSourceFeatureCovariance_postFirstKickStrictReferenceCandidate target hn]
    exact hcomparison z hz
  effectiveDimension := heffectiveDimension

/-- The reference map of the installed candidate condition is definitionally
the frozen-high post-kick feature map. -/
theorem initializationPostFirstKickStrictReferenceConditionOfCandidate_referenceFeatureMap
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ) (M : ℕ)
    (tau mu : ℝ) (hmu : 0 < mu) (shell : Set (InitializationCoordinate n r → ℝ))
    (dimensionBound covarianceError : ℝ)
    (hmeasurable : ∀ u : InitialAmplitudeEuclideanSpace n,
      Measurable (fun eh : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta eh.1 eh.2 u))
    (hcomparison : ∀ z, z ∈ shell →
      ‖initializationPostFirstKickOutputFeatureCovariance target eta z -
          initializationPostFirstKickStrictFrozenHighOutputFeatureCovariance target eta
            (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
        covarianceError)
    (heffectiveDimension : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      finiteSourceRidgeEffectiveDimension
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        mu hmu ≤ dimensionBound) :
    (initializationPostFirstKickStrictReferenceConditionOfCandidate target hn eta M tau mu hmu
      shell dimensionBound covarianceError hmeasurable hcomparison heffectiveDimension).referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta :=
  rfl

end

end MMNNTrain
