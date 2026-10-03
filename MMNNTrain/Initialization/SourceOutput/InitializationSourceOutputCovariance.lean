import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorLowRankResidual
import MMNNTrain.Model.Operators.OuterCovariancePerturbation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
The output-coordinate component of the initialized source map and its
finite-rank covariance.  This is an exact initialization representation
layer: it does not assert a covariance lower bound, an empirical estimate,
or a dynamical conclusion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The output `L²` coordinate of the Euclidean source-amplitude map. -/
noncomputable def sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (PiLp.proj 2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none).comp
    (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e)

/-- The output source coordinate is the source-normalized initial output
synthesis. -/
theorem sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e ξ =
      (Real.sqrt (n : ℝ))⁻¹ •
        initialOutputAmplitudeL2LinearMap e (EuclideanSpace.equiv (Fin n) ℝ ξ) := by
  rfl

/-- The initial environment synthesis is the ordinary outer-feature synthesis
at its canonical zero-amplitude lift, for every amplitude vector. -/
theorem initialOutputAmplitudeL2LinearMap_eq_outerFeatureSynthesis_lift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    initialOutputAmplitudeL2LinearMap e a =
      outerFeatureSynthesis
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 a := by
  rw [Lp.ext_iff]
  filter_upwards [initialOutputAmplitudeL2LinearMap_coeFn_ae e a,
    outerFeatureSynthesis_coeFn_ae
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 a] with x hleft hright
  rw [hleft, hright]
  change ∑ k, a k * initialOuterFeatureFromEnvironment e k x = _
  apply Finset.sum_congr rfl
  intro k _
  rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
    (nonAmplitudeEnvironmentLift n r e) k x,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]

/-- The output source coordinate is the normalized outer-feature synthesis
at the canonical lift. -/
theorem sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply_eq_outerFeatureSynthesis
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e ξ =
      (Real.sqrt (n : ℝ))⁻¹ • outerFeatureSynthesis
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2
        (EuclideanSpace.equiv (Fin n) ℝ ξ) := by
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply,
    initialOutputAmplitudeL2LinearMap_eq_outerFeatureSynthesis_lift]

/-- On a Euclidean coordinate vector, the output source map is the
corresponding normalized outer feature. -/
theorem sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_basisFun
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
        (EuclideanSpace.basisFun (Fin n) ℝ k) =
      (Real.sqrt (n : ℝ))⁻¹ • outerFeatureL2
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k := by
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply_eq_outerFeatureSynthesis]
  simp [outerFeatureSynthesis]

/-- The adjoint output-source coordinate is the normalized feature
correlation. -/
theorem sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_adjoint_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (k : Fin n) :
    ContinuousLinearMap.adjoint
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e) f k =
      (Real.sqrt (n : ℝ))⁻¹ *
        inner ℝ (outerFeatureL2
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) f := by
  calc
    ContinuousLinearMap.adjoint
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e) f k =
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
          (ContinuousLinearMap.adjoint
            (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e) f) := by
      rw [EuclideanSpace.basisFun_inner]
    _ = inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
          (EuclideanSpace.basisFun (Fin n) ℝ k)) f := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by
      rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_basisFun]
      simp only [inner_smul_left, starRingEnd_apply, star_trivial]

private theorem sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply_eq_sum_basisFun
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e ξ =
      ∑ k, ξ k • sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e
        (EuclideanSpace.basisFun (Fin n) ℝ k) := by
  nth_rw 1 [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ξ]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr]

/-- The covariance induced by the output coordinate of the source map. -/
noncomputable def sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e).comp
    (ContinuousLinearMap.adjoint
      (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e))

/-- At nonzero width, the output-coordinate source covariance is exactly the
normalized output-feature covariance at the source environment's canonical
lift. -/
theorem sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_eq_normalizedOutputFeatureCovariance
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) :
    sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e =
      normalizedOutputFeatureCovariance
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance,
    ContinuousLinearMap.comp_apply,
    sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_apply_eq_sum_basisFun,
    normalizedOutputFeatureCovariance_apply_eq_outerFeatureL2]
  simp_rw [sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_adjoint_apply,
    sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_basisFun]
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let φ : Fin n → Lp ℝ 2 normalizedIntervalMeasure := fun k => outerFeatureL2
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
    (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k
  change ∑ k, (c * inner ℝ (φ k) f) • c • φ k =
    (n : ℝ)⁻¹ • ∑ k, (inner ℝ (φ k) f) • φ k
  have hscale : c ^ 2 = (n : ℝ)⁻¹ := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hterm (k : Fin n) :
      (c * inner ℝ (φ k) f) • c • φ k =
        c ^ 2 • ((inner ℝ (φ k) f) • φ k) := by
    simp only [smul_smul]
    congr 1
    ring
  simp_rw [hterm]
  rw [← Finset.smul_sum, hscale]

end

end MMNNTrain
