import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveCutoffBandCoreHSSquaredEvent

/-!
Measurability of the finite squared-column cutoff-band Hilbert--Schmidt event.

The event is a finite sum of squared norms.  Each column is measurable by the
joint reference-field measurability already supplied by the strict-reference
condition and by measurable spectral cutoff matrices.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private theorem cutoffBasis_eq_coordinates
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    C.toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ k) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ C i k) := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  ext i
  change (C.toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ k)).ofLp i = C i k
  rw [EuclideanSpace.basisFun_apply, Matrix.ofLp_toLpLin, PiLp.ofLp_single,
    Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

private theorem measurable_adaptiveCutoffBandComplementBasis
    {n r M : ℕ} (sigma : ℝ) (k : Fin n) :
    Measurable (fun x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma).toEuclideanLin
        (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
  rw [show (fun x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma).toEuclideanLin
        (EuclideanSpace.basisFun (Fin n) ℝ k)) =
      fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦
        sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma i k) by
        funext x
        exact cutoffBasis_eq_coordinates _ _]
  apply (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
  refine measurable_pi_lambda _ ?_
  intro i
  exact (measurable_pi_apply k).comp
    ((measurable_pi_apply i).comp
      ((measurable_sourceActualCompressionStrictHighComplementMatrix
        (n := n) (r := r) (M := M) sigma).comp measurable_fst))

private theorem measurable_adaptiveCutoffBandStrictHigh
    {n r M : ℕ} (tau : ℝ) :
    Measurable (fun x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) x.1 tau).toEuclideanLin x.2) := by
  have hpair : Measurable (fun x : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦ sourceActualCompressionStrictProjectedAmplitudePair x.1 M
        tau x.2) := measurable_sourceActualCompressionStrictProjectedAmplitudePair n r M tau
  have hfst : Measurable (fun p :
      InitialAmplitudeEuclideanSpace n × InitialAmplitudeEuclideanSpace n ↦ p.1) := measurable_fst
  change Measurable ((fun p : InitialAmplitudeEuclideanSpace n ×
    InitialAmplitudeEuclideanSpace n ↦ p.1) ∘ fun x : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      sourceActualCompressionStrictProjectedAmplitudePair x.1 M tau x.2)
  exact hfst.comp hpair

set_option maxHeartbeats 1000000 in
private theorem measurable_adaptiveCutoffBandCoreColumn
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (sigma : ℝ) (k : Fin n) :
    Measurable (fun x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      initializationAdaptiveCutoffBandCoreMap condition
        (x, (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma).toEuclideanLin
          (EuclideanSpace.basisFun (Fin n) ℝ k))) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (Lp ℝ 2 normalizedIntervalMeasure) := by
    infer_instance
  have hcomplement := measurable_adaptiveCutoffBandComplementBasis
    (n := n) (r := r) (M := M) sigma k
  have hhigh := measurable_adaptiveCutoffBandStrictHigh (n := n) (r := r) (M := M) tau
  have hpair : Measurable (fun x : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦ (x.1, x.2)) := measurable_fst.prodMk measurable_snd
  have hfirstInput : Measurable (fun x :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      ((x.1, x.2),
        (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma).toEuclideanLin
          (EuclideanSpace.basisFun (Fin n) ℝ k))) :=
    hpair.prodMk hcomplement
  have hhighPair : Measurable (fun x : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      (x.1,
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) x.1 tau).toEuclideanLin
          x.2)) :=
    measurable_fst.prodMk hhigh
  have hsecondInput : Measurable (fun x :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      ((x.1,
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) x.1 tau).toEuclideanLin x.2),
        (sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma).toEuclideanLin
          (EuclideanSpace.basisFun (Fin n) ℝ k))) :=
    hhighPair.prodMk hcomplement
  have hfirst : Measurable (fun x :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      condition.referenceFeatureMap x.1 x.2
        ((sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma).toEuclideanLin
          (EuclideanSpace.basisFun (Fin n) ℝ k))) :=
    condition.measurable_referenceFeatureMap_apply_complement.comp hfirstInput
  have hsecond : Measurable (fun x :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      condition.referenceFeatureMap x.1
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M) x.1 tau).toEuclideanLin x.2)
        ((sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma).toEuclideanLin
          (EuclideanSpace.basisFun (Fin n) ℝ k))) :=
    condition.measurable_referenceFeatureMap_apply_complement.comp hsecondInput
  unfold initializationAdaptiveCutoffBandCoreMap
  simp only [sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin]
  change Measurable ((fun x : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    condition.referenceFeatureMap x.1 x.2
    ((sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma).toEuclideanLin
      (EuclideanSpace.basisFun (Fin n) ℝ k))) - fun x :
      NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      condition.referenceFeatureMap x.1
    ((sourceActualCompressionStrictHighProjectionMatrix (M := M) x.1 tau).toEuclideanLin x.2)
    ((sourceActualCompressionStrictHighComplementMatrix (M := M) x.1 sigma).toEuclideanLin
      (EuclideanSpace.basisFun (Fin n) ℝ k)))
  exact hfirst.sub hsecond

/-- The finite squared-column cutoff-band Hilbert--Schmidt event is measurable. -/
theorem measurableSet_initializationAdaptiveCutoffBandCoreHSSquaredEvent
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r) target eta M tau mu hmu shell dimensionBound covarianceError)
    (sigma rho : ℝ) :
    MeasurableSet (initializationAdaptiveCutoffBandCoreHSSquaredEvent condition sigma rho) := by
  unfold initializationAdaptiveCutoffBandCoreHSSquaredEvent
  apply measurableSet_le
  · apply Finset.measurable_sum
    intro k hk
    exact (measurable_adaptiveCutoffBandCoreColumn condition sigma k).norm.pow_const 2
  · exact measurable_const

end

end MMNNTrain
