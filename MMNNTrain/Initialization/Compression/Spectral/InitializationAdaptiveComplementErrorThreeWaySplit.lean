import MMNNTrain.Initialization.Compression.Spectral.InitializationAdaptiveFeatureMapThreeWaySplit
import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionStrictGaussianConditional
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickActualResidualStrictSourceSplit

/-!
The three-way decomposition of the literal strict-complement feature error.

The ridge ledger uses `(X_actual - X_reference)` only on the strict
complementary amplitude, rather than on the full Gaussian source vector.
This source records the corresponding small/null/negligible decomposition.
It is conditional on an exact decomposition of that complement: the existing
hard source-threshold projectors use a different cutoff convention and are
not silently identified here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The small-sector part of the high-plus-small/reference feature-map
difference. -/
noncomputable def initializationPostFirstKickHighSmallSmallErrorField
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (e : NonAmplitudeEnvironment n r)
    (high small : InitialAmplitudeEuclideanSpace n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (initializationPostFirstKickHighSmallFeatureMap target eta e high small -
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) small

/-- The negligible-sector part of the actual/high-plus-small feature-map
difference, evaluated on the literal strict complement. -/
noncomputable def initializationPostFirstKickActualHighSmallComplementErrorField
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high small complement : InitialAmplitudeEuclideanSpace n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
    initializationPostFirstKickHighSmallFeatureMap target eta
      (nonAmplitudeEnvironmentTuple n r z) high small) complement

/-- A Hilbert--Schmidt bound for the high-plus-small/reference map controls
its small-sector field with the small-vector norm, rather than the norm of the
high-plus-small source. -/
theorem norm_initializationPostFirstKickHighSmallSmallErrorField_le_of_hs
    (target : RealTrigPolynomial) {n r : ℕ} (eta rho : ℝ)
    (e : NonAmplitudeEnvironment n r)
    (high small : InitialAmplitudeEuclideanSpace n)
    (hhs : euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickHighSmallFeatureMap target eta e high small -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) ≤ rho) :
    ‖initializationPostFirstKickHighSmallSmallErrorField target eta e high small‖ ≤
      ‖small‖ * rho := by
  unfold initializationPostFirstKickHighSmallSmallErrorField
  calc
    ‖(initializationPostFirstKickHighSmallFeatureMap target eta e high small -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) small‖ ≤
        ‖small‖ * euclideanBasisHilbertSchmidtNorm
          (initializationPostFirstKickHighSmallFeatureMap target eta e high small -
            initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) :=
      norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm _ _
    _ ≤ ‖small‖ * rho := mul_le_mul_of_nonneg_left hhs (norm_nonneg _)

/-- A Hilbert--Schmidt bound for the actual/high-plus-small map controls its
contribution on the literal strict complement. -/
theorem norm_initializationPostFirstKickActualHighSmallComplementErrorField_le_of_hs
    (target : RealTrigPolynomial) {n r : ℕ} (eta rho : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high small complement : InitialAmplitudeEuclideanSpace n)
    (hhs : euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
        initializationPostFirstKickHighSmallFeatureMap target eta
          (nonAmplitudeEnvironmentTuple n r z) high small) ≤ rho) :
    ‖initializationPostFirstKickActualHighSmallComplementErrorField target eta z
        high small complement‖ ≤ ‖complement‖ * rho := by
  unfold initializationPostFirstKickActualHighSmallComplementErrorField
  calc
    ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
        initializationPostFirstKickHighSmallFeatureMap target eta
          (nonAmplitudeEnvironmentTuple n r z) high small) complement‖ ≤
        ‖complement‖ * euclideanBasisHilbertSchmidtNorm
          (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
            initializationPostFirstKickHighSmallFeatureMap target eta
              (nonAmplitudeEnvironmentTuple n r z) high small) :=
      norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm _ _
    _ ≤ ‖complement‖ * rho := mul_le_mul_of_nonneg_left hhs (norm_nonneg _)

/-- Applying an actual/reference feature-map difference to a complementary
source decomposes into a small deterministic term, a null-sector term, and a
negligible-map term.  No spectral projector identity is assumed. -/
theorem featureMap_sub_reference_apply_complement_threeWay_split
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (actual intermediate reference : E →L[ℝ] H)
    (small negligible complement : E)
    (hcomplement : complement = small + negligible) :
    (actual - reference) complement =
      (intermediate - reference) small +
        (intermediate - reference) negligible +
          (actual - intermediate) complement := by
  rw [hcomplement]
  simp only [sub_apply, map_add]
  module

/-- Norm ledger for the complementary three-way decomposition.  In contrast
to the full-source version, its first and third factors are the strict
complement itself and hence do not introduce an unnecessary high-sector norm. -/
theorem norm_featureMap_sub_reference_apply_complement_threeWay_split_le
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (actual intermediate reference : E →L[ℝ] H)
    (small negligible complement : E)
    (hcomplement : complement = small + negligible) :
    ‖(actual - reference) complement‖ ≤
      ‖(intermediate - reference) small‖ +
        ‖(intermediate - reference) negligible‖ +
          ‖(actual - intermediate) complement‖ := by
  rw [featureMap_sub_reference_apply_complement_threeWay_split
    actual intermediate reference small negligible complement hcomplement]
  calc
    ‖(intermediate - reference) small +
        (intermediate - reference) negligible +
          (actual - intermediate) complement‖ ≤
        ‖(intermediate - reference) small +
          (intermediate - reference) negligible‖ +
          ‖(actual - intermediate) complement‖ := norm_add_le _ _
    _ ≤ (‖(intermediate - reference) small‖ +
          ‖(intermediate - reference) negligible‖) +
          ‖(actual - intermediate) complement‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ = _ := by ring

/-- The literal strict-complement ledger error has the complementary
three-way decomposition whenever the supplied small and negligible vectors
sum exactly to its cutoff complement.  This is an interface for a future
continuous-cutoff construction, not an assertion about the current hard
threshold convention. -/
theorem initializationPostFirstKickStrictComplementFieldError_eq_complement_threeWay
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (z : InitializationCoordinate n r → ℝ)
    (small negligible : InitialAmplitudeEuclideanSpace n)
    (hcomplement :
      (sourceActualCompressionStrictHighComplementMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) = small + negligible) :
    initializationPostFirstKickStrictComplementFieldError condition z =
      initializationPostFirstKickHighSmallSmallErrorField target eta
        (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) small +
        initializationPostFirstKickHighSmallNullErrorField target eta
          (nonAmplitudeEnvironmentTuple n r z)
          ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) small negligible +
          initializationPostFirstKickActualHighSmallComplementErrorField target eta z
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) small
            ((sourceActualCompressionStrictHighComplementMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) := by
  rw [initializationPostFirstKickStrictComplementFieldError_eq_candidate
    condition hreference z]
  simp only [initializationPostFirstKickHighSmallSmallErrorField,
    initializationPostFirstKickHighSmallNullErrorField,
    initializationPostFirstKickActualHighSmallComplementErrorField]
  exact featureMap_sub_reference_apply_complement_threeWay_split
    (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z)
    (initializationPostFirstKickHighSmallFeatureMap target eta
      (nonAmplitudeEnvironmentTuple n r z)
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) small)
    (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
      (nonAmplitudeEnvironmentTuple n r z)
      ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
    small negligible
    ((sourceActualCompressionStrictHighComplementMatrix (M := M)
      (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) hcomplement

/-- The corresponding norm ledger for the literal strict-complement error.
The three summands have the exact roles needed by the analytic tail: small
sector, conditionally Gaussian negligible sector, and negligible-map sector. -/
theorem norm_initializationPostFirstKickStrictComplementFieldError_le_complement_threeWay
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (z : InitializationCoordinate n r → ℝ)
    (small negligible : InitialAmplitudeEuclideanSpace n)
    (hcomplement :
      (sourceActualCompressionStrictHighComplementMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) = small + negligible) :
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤
      ‖initializationPostFirstKickHighSmallSmallErrorField target eta
        (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) small‖ +
        ‖initializationPostFirstKickHighSmallNullErrorField target eta
          (nonAmplitudeEnvironmentTuple n r z)
          ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) small negligible‖ +
          ‖initializationPostFirstKickActualHighSmallComplementErrorField target eta z
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) small
            ((sourceActualCompressionStrictHighComplementMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ := by
  rw [initializationPostFirstKickStrictComplementFieldError_eq_complement_threeWay
    condition hreference z small negligible hcomplement]
  exact norm_add_le _ _ |>.trans (add_le_add_left (norm_add_le _ _) _)

/-- The difference between a lower continuous cutoff and the strict-high
cutoff.  In its intended use `a < τ²`; the exact algebra below does not need
that order or a spectral-gap assumption. -/
noncomputable def sourceActualCompressionStrictCutoffBandVector
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau a : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) : InitialAmplitudeEuclideanSpace n :=
  (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
    (M := M) e a).toEuclideanLin x -
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x

/-- The complement of the lower continuous cutoff.  When `a < τ²`, it is the
only sector intended to retain the conditionally Gaussian tail. -/
noncomputable def sourceActualCompressionLowerCutoffComplementVector
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) : InitialAmplitudeEuclideanSpace n :=
  (1 - sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
    (M := M) e a).toEuclideanLin x

/-- At a squared lower threshold, the lower-cutoff complement is literally
the pre-existing strict-cutoff complement.  Thus its conditional Gaussian
kernel is reused rather than rebuilt for the three-way ledger. -/
theorem sourceActualCompressionLowerCutoffComplementVector_sq_eq_strictComplement
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (sigma : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    sourceActualCompressionLowerCutoffComplementVector (M := M) e (sigma ^ 2) x =
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e sigma).toEuclideanLin x := by
  rfl

/-- The existing strict-cutoff conditional kernel at `sigma` is exactly the
conditional Gaussian law of the lower-cutoff complement after the environment
and lower-cutoff amplitude have been exposed. -/
theorem initialization_lowerCutoffComplement_hasCondDistrib
    {n r M : ℕ} (hn : n ≠ 0) (M : ℕ) (sigma : ℝ) :
    HasCondDistrib
      (fun z : InitializationCoordinate n r → ℝ ↦
        sourceActualCompressionLowerCutoffComplementVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      (fun z : InitializationCoordinate n r → ℝ ↦
        (nonAmplitudeEnvironmentTuple n r z,
          (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
            (M := M) (nonAmplitudeEnvironmentTuple n r z) (sigma ^ 2)).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
      (Kernel.prodMkRight (InitialAmplitudeEuclideanSpace n)
        (initializationSourceActualCompressionStrictProjectedAmplitudePairConditionalKernel
          n r M sigma).snd)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  simpa only [sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin,
    sourceActualCompressionLowerCutoffComplementVector,
    sourceActualCompressionStrictHighComplementMatrix,
    sourceActualCompressionStrictHighProjectionMatrix] using
    initialization_sourceActualCompressionStrictHighComplement_hasCondDistrib_given_environment_high
      hn M sigma

/-- Strict high plus the cutoff band is the lower-cutoff amplitude.  This
identity lets later Hilbert-source estimates be stated directly at the lower
cutoff rather than on an artificial three-projector decomposition. -/
theorem sourceActualCompressionStrictHigh_add_cutoffBandVector_eq_lowerCutoff
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau a : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x +
      sourceActualCompressionStrictCutoffBandVector (M := M) e tau a x =
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) e a).toEuclideanLin x := by
  unfold sourceActualCompressionStrictCutoffBandVector
  abel

/-- The strict-high complement has an exact lower-cutoff band/complement
decomposition.  Unlike the old hard high/small/null split, it automatically
places equality-threshold directions on the complementary side and requires
neither a random spectral gap nor a spectral-projector identification. -/
theorem sourceActualCompressionStrictHighComplement_apply_eq_cutoffBand_add_lowerComplement
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau a : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin x =
      sourceActualCompressionStrictCutoffBandVector (M := M) e tau a x +
        sourceActualCompressionLowerCutoffComplementVector (M := M) e a x := by
  rw [sourceActualCompressionStrictHighComplementMatrix, map_sub, Matrix.toLpLin_one,
    LinearMap.sub_apply, LinearMap.id_apply]
  unfold sourceActualCompressionStrictCutoffBandVector
  unfold sourceActualCompressionLowerCutoffComplementVector
  rw [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply]
  abel

/-- The literal strict-complement error admits the lower-cutoff three-way
split unconditionally.  Subsequent analysis need only bound the resulting
cutoff band and lower-cutoff complement; it need not prove equality between
the strict cutoff and the former hard high/small/null projector convention. -/
theorem initializationPostFirstKickStrictComplementFieldError_eq_cutoffBand_threeWay
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (z : InitializationCoordinate n r → ℝ) (a : ℝ) :
    initializationPostFirstKickStrictComplementFieldError condition z =
      initializationPostFirstKickHighSmallSmallErrorField target eta
        (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau a
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) +
        initializationPostFirstKickHighSmallNullErrorField target eta
          (nonAmplitudeEnvironmentTuple n r z)
          ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
          (sourceActualCompressionStrictCutoffBandVector (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau a
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
          (sourceActualCompressionLowerCutoffComplementVector (M := M)
            (nonAmplitudeEnvironmentTuple n r z) a
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) +
          initializationPostFirstKickActualHighSmallComplementErrorField target eta z
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
            (sourceActualCompressionStrictCutoffBandVector (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau a
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
            ((sourceActualCompressionStrictHighComplementMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) := by
  exact initializationPostFirstKickStrictComplementFieldError_eq_complement_threeWay
    condition hreference z
    (sourceActualCompressionStrictCutoffBandVector (M := M)
      (nonAmplitudeEnvironmentTuple n r z) tau a
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    (sourceActualCompressionLowerCutoffComplementVector (M := M)
      (nonAmplitudeEnvironmentTuple n r z) a
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    (sourceActualCompressionStrictHighComplement_apply_eq_cutoffBand_add_lowerComplement
      (M := M) (nonAmplitudeEnvironmentTuple n r z) tau a
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))

/-- The norm ledger corresponding to the unconditional lower-cutoff split. -/
theorem norm_initializationPostFirstKickStrictComplementFieldError_le_cutoffBand_threeWay
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (z : InitializationCoordinate n r → ℝ) (a : ℝ) :
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤
      ‖initializationPostFirstKickHighSmallSmallErrorField target eta
        (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        (sourceActualCompressionStrictCutoffBandVector (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau a
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ +
        ‖initializationPostFirstKickHighSmallNullErrorField target eta
          (nonAmplitudeEnvironmentTuple n r z)
          ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
          (sourceActualCompressionStrictCutoffBandVector (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau a
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
          (sourceActualCompressionLowerCutoffComplementVector (M := M)
            (nonAmplitudeEnvironmentTuple n r z) a
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ +
          ‖initializationPostFirstKickActualHighSmallComplementErrorField target eta z
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
            (sourceActualCompressionStrictCutoffBandVector (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau a
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
            ((sourceActualCompressionStrictHighComplementMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ := by
  rw [initializationPostFirstKickStrictComplementFieldError_eq_cutoffBand_threeWay
    condition hreference z a]
  exact norm_add_le _ _ |>.trans (add_le_add_left (norm_add_le _ _) _)

end

end MMNNTrain
