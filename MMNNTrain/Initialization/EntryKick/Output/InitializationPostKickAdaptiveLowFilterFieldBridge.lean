import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickFullActualLowFilterEntryBudget
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickActualResidualStrictSourceSplit
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceComplementEnergyTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickAdaptiveLowFilterGaussianBridge
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictProjectionUpperReferenceShell
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceMapErrorSchedule
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidate
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceFeatureMapHilbertSchmidtComparison
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickStrictProjectionAnalyticKernelEvent
import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionSpectralCutoff
import MMNNTrain.Initialization.Reference.InitializationStrictComplementHilbertSchmidtReduction
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFrozenHighCandidateFieldTail
import MMNNTrain.Initialization.Compression.Spectral.InitializationZeroCutoffStrictComplementCanonicalTail
import MMNNTrain.Dynamics.Schedules.ExponentLedger
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Adaptive low-filter bound from the frozen complementary ridge tail

The manuscript's initialized-field split is combined with the already
formalized strict-reference Gaussian ridge tail.  Resolvent comparison moves
the smooth filter from the actual tangent operator to that frozen reference;
the strict-high and comparison-error pieces are paid for by their ordinary
norm bounds.  This is the deterministic splice needed by the adaptive
low-filter event, not yet its full probability schedule.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

local instance {r M : ℕ} :
    FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
  finiteDimensional_shiftedLegendreL2HilbertSubspace r M

local instance {r M : ℕ} :
    CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
  FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)

/-- The smooth low-filter energy of the initialized post-kick field is
controlled by the frozen complementary ridge energy and the ordinary
strict-high/comparison-error norms. -/
theorem norm_sq_initializationPostFirstKickSmoothLowFilter_initialField_le_of_referenceSplit
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ shell) (hsmall : covarianceError ≤ mu / 2)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (highCap errorCap complementEnergy : ℝ)
    (hhighCap : ‖initializationPostFirstKickOutputStrictHighField target
      (M := M) eta tau z‖ ≤ highCap)
    (herrorCap : ‖initializationPostFirstKickStrictComplementFieldError
      condition z‖ ≤ errorCap)
    (hcomplementEnergy :
      inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
          (mu / 2) (by linarith)
          (initializationPostFirstKickStrictReferenceComplementField condition z))
        (initializationPostFirstKickStrictReferenceComplementField condition z) ≤
        complementEnergy) :
    ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) eta)
        chi mu (initializationPostFirstKickOutputInitialAmplitudeField target eta z)‖ ^ 2 ≤
      24 * highCap ^ 2 + 6 * mu * complementEnergy + 24 * errorCap ^ 2 := by
  let fixed := (decodeInitialization z).1
  let entry := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval) eta
  let T := initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
  let reference := initializationPostFirstKickStrictReferenceFeatureMapAt condition z
  let R := finiteRankCovarianceResolvent reference (mu / 2) (by linarith)
  let high := initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z
  let complement := initializationPostFirstKickStrictReferenceComplementField condition z
  let error := initializationPostFirstKickStrictComplementFieldError condition z
  let field := initializationPostFirstKickOutputInitialAmplitudeField target eta z
  have hhalf : 0 < mu / 2 := by linarith
  have hfieldSplit : field = (high + error) + complement := by
    dsimp only [field, high, error, complement]
    rw [initializationPostFirstKickOutputInitialAmplitudeField_eq_strictSourceSplit]
    dsimp only [initializationPostFirstKickStrictComplementFieldError]
    abel
  have hresolventEq :
      positiveRidgeResolvent
          (initializationPostFirstKickOutputFeatureCovariance target eta z)
          (initializationPostFirstKickOutputFeatureCovariance_quadratic_nonneg
            target eta z) hmu =
        initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
          target eta z mu hmu := by
    simpa only [
      ← finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
        target hn,
      initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent, T] using
      positiveRidgeResolvent_finiteSourceFeatureCovariance_eq_finiteRankCovarianceResolvent
        T (finiteSourceFeatureCovariance_quadratic_nonneg T) hmu
  have horder := positiveRidgeResolvent_quadratic_antitone
          (initializationPostFirstKickOutputFeatureCovariance target eta z)
    (normalizedL2TangentOperator fixed entry)
    (normalizedOutputFeatureCovariance_isSelfAdjoint fixed entry)
    (initializationPostFirstKickOutputFeatureCovariance_quadratic_nonneg target eta z)
    (normalizedL2TangentOperator_quadratic_nonneg fixed entry)
    (normalizedOutputFeatureCovariance_quadratic_le_normalizedL2TangentOperator
      fixed entry) hmu field
  have horderOutput :
      inner ℝ
          (positiveRidgeResolvent (normalizedL2TangentOperator fixed entry)
            (normalizedL2TangentOperator_quadratic_nonneg fixed entry) hmu field) field ≤
        inner ℝ
          (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
            target eta z mu hmu field) field := by
    simpa only [hresolventEq] using horder
  have horderReference :
      inner ℝ
          (positiveRidgeResolvent (normalizedL2TangentOperator fixed entry)
            (normalizedL2TangentOperator_quadratic_nonneg fixed entry) hmu field) field ≤
        inner ℝ (R field) field := by
    calc
      _ ≤ inner ℝ
          (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
            target eta z mu hmu field) field := horderOutput
      _ ≤ inner ℝ (R field) field := by
        simpa only [R, reference, initializationPostFirstKickStrictReferenceFeatureMapAt] using
          condition.outputRidgeResolvent_quadratic_le_referenceHalf hn hz hsmall field
  have hfilterSq :
      ‖normalizedTangentSmoothSpectralLowFilter fixed entry chi mu field‖ ^ 2 ≤
        3 * mu * inner ℝ (R field) field := by
    calc
      _ ≤ 3 * mu * inner ℝ
          (positiveRidgeResolvent (normalizedL2TangentOperator fixed entry)
            (normalizedL2TangentOperator_quadratic_nonneg fixed entry) hmu field) field :=
        normalizedTangentSmoothSpectralLowFilter_sq_norm_le_resolvent_quadratic
          fixed entry chi hcut hmu field
      _ ≤ _ := mul_le_mul_of_nonneg_left horderReference (by positivity)
  have hRself : IsSelfAdjoint R := by
    exact finiteRankCovarianceResolvent_isSelfAdjoint reference hhalf
  have hRpositive : ∀ u, 0 ≤ inner ℝ (R u) u := by
    intro u
    exact finiteRankCovarianceResolvent_quadratic_nonneg reference hhalf u
  have hquadraticSplit :
      inner ℝ (R field) field ≤
        4 * inner ℝ (R high) high + 2 * inner ℝ (R complement) complement +
          4 * inner ℝ (R error) error := by
    rw [hfieldSplit]
    have hfirst := resolvent_quadratic_add_le R hRself hRpositive high error
    have hsecond := resolvent_quadratic_add_le R hRself hRpositive
      (high + error) complement
    have hfirst' : inner ℝ (R (high + error)) (high + error) ≤
        2 * inner ℝ (R high) high + 2 * inner ℝ (R error) error := hfirst
    dsimp only [field, high, error, complement, R] at hsecond ⊢
    linarith
  have hhighEnergy : mu * inner ℝ (R high) high ≤ 2 * highCap ^ 2 := by
    have h := finiteRankCovarianceResolvent_quadratic_le_norm_sq reference hhalf high
    have hcapNonneg : 0 ≤ highCap := (norm_nonneg _).trans hhighCap
    have hnormSq : ‖high‖ ^ 2 ≤ highCap ^ 2 := by
      have hprod := mul_nonneg (sub_nonneg.mpr hhighCap)
        (add_nonneg (norm_nonneg high) hcapNonneg)
      nlinarith
    nlinarith [h, hnormSq]
  have herrorEnergy : mu * inner ℝ (R error) error ≤ 2 * errorCap ^ 2 := by
    have h := finiteRankCovarianceResolvent_quadratic_le_norm_sq reference hhalf error
    have hcapNonneg : 0 ≤ errorCap := (norm_nonneg _).trans herrorCap
    have hnormSq : ‖error‖ ^ 2 ≤ errorCap ^ 2 := by
      have hprod := mul_nonneg (sub_nonneg.mpr herrorCap)
        (add_nonneg (norm_nonneg error) hcapNonneg)
      nlinarith
    nlinarith [h, hnormSq]
  have hcompEnergy :
      inner ℝ (R complement) complement ≤ complementEnergy := by
    simpa only [R, reference, complement] using hcomplementEnergy
  have hmain :
      3 * mu * inner ℝ (R field) field ≤
        24 * highCap ^ 2 + 6 * mu * complementEnergy + 24 * errorCap ^ 2 := by
    nlinarith [hquadraticSplit, hhighEnergy, herrorEnergy,
      hcompEnergy, hmu.le]
  exact hfilterSq.trans hmain

/-- Recenter the adaptive low-filter estimate at the frozen-reference strict-high
field.  Operator bounds for the reference map and its actual/reference
difference control both projected source pieces, so the actual high-field
point-score tail is not needed by this deterministic splice. -/
theorem norm_sq_initializationPostFirstKickSmoothLowFilter_initialField_le_of_frozenReferenceSplit
    {n r M : ℕ} {target : RealTrigPolynomial} {expansion tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ shell) (hsmall : covarianceError ≤ mu / 2)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (highReferenceCap sourceCap operatorCap complementEnergy : ℝ)
    (hsource : ‖initializationStandardizedOutputAmplitudeEuclideanVector n r z‖ ≤ sourceCap)
    (hoperator :
      euclideanBasisHilbertSchmidtNorm
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target
            (etaKick n r expansion) z -
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target
            (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) ≤
        operatorCap)
    (hhighReference :
      ‖initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
          ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
        highReferenceCap)
    (hcomplementEnergy :
      inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
          (mu / 2) (by linarith)
          (initializationPostFirstKickStrictReferenceComplementField condition z))
        (initializationPostFirstKickStrictReferenceComplementField condition z) ≤
      complementEnergy) :
    ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) (etaKick n r expansion))
        chi mu (initializationPostFirstKickOutputInitialAmplitudeField target
          (etaKick n r expansion) z)‖ ^ 2 ≤
      24 * (sourceCap * highReferenceCap + sourceCap * operatorCap) ^ 2 +
        6 * mu * complementEnergy + 24 * (sourceCap * operatorCap) ^ 2 := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high : InitialAmplitudeEuclideanSpace n :=
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin xi
  let complement : InitialAmplitudeEuclideanSpace n :=
    (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin xi
  let actual : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    initializationPostFirstKickOutputFeatureEuclideanSynthesis target
      (etaKick n r expansion) z
  let reference : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target
      (etaKick n r expansion) e high
  have hhighContract : ‖high‖ ≤ ‖xi‖ := by
    exact norm_sourceActualCompressionStrictHighProjection_apply_le e tau xi
  have hcomplementContract : ‖complement‖ ≤ ‖xi‖ := by
    exact norm_sourceActualCompressionStrictHighComplement_apply_le e tau xi
  have hhighNorm : ‖high‖ ≤ sourceCap := hhighContract.trans hsource
  have hcomplementNorm : ‖complement‖ ≤ sourceCap := hcomplementContract.trans hsource
  have hdiff (v : InitialAmplitudeEuclideanSpace n) (hv : ‖v‖ ≤ sourceCap) :
      ‖(actual - reference) v‖ ≤ sourceCap * operatorCap := by
    calc
      ‖(actual - reference) v‖ ≤ ‖v‖ * euclideanBasisHilbertSchmidtNorm
          (actual - reference) :=
        norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm (actual - reference) v
      _ ≤ sourceCap * operatorCap :=
        mul_le_mul hv hoperator (norm_nonneg _)
          ((norm_nonneg _).trans hsource)
  have hhighField :
      ‖initializationPostFirstKickOutputStrictHighField target (M := M)
        (etaKick n r expansion) tau z‖ ≤
          sourceCap * highReferenceCap + sourceCap * operatorCap := by
    change ‖actual high‖ ≤ sourceCap * highReferenceCap + sourceCap * operatorCap
    have hsplit : actual high = reference high + (actual - reference) high := by
      simp only [ContinuousLinearMap.sub_apply]
      abel
    have hhighReferenceField : ‖reference high‖ ≤ sourceCap * highReferenceCap := by
      calc
        ‖reference high‖ ≤ ‖reference‖ * ‖high‖ := reference.le_opNorm high
        _ ≤ highReferenceCap * sourceCap :=
          mul_le_mul hhighReference hhighNorm (norm_nonneg _)
            ((norm_nonneg _).trans hhighReference)
        _ = sourceCap * highReferenceCap := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans
      (add_le_add hhighReferenceField (hdiff high hhighNorm))
  have hcomplementField :
      ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤
        sourceCap * operatorCap := by
    rw [initializationPostFirstKickStrictComplementFieldError_eq_candidate
      condition hreference z]
    change ‖actual complement - reference complement‖ ≤ sourceCap * operatorCap
    rw [← ContinuousLinearMap.sub_apply]
    exact hdiff complement hcomplementNorm
  exact norm_sq_initializationPostFirstKickSmoothLowFilter_initialField_le_of_referenceSplit
    condition hn hz hsmall chi hcut
    (sourceCap * highReferenceCap + sourceCap * operatorCap)
    (sourceCap * operatorCap) complementEnergy hhighField hcomplementField
    hcomplementEnergy

/-- The shell ledger needs only the evaluated high-block and complementary
map errors, not a global Hilbert--Schmidt bound on their difference. -/
theorem norm_sq_initializationPostFirstKickSmoothLowFilter_initialField_le_of_frozenReferenceEvaluatedBlocks
    {n r M : ℕ} {target : RealTrigPolynomial} {expansion tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ shell) (hsmall : covarianceError ≤ mu / 2)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (highCandidateCap highMapErrorCap complementErrorCap complementEnergy : ℝ)
    (hhighCandidate :
      ‖initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
        highCandidateCap)
    (hhighMapError :
      ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target
          (etaKick n r expansion) z -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
          ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
        highMapErrorCap)
    (hcomplementError :
      ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤
        complementErrorCap)
    (hcomplementEnergy :
      inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
          (mu / 2) (by linarith)
          (initializationPostFirstKickStrictReferenceComplementField condition z))
        (initializationPostFirstKickStrictReferenceComplementField condition z) ≤
      complementEnergy) :
    ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) (etaKick n r expansion))
        chi mu (initializationPostFirstKickOutputInitialAmplitudeField target
          (etaKick n r expansion) z)‖ ^ 2 ≤
      24 * (highCandidateCap + highMapErrorCap) ^ 2 +
        6 * mu * complementEnergy + 24 * complementErrorCap ^ 2 := by
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let high : InitialAmplitudeEuclideanSpace n :=
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let actual : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    initializationPostFirstKickOutputFeatureEuclideanSynthesis target
      (etaKick n r expansion) z
  let reference : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target
      (etaKick n r expansion) e high
  have hhighSplit : actual high = reference high + (actual - reference) high := by
    simp only [ContinuousLinearMap.sub_apply]
    abel
  have hhighCandidate' : ‖reference high‖ ≤ highCandidateCap := by
    simpa only [reference, e, high] using hhighCandidate
  have hhighMapError' : ‖(actual - reference) high‖ ≤ highMapErrorCap := by
    simpa only [actual, reference, e, high] using hhighMapError
  have hhighCap :
      ‖initializationPostFirstKickOutputStrictHighField target (M := M)
        (etaKick n r expansion) tau z‖ ≤ highCandidateCap + highMapErrorCap := by
    change ‖actual high‖ ≤ highCandidateCap + highMapErrorCap
    rw [hhighSplit]
    exact (norm_add_le _ _).trans (add_le_add hhighCandidate' hhighMapError')
  exact norm_sq_initializationPostFirstKickSmoothLowFilter_initialField_le_of_referenceSplit
    condition hn hz hsmall chi hcut (highCandidateCap + highMapErrorCap)
    complementErrorCap complementEnergy hhighCap hcomplementError hcomplementEnergy

/-- Scalar-budget form of the adaptive low-filter estimate used by the entry
event: component caps imply the paper's `sqrt(eps) / 96` field threshold. -/
theorem
    norm_initializationPostFirstKickSmoothLowFilter_initialField_le_of_referenceSplit_scalarBudget
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu eps : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ shell) (hsmall : covarianceError ≤ mu / 2)
    (heps : 0 < eps) (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (highCap errorCap complementEnergy : ℝ)
    (hhighCap : ‖initializationPostFirstKickOutputStrictHighField target
      (M := M) eta tau z‖ ≤ highCap)
    (herrorCap : ‖initializationPostFirstKickStrictComplementFieldError
      condition z‖ ≤ errorCap)
    (hcomplementEnergy :
      inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
          (mu / 2) (by linarith)
          (initializationPostFirstKickStrictReferenceComplementField condition z))
        (initializationPostFirstKickStrictReferenceComplementField condition z) ≤
        complementEnergy)
    (hscalarBudget :
      24 * highCap ^ 2 + 6 * mu * complementEnergy + 24 * errorCap ^ 2 ≤
        eps / 96 ^ 2) :
    ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) eta)
        chi mu (initializationPostFirstKickOutputInitialAmplitudeField target eta z)‖ ≤
      Real.sqrt eps / 96 := by
  have hsq := norm_sq_initializationPostFirstKickSmoothLowFilter_initialField_le_of_referenceSplit
    condition hn hz hsmall chi hcut highCap errorCap complementEnergy
    hhighCap herrorCap hcomplementEnergy
  have hthreshold :
      ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) eta)
          chi mu (initializationPostFirstKickOutputInitialAmplitudeField target eta z)‖ ^ 2 ≤
        (Real.sqrt eps / 96) ^ 2 := by
    nlinarith [hsq, hscalarBudget, Real.sq_sqrt heps.le]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp at hthreshold
  nlinarith

/-- The adaptive field ledger fits every accuracy exponent with the paper's
strict `Q` margin. The accuracy exponent is independent of the confidence
schedule used to charge exceptional events. -/
theorem eventually_initializationPostFirstKickSmoothLowFilter_component_budget_of_accuracy_margin_with_highFactor
    (highFactor Q Keff zeta : ℝ) (hmargin : zeta + Keff < (2 / 3 : ℝ) * Q) :
    ∀ᶠ n : ℕ in atTop,
      let ell := Real.log (n : ℝ)
      let q := logarithmicTailTolerance n Q
      ∀ (mu Lambda : ℝ), mu * Lambda = q →
        24 * (highFactor * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
          6 * mu * (5 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) +
          24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 ≤
            logarithmicTailTolerance n zeta / 96 ^ 2 := by
  let rho := (2 / 3 : ℝ) * Q - Keff - zeta
  have hrho : 0 < rho := by dsimp [rho]; linarith
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgauss : Tendsto (fun n : ℕ ↦
      (30 * 96 ^ 2 : ℝ) * (Real.log (n : ℝ)) ^ (-rho)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hrho).comp hlog) :
        Tendsto (fun n : ℕ ↦ (30 * 96 ^ 2 : ℝ) *
          (Real.log (n : ℝ)) ^ (-rho)) atTop (𝓝 ((30 * 96 ^ 2 : ℝ) * 0)))
  have hwidth := eventually_const_mul_width_neg_rpow_le_half_logTail
    ((24 * highFactor ^ 2 + 11616) * 96 ^ 2) (1 / 200) zeta (by norm_num)
  filter_upwards [hwidth, hgauss.eventually (Iio_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 2)), eventually_gt_atTop 1] with n hw hg hn
  dsimp only
  intro mu Lambda hmuLambda
  let ell := Real.log (n : ℝ)
  let q := logarithmicTailTolerance n Q
  let eps := logarithmicTailTolerance n zeta
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hell : 0 < ell := Real.log_pos (by exact_mod_cast hn)
  have hqpos : 0 < q := logarithmicTailTolerance_pos hn Q
  have heps : 0 < eps := logarithmicTailTolerance_pos hn zeta
  have hw' : (24 * highFactor ^ 2 + 11616) * (n : ℝ) ^ (-(1 : ℝ) / 200) ≤
      eps / (2 * 96 ^ 2) := by
    dsimp only [eps]
    simpa only [neg_div] using
      (show (24 * highFactor ^ 2 + 11616) * (n : ℝ) ^ (-(1 / 200 : ℝ)) ≤
        logarithmicTailTolerance n zeta / (2 * 96 ^ 2) by linarith [hw])
  have hg' : 30 * ell ^ (-rho) ≤ 1 / (2 * 96 ^ 2) := by
    dsimp only [ell] at ⊢
    linarith [hg]
  have hqfactor : q * q ^ (-(1 : ℝ) / 3) = q ^ (2 / 3 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one q]
    rw [← Real.rpow_add hqpos]
    congr 1
    ring
  have htail : q ^ (2 / 3 : ℝ) * ell ^ Keff = eps * ell ^ (-rho) := by
    dsimp only [q, eps, logarithmicTailTolerance]
    rw [← Real.rpow_mul hell.le, ← Real.rpow_add hell, ← Real.rpow_add hell]
    congr 1
    dsimp [rho]
    ring
  have hgbudget : 30 * q ^ (2 / 3 : ℝ) * ell ^ Keff ≤ eps / (2 * 96 ^ 2) := by
    calc
      _ = eps * (30 * ell ^ (-rho)) := by rw [mul_assoc, htail]; ring
      _ ≤ eps * (1 / (2 * 96 ^ 2)) := mul_le_mul_of_nonneg_left hg' heps.le
      _ = _ := by ring
  have hnsq : ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 =
      (n : ℝ) ^ (-(1 : ℝ) / 200) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    congr 1
    ring
  have henergy : 6 * mu * (5 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) =
      30 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by
    calc
      _ = 30 * (mu * Lambda) * q ^ (-(1 : ℝ) / 3) * ell ^ Keff := by ring
      _ = _ := by rw [hmuLambda, mul_assoc 30, hqfactor]
  change 24 * (highFactor * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
    6 * mu * (5 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) +
    24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 ≤ eps / 96 ^ 2
  simp only [henergy, mul_pow, hnsq]
  nlinarith [hw', hgbudget]

/-- The adaptive field ledger fits every accuracy exponent with the paper's
strict `Q` margin. The accuracy exponent is independent of the confidence
schedule used to charge exceptional events. -/
theorem eventually_initializationPostFirstKickSmoothLowFilter_component_budget_of_accuracy_margin
    (Q Keff zeta : ℝ) (hmargin : zeta + Keff < (2 / 3 : ℝ) * Q) :
    ∀ᶠ n : ℕ in atTop,
      let ell := Real.log (n : ℝ)
      let q := logarithmicTailTolerance n Q
      ∀ (mu Lambda : ℝ), mu * Lambda = q →
        24 * ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
          6 * mu * (5 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) +
          24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 ≤
            logarithmicTailTolerance n zeta / 96 ^ 2 := by
  simpa only [one_mul] using
    eventually_initializationPostFirstKickSmoothLowFilter_component_budget_of_accuracy_margin_with_highFactor
      1 Q Keff zeta hmargin

#print axioms
  eventually_initializationPostFirstKickSmoothLowFilter_component_budget_of_accuracy_margin_with_highFactor

#print axioms
  eventually_initializationPostFirstKickSmoothLowFilter_component_budget_of_accuracy_margin

/-- At the TeX choice `deltaExp = 3/4`, the high-field and zero-cutoff error
caps fit the adaptive low-filter ledger. The identity
`q^(2/3) * (log n)^Keff = (log n)^(-11/6)` uses `Keff = 2 * Ksh`; the
remaining width-power terms are absorbed into its fixed logarithmic slack.
This is only the scalar calibration: the event schedules for the component
caps remain separate inputs. -/
theorem eventually_initializationPostFirstKickSmoothLowFilter_component_budget_of_tex_schedule
    {D : ℝ} :
    ∀ᶠ n : ℕ in atTop,
      let ell := Real.log (n : ℝ)
      let q := logarithmicTailTolerance n (D + 5)
      let Ksh := selectedShellExponent D (3 / 4)
      let Keff := selectedEffectiveExponent Ksh
      ∀ (mu Lambda : ℝ), mu * Lambda = q →
        24 * ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
          6 * mu * (5 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) +
          24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 ≤
          45 * q ^ (2 / 3 : ℝ) * ell ^ Keff +
            40 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (11 / 6 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 200)).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left (776 : ℝ)
  have hscale : ∀ᶠ n : ℕ in atTop,
      776 * (Real.log (n : ℝ)) ^ (11 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by
    filter_upwards [hsmall.eventuallyLE,
      hlog.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (2 : ℕ)] with n hsmallN hlogN hn
    have hlogPos : 0 < Real.log (n : ℝ) := by linarith
    have hleft : 0 ≤ 776 * (Real.log (n : ℝ)) ^ (11 / 6 : ℝ) := by positivity
    have hright : 0 ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by positivity
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg hleft, abs_of_nonneg hright] using hsmallN
  filter_upwards [hscale, hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℕ)] with n hscaleN hlogN hn
  let ell : ℝ := Real.log (n : ℝ)
  let q : ℝ := logarithmicTailTolerance n (D + 5)
  let Ksh : ℝ := selectedShellExponent D (3 / 4)
  let Keff : ℝ := selectedEffectiveExponent Ksh
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hell : 0 < ell := by
    dsimp [ell]
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hq : q = ell ^ (-(D + 5)) := by
    simp [q, ell, logarithmicTailTolerance]
  have hqpos : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos hell _
  have hKeff : Keff = 2 * (D / 3 + 3 / 4) := by
    simp [Keff, Ksh, selectedEffectiveExponent, selectedShellExponent]
  have hscaleN : 776 * ell ^ (11 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by
    simpa only [ell] using hscaleN
  have htailScale : q ^ (2 / 3 : ℝ) * ell ^ Keff = ell ^ (-(11 : ℝ) / 6) := by
    calc
      q ^ (2 / 3 : ℝ) * ell ^ Keff =
          ell ^ (-(D + 5) * (2 / 3 : ℝ)) * ell ^ (2 * (D / 3 + 3 / 4)) := by
        rw [hq, hKeff, ← Real.rpow_mul hell.le]
      _ = ell ^ ((-(D + 5) * (2 / 3 : ℝ)) + 2 * (D / 3 + 3 / 4)) := by
        rw [← Real.rpow_add hell]
      _ = ell ^ (-(11 : ℝ) / 6) := by congr 1 <;> ring
  have hqfactor : q * q ^ (-(1 : ℝ) / 3) = q ^ (2 / 3 : ℝ) := by
    calc
      q * q ^ (-(1 : ℝ) / 3) = q ^ (1 + (-(1 : ℝ) / 3)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one q]
        rw [← Real.rpow_add hqpos]
      _ = q ^ (2 / 3 : ℝ) := by congr 1 <;> ring
  have hnSquare : ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 =
      (n : ℝ) ^ (-(1 : ℝ) / 200) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnreal.le]
    congr 1 <;> ring
  have hlogPowerPos : 0 < ell ^ (11 / 6 : ℝ) := Real.rpow_pos_of_pos hell _
  have hnPowerPos : 0 < (n : ℝ) ^ (1 / 200 : ℝ) := by positivity
  have hratio : 776 ≤ (n : ℝ) ^ (1 / 200 : ℝ) / ell ^ (11 / 6 : ℝ) :=
    (le_div_iff₀ hlogPowerPos).2 hscaleN
  have hsmallPower :
      11640 * (n : ℝ) ^ (-(1 : ℝ) / 200) ≤
        15 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by
    have hinv : 11640 / (n : ℝ) ^ (1 / 200 : ℝ) ≤
        15 / ell ^ (11 / 6 : ℝ) := by
      apply (div_le_iff₀ hnPowerPos).2
      calc
        11640 = 15 * 776 := by norm_num
        _ ≤ 15 * ((n : ℝ) ^ (1 / 200 : ℝ) / ell ^ (11 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ = (15 / ell ^ (11 / 6 : ℝ)) * (n : ℝ) ^ (1 / 200 : ℝ) := by ring
    have hnInv : (n : ℝ) ^ (-(1 : ℝ) / 200) =
        1 / (n : ℝ) ^ (1 / 200 : ℝ) := by
      rw [show -(1 : ℝ) / 200 = -((1 : ℝ) / 200) by ring,
        Real.rpow_neg hnreal.le, ← one_div]
    have hellInv : ell ^ (-(11 : ℝ) / 6) = 1 / ell ^ (11 / 6 : ℝ) := by
      rw [show -(11 : ℝ) / 6 = -(11 / 6 : ℝ) by ring,
        Real.rpow_neg hell.le, ← one_div]
    calc
      11640 * (n : ℝ) ^ (-(1 : ℝ) / 200) =
          11640 / (n : ℝ) ^ (1 / 200 : ℝ) := by rw [hnInv]; ring
      _ ≤ 15 / ell ^ (11 / 6 : ℝ) := hinv
      _ = 15 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by
        calc
          15 / ell ^ (11 / 6 : ℝ) = 15 * (1 / ell ^ (11 / 6 : ℝ)) := by ring
          _ = 15 * ell ^ (-(11 : ℝ) / 6) := by rw [← hellInv]
          _ = 15 * (q ^ (2 / 3 : ℝ) * ell ^ Keff) := by rw [← htailScale]
          _ = 15 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by ring
  change ∀ (mu Lambda : ℝ), mu * Lambda = q →
    24 * ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
      6 * mu * (5 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) +
      24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 ≤
      45 * q ^ (2 / 3 : ℝ) * ell ^ Keff + 40 * (n : ℝ) ^ (-(1 : ℝ) / 5)
  intro mu Lambda hmuLambda
  have hcomponents :
      24 * ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
        24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 =
        11640 * (n : ℝ) ^ (-(1 : ℝ) / 200) := by
    rw [mul_pow, hnSquare]
    ring
  have hcomplement :
      6 * mu * (5 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) =
        30 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by
    calc
      6 * mu * (5 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) =
          30 * (mu * Lambda) * q ^ (-(1 : ℝ) / 3) * ell ^ Keff := by ring
      _ = 30 * (q * q ^ (-(1 : ℝ) / 3)) * ell ^ Keff := by
        rw [hmuLambda]
        ring
      _ = 30 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by rw [hqfactor]
  calc
    _ = (24 * ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
        24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2) +
          6 * mu * (5 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) := by ring
    _ = 11640 * (n : ℝ) ^ (-(1 : ℝ) / 200) +
        30 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by rw [hcomponents, hcomplement]
    _ ≤ 15 * q ^ (2 / 3 : ℝ) * ell ^ Keff +
        30 * q ^ (2 / 3 : ℝ) * ell ^ Keff := add_le_add hsmallPower le_rfl
    _ = 45 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by ring
    _ ≤ 45 * q ^ (2 / 3 : ℝ) * ell ^ Keff + 40 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
      exact le_add_of_nonneg_right (by positivity)

/-- The same component ledger still closes if the frozen complementary ridge
energy is charged at the more conservative `7 S` threshold.  The Gaussian
threshold has 42 of the available 45 logarithmic-scale units, and the two
ordinary component caps are eventually absorbed by the remaining three. -/
theorem eventually_initializationPostFirstKickSmoothLowFilter_component_budget_of_tex_7S_schedule
    {D : ℝ} :
    ∀ᶠ n : ℕ in atTop,
      let ell := Real.log (n : ℝ)
      let q := logarithmicTailTolerance n (D + 5)
      let Ksh := selectedShellExponent D (3 / 4)
      let Keff := selectedEffectiveExponent Ksh
      ∀ (mu Lambda : ℝ), mu * Lambda = q →
        24 * ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
          6 * mu * (7 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) +
          24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 ≤
          45 * q ^ (2 / 3 : ℝ) * ell ^ Keff +
            40 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (11 / 6 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 200)).comp_tendsto
      tendsto_natCast_atTop_atTop).const_mul_left (3880 : ℝ)
  have hscale : ∀ᶠ n : ℕ in atTop,
      3880 * (Real.log (n : ℝ)) ^ (11 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by
    filter_upwards [hsmall.eventuallyLE,
      hlog.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (2 : ℕ)] with n hsmallN hlogN hn
    have hlogPos : 0 < Real.log (n : ℝ) := by linarith
    have hleft : 0 ≤ 3880 * (Real.log (n : ℝ)) ^ (11 / 6 : ℝ) := by positivity
    have hright : 0 ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by positivity
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg hleft, abs_of_nonneg hright] using hsmallN
  filter_upwards [hscale, hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℕ)] with n hscaleN hlogN hn
  let ell : ℝ := Real.log (n : ℝ)
  let q : ℝ := logarithmicTailTolerance n (D + 5)
  let Ksh : ℝ := selectedShellExponent D (3 / 4)
  let Keff : ℝ := selectedEffectiveExponent Ksh
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hell : 0 < ell := by
    dsimp [ell]
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hq : q = ell ^ (-(D + 5)) := by
    simp [q, ell, logarithmicTailTolerance]
  have hqpos : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos hell _
  have hKeff : Keff = 2 * (D / 3 + 3 / 4) := by
    simp [Keff, Ksh, selectedEffectiveExponent, selectedShellExponent]
  have hscaleN : 3880 * ell ^ (11 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by
    simpa only [ell] using hscaleN
  have htailScale : q ^ (2 / 3 : ℝ) * ell ^ Keff = ell ^ (-(11 : ℝ) / 6) := by
    calc
      q ^ (2 / 3 : ℝ) * ell ^ Keff =
          ell ^ (-(D + 5) * (2 / 3 : ℝ)) * ell ^ (2 * (D / 3 + 3 / 4)) := by
        rw [hq, hKeff, ← Real.rpow_mul hell.le]
      _ = ell ^ ((-(D + 5) * (2 / 3 : ℝ)) + 2 * (D / 3 + 3 / 4)) := by
        rw [← Real.rpow_add hell]
      _ = ell ^ (-(11 : ℝ) / 6) := by congr 1 <;> ring
  have hqfactor : q * q ^ (-(1 : ℝ) / 3) = q ^ (2 / 3 : ℝ) := by
    calc
      q * q ^ (-(1 : ℝ) / 3) = q ^ (1 + (-(1 : ℝ) / 3)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one q]
        rw [← Real.rpow_add hqpos]
      _ = q ^ (2 / 3 : ℝ) := by congr 1 <;> ring
  have hnSquare : ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 =
      (n : ℝ) ^ (-(1 : ℝ) / 200) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnreal.le]
    congr 1 <;> ring
  have hlogPowerPos : 0 < ell ^ (11 / 6 : ℝ) := Real.rpow_pos_of_pos hell _
  have hnPowerPos : 0 < (n : ℝ) ^ (1 / 200 : ℝ) := by positivity
  have hratio : 3880 ≤ (n : ℝ) ^ (1 / 200 : ℝ) / ell ^ (11 / 6 : ℝ) :=
    (le_div_iff₀ hlogPowerPos).2 hscaleN
  have hsmallPower :
      11640 * (n : ℝ) ^ (-(1 : ℝ) / 200) ≤
        3 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by
    have hinv : 11640 / (n : ℝ) ^ (1 / 200 : ℝ) ≤
        3 / ell ^ (11 / 6 : ℝ) := by
      apply (div_le_iff₀ hnPowerPos).2
      calc
        11640 = 3 * 3880 := by norm_num
        _ ≤ 3 * ((n : ℝ) ^ (1 / 200 : ℝ) / ell ^ (11 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ = (3 / ell ^ (11 / 6 : ℝ)) * (n : ℝ) ^ (1 / 200 : ℝ) := by ring
    have hnInv : (n : ℝ) ^ (-(1 : ℝ) / 200) =
        1 / (n : ℝ) ^ (1 / 200 : ℝ) := by
      rw [show -(1 : ℝ) / 200 = -((1 : ℝ) / 200) by ring,
        Real.rpow_neg hnreal.le, ← one_div]
    have hellInv : ell ^ (-(11 : ℝ) / 6) = 1 / ell ^ (11 / 6 : ℝ) := by
      rw [show -(11 : ℝ) / 6 = -(11 / 6 : ℝ) by ring,
        Real.rpow_neg hell.le, ← one_div]
    calc
      11640 * (n : ℝ) ^ (-(1 : ℝ) / 200) =
          11640 / (n : ℝ) ^ (1 / 200 : ℝ) := by rw [hnInv]; ring
      _ ≤ 3 / ell ^ (11 / 6 : ℝ) := hinv
      _ = 3 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by
        calc
          3 / ell ^ (11 / 6 : ℝ) = 3 * (1 / ell ^ (11 / 6 : ℝ)) := by ring
          _ = 3 * ell ^ (-(11 : ℝ) / 6) := by rw [← hellInv]
          _ = 3 * (q ^ (2 / 3 : ℝ) * ell ^ Keff) := by rw [← htailScale]
          _ = 3 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by ring
  change ∀ (mu Lambda : ℝ), mu * Lambda = q →
    24 * ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
      6 * mu * (7 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) +
      24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 ≤
      45 * q ^ (2 / 3 : ℝ) * ell ^ Keff + 40 * (n : ℝ) ^ (-(1 : ℝ) / 5)
  intro mu Lambda hmuLambda
  have hcomponents :
      24 * ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
        24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 =
        11640 * (n : ℝ) ^ (-(1 : ℝ) / 200) := by
    rw [mul_pow, hnSquare]
    ring
  have hcomplement :
      6 * mu * (7 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) =
        42 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by
    calc
      6 * mu * (7 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) =
          42 * (mu * Lambda) * q ^ (-(1 : ℝ) / 3) * ell ^ Keff := by ring
      _ = 42 * (q * q ^ (-(1 : ℝ) / 3)) * ell ^ Keff := by
        rw [hmuLambda]
        ring
      _ = 42 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by rw [hqfactor]
  calc
    _ = (24 * ((n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 +
        24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2) +
          6 * mu * (7 * Lambda * q ^ (-(1 : ℝ) / 3) * ell ^ Keff) := by ring
    _ = 11640 * (n : ℝ) ^ (-(1 : ℝ) / 200) +
        42 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by rw [hcomponents, hcomplement]
    _ ≤ 3 * q ^ (2 / 3 : ℝ) * ell ^ Keff +
        42 * q ^ (2 / 3 : ℝ) * ell ^ Keff := add_le_add hsmallPower le_rfl
    _ = 45 * q ^ (2 / 3 : ℝ) * ell ^ Keff := by ring
    _ ≤ 45 * q ^ (2 / 3 : ℝ) * ell ^ Keff + 40 * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
      exact le_add_of_nonneg_right (by positivity)

/-- The deterministic field split consumes a joint-shell complementary-energy
charge. It therefore applies to the localized exposed-fiber Gaussian tail,
without requiring a global effective-dimension estimate. -/
theorem measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le_of_energy_charge
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu eps : ℝ}
    {hmu : 0 < mu} {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0)
    (hsmall : covarianceError ≤ mu / 2) (heps : 0 < eps)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (highCap errorCap complementEnergy : ℝ)
    (hscalarBudget :
      24 * highCap ^ 2 + 6 * mu * complementEnergy + 24 * errorCap ^ 2 ≤
        eps / 96 ^ 2)
    (highFailure errorFailure complementFailure : ℝ)
    (hhighFailureNonneg : 0 ≤ highFailure)
    (hhighFailure :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          ({z | highCap < ‖initializationPostFirstKickOutputStrictHighField
            target (M := M) eta tau z‖} ∩ shell) ≤ ENNReal.ofReal highFailure)
    (herrorFailure :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (shell ∩ {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError
            condition z‖}) ≤ errorFailure)
    (hcomplementFailure :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (shell ∩ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
            condition (mu / 2) (by linarith) complementEnergy) ≤ complementFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (shell ∩ {z | Real.sqrt eps / 96 <
          ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval) eta)
            chi mu (initializationPostFirstKickOutputInitialAmplitudeField target eta z)‖}) ≤
      highFailure + errorFailure + complementFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let highBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | highCap < ‖initializationPostFirstKickOutputStrictHighField
      target (M := M) eta tau z‖}
  let errorBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError condition z‖}
  let complementBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | complementEnergy < inner ℝ
      (finiteRankCovarianceResolvent
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
        (mu / 2) (by linarith)
        (initializationPostFirstKickStrictReferenceComplementField condition z))
      (initializationPostFirstKickStrictReferenceComplementField condition z)}
  let complementEnergyEvent :=
    initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
      condition (mu / 2) (by linarith) complementEnergy
  have hbadSubset : shell ∩ {z | Real.sqrt eps / 96 <
      ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) eta)
        chi mu (initializationPostFirstKickOutputInitialAmplitudeField target eta z)‖} ⊆
      ((shell ∩ highBad) ∪ (shell ∩ errorBad)) ∪ (shell ∩ complementBad) := by
    intro z hz
    rcases hz with ⟨hzShell, hzFilter⟩
    by_contra hnot
    have hnotHigh : z ∉ highBad := by
      intro h
      exact hnot (Or.inl (Or.inl ⟨hzShell, h⟩))
    have hnotError : z ∉ errorBad := by
      intro h
      exact hnot (Or.inl (Or.inr ⟨hzShell, h⟩))
    have hnotComplement : z ∉ complementBad := by
      intro h
      exact hnot (Or.inr ⟨hzShell, h⟩)
    have hhigh : ‖initializationPostFirstKickOutputStrictHighField
        target (M := M) eta tau z‖ ≤ highCap := by
      exact le_of_not_gt (by simpa only [highBad, Set.mem_setOf_eq] using hnotHigh)
    have herror : ‖initializationPostFirstKickStrictComplementFieldError
        condition z‖ ≤ errorCap := by
      exact le_of_not_gt (by simpa only [errorBad, Set.mem_setOf_eq] using hnotError)
    have hcomplement :
        inner ℝ
          (finiteRankCovarianceResolvent
            (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
            (mu / 2) (by linarith)
            (initializationPostFirstKickStrictReferenceComplementField condition z))
          (initializationPostFirstKickStrictReferenceComplementField condition z) ≤
          complementEnergy := by
      exact le_of_not_gt
        (by simpa only [complementBad, Set.mem_setOf_eq] using hnotComplement)
    have hfield :=
      norm_initializationPostFirstKickSmoothLowFilter_initialField_le_of_referenceSplit_scalarBudget
      condition hn hzShell hsmall heps chi hcut highCap errorCap complementEnergy
      hhigh herror hcomplement hscalarBudget
    exact (not_lt_of_ge hfield) hzFilter
  have hcomplementSubset : shell ∩ complementBad ⊆ shell ∩ complementEnergyEvent := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    exact (show complementEnergy < _ from hz.2).le
  have hcomplementTail : μ.real (shell ∩ complementBad) ≤ complementFailure :=
    (measureReal_mono hcomplementSubset).trans hcomplementFailure
  have hunion : μ.real (((shell ∩ highBad) ∪ (shell ∩ errorBad)) ∪
      (shell ∩ complementBad)) ≤
      μ.real (shell ∩ highBad) + μ.real (shell ∩ errorBad) +
        μ.real (shell ∩ complementBad) := by
    have htwo : μ.real ((shell ∩ highBad) ∪ (shell ∩ errorBad)) ≤
        μ.real (shell ∩ highBad) + μ.real (shell ∩ errorBad) :=
      measureReal_union_le _ _
    calc
      μ.real (((shell ∩ highBad) ∪ (shell ∩ errorBad)) ∪ (shell ∩ complementBad)) ≤
          μ.real ((shell ∩ highBad) ∪ (shell ∩ errorBad)) +
            μ.real (shell ∩ complementBad) :=
        measureReal_union_le _ _
      _ ≤ _ := by nlinarith [htwo]
  calc
    μ.real (shell ∩ {z | Real.sqrt eps / 96 <
        ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) eta)
          chi mu (initializationPostFirstKickOutputInitialAmplitudeField target eta z)‖}) ≤
        μ.real (((shell ∩ highBad) ∪ (shell ∩ errorBad)) ∪ (shell ∩ complementBad)) := by
      apply measureReal_mono hbadSubset
    _ ≤ highFailure + errorFailure + complementFailure := by
      have hhigh : μ.real (shell ∩ highBad) ≤ highFailure := by
        have hhigh' : μ (shell ∩ highBad) ≤ ENNReal.ofReal highFailure := by
          simpa only [highBad, Set.inter_comm] using hhighFailure
        calc
          μ.real (shell ∩ highBad) ≤ (ENNReal.ofReal highFailure).toReal := by
            rw [Measure.real]
            exact (ENNReal.toReal_le_toReal (measure_ne_top μ _)
              ENNReal.ofReal_ne_top).mpr hhigh'
          _ = highFailure := ENNReal.toReal_ofReal hhighFailureNonneg
      have herror : μ.real (shell ∩ errorBad) ≤ errorFailure := by
        simpa only [μ, errorBad] using herrorFailure
      nlinarith [hunion, hhigh, herror, hcomplementTail]

/-- Joint shell probability for the adaptive smooth-filter failure.  The
strict-high and comparison-error tails are charged only on the shell, matching
the paper's joint probability statement.  The frozen-complement ridge tail is
global; no conditional Gaussian law after shell conditioning is asserted. -/
theorem measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu eps : ℝ}
    {hmu : 0 < mu} {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0)
    (hsmall : covarianceError ≤ mu / 2) (heps : 0 < eps)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (highCap errorCap complementEnergy c : ℝ)
    (hc : 0 ≤ c) (hhalf : c / 3 ≤ 1 / 2)
    (hscalarBudget :
      24 * highCap ^ 2 + 6 * mu * complementEnergy + 24 * errorCap ^ 2 ≤
        eps / 96 ^ 2)
    (highFailure errorFailure : ℝ)
    (hhighFailureNonneg : 0 ≤ highFailure)
    (hhighFailure :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          ({z | highCap < ‖initializationPostFirstKickOutputStrictHighField
            target (M := M) eta tau z‖} ∩ shell) ≤ ENNReal.ofReal highFailure)
    (herrorFailure :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (shell ∩ {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError
            condition z‖}) ≤ errorFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (shell ∩ {z | Real.sqrt eps / 96 <
          ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval) eta)
            chi mu (initializationPostFirstKickOutputInitialAmplitudeField target eta z)‖}) ≤
      highFailure + errorFailure +
        Real.exp (-(c * complementEnergy / 2) + c * (2 * dimensionBound) / 3) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
    condition (mu / 2) (by linarith) complementEnergy
  have htail := condition.measure_strictComplement_energy_le_exp_of_unit_spectralRadius
    hn complementEnergy c hc hhalf
  have hENN : P E ≤ ENNReal.ofReal
      (Real.exp (-(c * complementEnergy / 2) + c * (2 * dimensionBound) / 3)) := by
    simpa only [P, E, Set.mem_setOf_eq,
      initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent,
      initializationPostFirstKickStrictReferenceFeatureMapAt,
      initializationPostFirstKickStrictReferenceComplementField_apply,
      initializationActualStrictComplementCovarianceResolventEnergyEvent,
      initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
      initializationActualStrictEnvironmentHigh, initializationActualStrictComplement,
      sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin] using htail
  have henergy : P.real (shell ∩ E) ≤
      Real.exp (-(c * complementEnergy / 2) + c * (2 * dimensionBound) / 3) := by
    apply (measureReal_mono Set.inter_subset_right).trans
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_pos _).le)
  exact measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le_of_energy_charge
    condition hn hsmall heps chi hcut highCap errorCap complementEnergy hscalarBudget
    highFailure errorFailure _ hhighFailureNonneg hhighFailure herrorFailure henergy

#print axioms
  measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le_of_energy_charge

/-- The paper's measurable frozen-high upper shell supplies the local trace
input for the initialized-field low-filter charge. The inverse-ridge global
dimension field of `condition` is not used to calibrate the Gaussian tail. -/
theorem measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le_of_readable_upperShell
    {n r M : ℕ} (target : RealTrigPolynomial)
    (expansion q qThird Lambda ell rowThreshold eps : ℝ)
    (hq : 0 < q) (hqThird : 0 < qThird) (hqThird_cube : qThird ^ 3 = q)
    (hLambda : 0 < Lambda) (hell : 1 ≤ ell) (hbalance : qThird ≤ Lambda * ell)
    {tau dimensionBound covarianceError : ℝ}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau (q / Lambda) (div_pos hq hLambda)
      shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hn : n ≠ 0) (hr : 25 ≤ r)
    (hrow : 4 * rowThreshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hshell : ∀ z ∈ shell, initializationActualStrictEnvironmentHigh
      (n := n) (r := r) M tau z ∈
        initializationPostKickStrictProjectionUpperReferenceShell target expansion
          rowThreshold (3 * Real.sqrt (r : ℝ) * Lambda * ell))
    (hsmall : covarianceError ≤ (q / Lambda) / 2) (heps : 0 < eps)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (highCap errorCap highFailure errorFailure : ℝ)
    (hscalarBudget :
      24 * highCap ^ 2 + 6 * (q / Lambda) * (5 * Lambda * ell / qThird) +
        24 * errorCap ^ 2 ≤ eps / 96 ^ 2)
    (hhighFailureNonneg : 0 ≤ highFailure)
    (hhighFailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ({z | highCap < ‖initializationPostFirstKickOutputStrictHighField
          target (M := M) (etaKick n r expansion) tau z‖} ∩ shell) ≤
          ENNReal.ofReal highFailure)
    (herrorFailure :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (shell ∩ {z | errorCap < ‖initializationPostFirstKickStrictComplementFieldError
          condition z‖}) ≤ errorFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (shell ∩ {z | Real.sqrt eps / 96 <
        ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) (etaKick n r expansion))
          chi (q / Lambda)
          (initializationPostFirstKickOutputInitialAmplitudeField target
            (etaKick n r expansion) z)‖}) ≤
      highFailure + errorFailure +
        Real.exp (-(13 / 112 : ℝ) * (5 * Lambda * ell / qThird)) := by
  have henergy :=
    condition.measureReal_adaptiveLowFilterGaussian_complement_energy_inter_shell_le_trace_exp
      (S := 5 * Lambda * ell / qThird)
      hn (initializationPostKickStrictProjectionUpperReferenceShell target expansion
        rowThreshold (3 * Real.sqrt (r : ℝ) * Lambda * ell))
      (measurableSet_initializationPostKickStrictProjectionUpperReferenceShell
        target expansion rowThreshold _) hshell ?_
  · exact measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le_of_energy_charge
      condition hn hsmall heps chi hcut highCap errorCap _ hscalarBudget
      highFailure errorFailure _ hhighFailureNonneg hhighFailure herrorFailure henergy
  · intro e high heh
    rw [hreference]
    exact strictReferenceCandidate_complementTrace_half_le_five_scale_on_upperShell
      hn hr target expansion tau q qThird Lambda ell rowThreshold
      heh hrow hq hqThird hqThird_cube hLambda hell hbalance

#print axioms
  measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le_of_readable_upperShell

/-- The global strict-complement Gaussian tail at the conservative `7 S`
energy threshold.  With the selected dimension ledger `dimensionBound ≤ 5 S`,
the Chernoff exponent is `-7 S / 2 + 10 S / 3 = -S / 6`.  This bound is
unconditional with respect to the shell; intersecting with the shell only
shrinks the event. -/
theorem measureReal_initializationPostFirstKickStrictReferenceComplementEnergy_inter_shell_le_exp_of_7S
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (S : ℝ) (hdimension : dimensionBound ≤ 5 * S) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (shell ∩ initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
        condition (mu / 2) (by linarith) (7 * S)) ≤ Real.exp (-S / 6) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let E := initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent
    condition (mu / 2) (by linarith) (7 * S)
  have htailENN : μ E ≤ ENNReal.ofReal
      (Real.exp (-(1 * (7 * S) / 2) + 1 * (2 * dimensionBound) / 3)) := by
    have htail := condition.measure_strictComplement_energy_le_exp_of_unit_spectralRadius
      hn (7 * S) 1 (by norm_num) (by norm_num)
    simpa only [μ, E, initializationPostFirstKickStrictReferenceComplementRidgeEnergyEvent,
      Set.mem_setOf_eq, initializationPostFirstKickStrictReferenceFeatureMapAt,
      initializationPostFirstKickStrictReferenceComplementField_apply,
      initializationActualStrictComplementCovarianceResolventEnergyEvent,
      initializationActualStrictComplementCovarianceResolventEnergyPairEvent,
      initializationActualStrictEnvironmentHigh,
      initializationActualStrictComplement,
      sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin] using htail
  have hexponent : -(1 * (7 * S) / 2) + 1 * (2 * dimensionBound) / 3 ≤ -S / 6 := by
    nlinarith [hdimension]
  have htailENN' : μ E ≤ ENNReal.ofReal (Real.exp (-S / 6)) := by
    calc
      μ E ≤ ENNReal.ofReal
          (Real.exp (-(1 * (7 * S) / 2) + 1 * (2 * dimensionBound) / 3)) := htailENN
      _ ≤ ENNReal.ofReal (Real.exp (-S / 6)) := by
        apply ENNReal.ofReal_le_ofReal
        exact Real.exp_le_exp.mpr hexponent
  have htailReal : μ.real E ≤ Real.exp (-S / 6) := by
    rw [Measure.real]
    calc
      (μ E).toReal ≤ (ENNReal.ofReal (Real.exp (-S / 6))).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top μ E) ENNReal.ofReal_ne_top).mpr htailENN'
      _ = Real.exp (-S / 6) := ENNReal.toReal_ofReal (Real.exp_pos _).le
  change μ.real (shell ∩ E) ≤ Real.exp (-S / 6)
  exact (measureReal_mono Set.inter_subset_right).trans htailReal

/-- An exponential tail at any positive log-power scale beats every fixed
inverse-log confidence tolerance. Accuracy and confidence exponents are independent. -/
theorem eventually_exp_neg_mul_log_rpow_le_logTail
    (c p D : ℝ) (hc : 0 < c) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c * (Real.log (n : ℝ)) ^ p)) ≤ logarithmicTailTolerance n D := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 1 hp).comp_tendsto hlog).const_mul_left
    (D / c)
  filter_upwards [hsmall.eventuallyLE, hlog.eventually (eventually_gt_atTop 1)]
    with n hs hn
  let L := Real.log (n : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hscale : (D / c) * Real.log L ≤ L ^ p := by
    calc
      _ ≤ |(D / c) * Real.log L| := le_abs_self _
      _ ≤ |L ^ p| := by
        simpa only [L, Real.norm_eq_abs, Function.comp_apply, Real.rpow_one] using hs
      _ = L ^ p := abs_of_nonneg (Real.rpow_nonneg hL.le _)
  have hcoef : c * (D / c) = D := by field_simp
  have hbound : D * Real.log L ≤ c * L ^ p := by
    calc
      _ = c * ((D / c) * Real.log L) := by rw [← mul_assoc, hcoef]
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale hc.le
  change Real.exp (-(c * L ^ p)) ≤ L ^ (-D)
  conv_rhs => rw [Real.rpow_def_of_pos hL]
  exact Real.exp_le_exp.mpr (by nlinarith [hbound])

/-- The selected logarithmic schedule makes the `7 S` complementary-energy
tail smaller than the requested inverse-logarithmic charge. -/
theorem eventually_exp_neg_texAdaptiveLowFilter_schedule_le_inverseLog
    {D lambda : ℝ} (hD : 0 ≤ D) (hlambda : 0 < lambda) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-((Real.log (n : ℝ)) ^
        (lambda + (D + 5) / 3 +
          selectedEffectiveExponent (selectedShellExponent D (3 / 4))) / 6)) ≤
        (Real.log (n : ℝ)) ^ (-(D + 4)) := by
  have hKeff : selectedEffectiveExponent (selectedShellExponent D (3 / 4)) =
      2 * (D / 3 + 3 / 4) := by
    simp [selectedEffectiveExponent, selectedShellExponent]
  let p : ℝ := lambda + (D + 5) / 3 +
    selectedEffectiveExponent (selectedShellExponent D (3 / 4))
  have hp : 0 < p := by
    dsimp [p]
    rw [hKeff]
    positivity
  have h := eventually_exp_neg_mul_log_rpow_le_logTail (1 / 6) p (D + 4)
    (by norm_num) hp
  simpa only [p, logarithmicTailTolerance, one_div, div_eq_mul_inv, mul_comm, one_mul] using h

/-- Obtain the initialized-field low-filter bad-event charge directly from
the reusable renewal candidate tail and strict-block map-error ledger. -/
theorem measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le_of_renewal_and_blockError
    {n r : ℕ} {target : RealTrigPolynomial} (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion mu delta candidateRadius errorCap B A W H : ℝ) (hmu : 0 < mu)
    (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {shell : Set (InitializationCoordinate n r → ℝ)}
    {dimensionBound covarianceError : ℝ}
    (environmentShell : Set (NonAmplitudeEnvironment n r))
    (henvironmentShell : MeasurableSet environmentShell)
    (hsampleEnvironment : ∀ z, z ∈ shell →
      nonAmplitudeEnvironmentTuple n r z ∈ environmentShell)
    (renewalGood : Set (InitializationCoordinate n r → ℝ))
    (renewalFailure : ℝ) (hrenewalFailure : 0 ≤ renewalFailure)
    (hrenewalLedger :
      (initializationProbabilitySpace n r : Measure
        (InitializationCoordinate n r → ℝ)) renewalGoodᶜ ≤
          ENNReal.ofReal renewalFailure)
    (C : ℝ) (hC : 0 ≤ C)
    (htau : 0 < positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20))
    (hcross : ∀ z : InitializationCoordinate n r → ℝ,
      nonAmplitudeEnvironmentTuple n r z ∈ environmentShell → z ∈ renewalGood →
        ‖(initializationPostFirstKickStrictReferenceCandidateFeatureMap
            target (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix
              (M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20))
              (nonAmplitudeEnvironmentTuple n r z)
              (positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20))).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))).comp
          (sourceShiftedLegendreL2HilbertEuclideanCompression
            (nonAmplitudeEnvironmentTuple n r z)
            (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20))).adjoint‖ ≤ C)
    (hCandidateRadius : ((positiveStrictTailCutoff n r delta 1
      (1 / (n : ℝ) ^ 20))⁻¹ * C) *
      Real.sqrt ((4 * (((r + 1) *
        (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20) + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2)) < candidateRadius)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion)
      (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20))
      (positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20))
      mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion))
    (hscalar : initializationPostFirstKickStrictReferenceMapErrorScale
      (n := n) (r := r) target expansion B A W
      (initializationStrictHighFiniteRankGaussianSourceRadius r
        (generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)) W delta)
      (1 / (n : ℝ) ^ 10) ≤ errorCap)
    (hsmall : covarianceError ≤ mu / 2) (eps : ℝ) (heps : 0 < eps)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (complementEnergy c : ℝ) (hc : 0 ≤ c) (hhalf : c / 3 ≤ 1 / 2)
    (hscalarBudget :
      24 * (candidateRadius + errorCap) ^ 2 + 6 * mu * complementEnergy +
        24 * errorCap ^ 2 ≤ eps / 96 ^ 2) :
    let mapBudget :=
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          ENNReal.ofReal delta)) +
        (ENNReal.ofReal (2 * delta) +
          ENNReal.ofReal ((4 / 3 : ℝ) / (n : ℝ) ^ 20));
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (shell ∩ {z | Real.sqrt eps / 96 <
          ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval) (etaKick n r expansion))
            chi mu (initializationPostFirstKickOutputInitialAmplitudeField
              target (etaKick n r expansion) z)‖}) ≤
      (ENNReal.ofReal renewalFailure + ENNReal.ofReal delta + mapBudget).toReal +
        mapBudget.toReal +
          Real.exp (-(c * complementEnergy / 2) + c * (2 * dimensionBound) / 3) := by
  let M := generalDeltaStrictTailDegree n r delta 1 (1 / (n : ℝ) ^ 20)
  let tau := positiveStrictTailCutoff n r delta 1 (1 / (n : ℝ) ^ 20)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let mapBudget :=
    (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
      (ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal delta)) +
      (ENNReal.ofReal (2 * delta) + ENNReal.ofReal ((4 / 3 : ℝ) / (n : ℝ) ^ 20))
  let highBudget := ENNReal.ofReal renewalFailure + ENNReal.ofReal delta + mapBudget
  let highFailure := highBudget.toReal
  let errorFailure := mapBudget.toReal
  have hmapBudgetFinite : mapBudget ≠ ∞ := by
    dsimp [mapBudget]
    apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.add_ne_top.mpr
      constructor
      · exact ENNReal.ofReal_ne_top
      · apply ENNReal.add_ne_top.mpr
        exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    · apply ENNReal.add_ne_top.mpr
      exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hhighBudgetFinite : highBudget ≠ ∞ := by
    dsimp [highBudget]
    apply ENNReal.add_ne_top.mpr
    exact ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, hmapBudgetFinite⟩
  have hhighFailureNonneg : 0 ≤ highFailure := by positivity
  have hhighTail := measure_initializationPostKickActualStrictHighField_badEvent_inter_shell_le
    target hn hr expansion mu delta candidateRadius errorCap B A W H hmu hdelta hdeltaOne
    hB hA hW hH environmentShell henvironmentShell hsampleEnvironment renewalGood renewalFailure
    hrenewalFailure hrenewalLedger C hC htau hcross hCandidateRadius condition hreference hscalar
  let highBad := {z | candidateRadius + errorCap <
    ‖initializationPostFirstKickOutputStrictHighField target (M := M)
      (etaKick n r expansion) tau z‖} ∩ shell
  have hhighRaw : μ highBad ≤ highBudget := by
    simpa only [μ, highBad, M, tau, highBudget, mapBudget] using hhighTail
  have hhighFailure : μ highBad ≤ ENNReal.ofReal highFailure := by
    change μ highBad ≤ ENNReal.ofReal highBudget.toReal
    rw [ENNReal.ofReal_toReal hhighBudgetFinite]
    exact hhighRaw
  have hMapUnion := measure_initializationPostFirstKickStrictReferenceBlockMapError_badEvent_inter_shell_le
    (n := n) (r := r) target hn hr expansion mu hmu (shell := shell)
    (dimensionBound := dimensionBound) (covarianceError := covarianceError)
    delta errorCap B A W H hdelta hdeltaOne hB hA hW hH condition hreference hscalar
  let errorBad := {z | errorCap <
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖}
  let highMapBad := {z | errorCap <
    ‖initializationPostFirstKickStrictHighBlockMapError
      (n := n) (r := r) (M := M) target expansion tau z‖}
  have herrorENN : μ (shell ∩ errorBad) ≤ mapBudget := by
    have hsubset : shell ∩ errorBad ⊆ (highMapBad ∪ errorBad) ∩ shell := by
      intro z hz
      exact ⟨Or.inr hz.2, hz.1⟩
    calc
      μ (shell ∩ errorBad) ≤ μ ((highMapBad ∪ errorBad) ∩ shell) := measure_mono hsubset
      _ ≤ mapBudget := by simpa only [μ, M, tau, mapBudget, highMapBad, errorBad] using hMapUnion
  have herrorFailure : μ.real (shell ∩ errorBad) ≤ errorFailure := by
    change (μ (shell ∩ errorBad)).toReal ≤ mapBudget.toReal
    exact ENNReal.toReal_mono hmapBudgetFinite herrorENN
  have hfilter := measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le
    condition hn hsmall heps chi hcut (candidateRadius + errorCap) errorCap
    complementEnergy c hc hhalf hscalarBudget highFailure errorFailure
    hhighFailureNonneg hhighFailure herrorFailure
  simpa only [μ, highFailure, highBudget, errorFailure, mapBudget] using hfilter

/-- The canonical three-way complementary-error charge is inserted into
the readable local-trace estimate. Only the high-field charge, geometric
upper-shell membership, and deterministic accuracy budget remain inputs. -/
theorem eventually_readableLowFilter_tail_le_of_highField_charge
    (target : RealTrigPolynomial) (lambda : ℝ) {R D : ℝ}
    (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let confidence := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (confidence / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      let expansion := (Real.log (n : ℝ)) ^ lambda
      ∀ (q qThird Lambda ell rowThreshold eps : ℝ)
        (hq : 0 < q) (hqThird : 0 < qThird) (hqThird_cube : qThird ^ 3 = q)
        (hLambda : 0 < Lambda) (hell : 1 ≤ ell) (hbalance : qThird ≤ Lambda * ell)
        (dimensionBound covarianceError : ℝ)
        (shell : Set (InitializationCoordinate n r → ℝ))
        (condition : InitializationPostFirstKickStrictReferenceCondition
          target (etaKick n r expansion) M tau (q / Lambda) (div_pos hq hLambda)
          shell dimensionBound covarianceError),
        condition.referenceFeatureMap =
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target
            (etaKick n r expansion) →
        n ≠ 0 → 25 ≤ r → 4 * rowThreshold ≤ (n : ℝ) / (2 * (r : ℝ)) →
        (∀ z ∈ shell, initializationActualStrictEnvironmentHigh
          (n := n) (r := r) M tau z ∈
            initializationPostKickStrictProjectionUpperReferenceShell target expansion
              rowThreshold (3 * Real.sqrt (r : ℝ) * Lambda * ell)) →
        covarianceError ≤ (q / Lambda) / 2 → 0 < eps →
        ∀ (chi : ℝ → ℝ), TeXSmoothSpectralCutoff chi →
        ∀ (highCap highFailure : ℝ),
        24 * highCap ^ 2 + 6 * (q / Lambda) * (5 * Lambda * ell / qThird) +
          24 * (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) ^ 2 ≤ eps / 96 ^ 2 →
        0 ≤ highFailure →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ({z | highCap < ‖initializationPostFirstKickOutputStrictHighField
            target (M := M) (etaKick n r expansion) tau z‖} ∩ shell) ≤
              ENNReal.ofReal highFailure →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (shell ∩ {z | Real.sqrt eps / 96 <
            ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval) (etaKick n r expansion))
              chi (q / Lambda)
              (initializationPostFirstKickOutputInitialAmplitudeField target
                (etaKick n r expansion) z)‖}) ≤
          highFailure + 3 * logarithmicTailTolerance n D +
            Real.exp (-(13 / 112 : ℝ) * (5 * Lambda * ell / qThird)) := by
  filter_upwards [eventually_measureReal_zeroCutoffStrictComplementFieldError_le_threeLogTail
    target hR hD lambda] with n herror
  dsimp only at herror ⊢
  intro q qThird Lambda ell rowThreshold eps hq hqThird hqThird_cube
    hLambda hell hbalance dimensionBound covarianceError shell condition
    hreference hn hr hrow hshell hsmall heps chi hcut highCap highFailure
    hscalar hfailureNonneg hfailure
  have herrorGlobal := herror (q / Lambda) (div_pos hq hLambda) shell
    dimensionBound covarianceError condition hreference
  have herrorJoint :
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
        (shell ∩ {z | 22 * (n : ℝ) ^ (-(1 : ℝ) / 400) <
          ‖initializationPostFirstKickStrictComplementFieldError condition z‖}) ≤
        3 * logarithmicTailTolerance n D :=
    (measureReal_mono Set.inter_subset_right).trans herrorGlobal
  exact measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le_of_readable_upperShell
    target ((Real.log (n : ℝ)) ^ lambda) q qThird Lambda ell rowThreshold eps
    hq hqThird hqThird_cube hLambda hell hbalance condition hreference hn hr hrow hshell
    hsmall heps chi hcut highCap (22 * (n : ℝ) ^ (-(1 : ℝ) / 400)) highFailure
    (3 * logarithmicTailTolerance n D) hscalar hfailureNonneg hfailure herrorJoint

/-- On the canonical renewal schedule, the finite-rank discrepancy charge
transfers any frozen-candidate estimate to the literal strict-high field.
No global source-amplitude bound or strict-reference condition is needed. -/
theorem eventually_strictHighField_tail_le_candidate_add_logTail
    (target : RealTrigPolynomial) (lambda : ℝ) {R D : ℝ}
    (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let M := generalDeltaStrictTailDegree n r (q / 4) 1 (1 / (n : ℝ) ^ 20)
      let tau := renewalScalePositiveStrictCutoff n r M
      ∀ (environmentShell : Set (NonAmplitudeEnvironment n r))
        (shell : Set (InitializationCoordinate n r → ℝ)) (candidateRadius : ℝ)
        (candidateFailure : ℝ≥0∞),
        (∀ z, z ∈ shell → nonAmplitudeEnvironmentTuple n r z ∈ environmentShell) →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | nonAmplitudeEnvironmentTuple n r z ∈ environmentShell ∧
            candidateRadius < ‖initializationPostKickFrozenHighCandidateField
              target (M := M) (etaKick n r ((Real.log (n : ℝ)) ^ lambda)) tau z‖} ≤
          candidateFailure →
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          ({z | candidateRadius + (n : ℝ) ^ (-(1 : ℝ) / 400) <
            ‖initializationPostFirstKickOutputStrictHighField target (M := M)
              (etaKick n r ((Real.log (n : ℝ)) ^ lambda)) tau z‖} ∩ shell) ≤
          candidateFailure + ENNReal.ofReal (logarithmicTailTolerance n D) := by
  filter_upwards [eventually_measureReal_strictHighBlockMapError_bad_le_logTail
    target lambda hR hD] with n hmap
  dsimp only at hmap ⊢
  intro environmentShell shell candidateRadius candidateFailure henv hcandidate
  let r := logarithmicHiddenRank R n
  let M := generalDeltaStrictTailDegree n r
    (logarithmicTailTolerance n (D + 5) / 4) 1 (1 / (n : ℝ) ^ 20)
  let tau := renewalScalePositiveStrictCutoff n r M
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let mapBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | (n : ℝ) ^ (-(1 : ℝ) / 400) <
    ‖initializationPostFirstKickStrictHighBlockMapError (M := M) target
      ((Real.log (n : ℝ)) ^ lambda) tau z‖}
  have hmapENN : P (mapBad ∩ shell) ≤
      ENNReal.ofReal (logarithmicTailTolerance n D) := by
    calc
      P (mapBad ∩ shell) ≤ P mapBad := measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal (P.real mapBad) := (ofReal_measureReal (by finiteness)).symm
      _ ≤ ENNReal.ofReal (logarithmicTailTolerance n D) := ENNReal.ofReal_le_ofReal hmap
  have htail := measure_initializationPostKickActualStrictHighField_badEvent_le_of_candidate_and_mapError
    target (n := n) (r := r) (M := M) ((Real.log (n : ℝ)) ^ lambda) tau
    candidateRadius ((n : ℝ) ^ (-(1 : ℝ) / 400)) environmentShell shell
    hcandidate hmapENN
  refine (measure_mono ?_).trans htail
  intro z hz
  exact ⟨⟨henv z hz.2, hz.1⟩, hz.2⟩

end

end MMNNTrain

open MMNNTrain

#print axioms
  norm_sq_initializationPostFirstKickSmoothLowFilter_initialField_le_of_frozenReferenceEvaluatedBlocks
#print axioms
  norm_sq_initializationPostFirstKickSmoothLowFilter_initialField_le_of_referenceSplit
#print axioms
  norm_initializationPostFirstKickSmoothLowFilter_initialField_le_of_referenceSplit_scalarBudget
#print axioms
  measureReal_initializationPostFirstKickSmoothLowFilter_initialField_badEvent_inter_shell_le
#print axioms eventually_strictHighField_tail_le_candidate_add_logTail
#print axioms eventually_readableLowFilter_tail_le_of_highField_charge
