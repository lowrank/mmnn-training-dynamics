import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickResidualL2Split
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickActualFeatureMap
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceStandardization
import MMNNTrain.Model.Target.TargetParametrixResolventTransfer

/-!
The literal strict-source split of the post-first-kick residual.

The four-term first-kick identity already separates the fixed target/bias,
initialized output field, and two update corrections.  This file further
splits that initialized field into its actual strict-high and complementary
source components.  The identity is exact.  It does not compare the actual
complementary field with a frozen-high reference field or assert a tail.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The initialized output-amplitude field evaluated at the literal
post-first-kick features. -/
noncomputable def initializationPostFirstKickOutputInitialAmplitudeField
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)

/-- The literal strict-high part of the initialized output field at the
post-first-kick features. -/
noncomputable def initializationPostFirstKickOutputStrictHighField
    (target : RealTrigPolynomial) {n r M : ℕ} (eta tau : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
    ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
      (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))

/-- The literal strict-complement part of the initialized output field at the
post-first-kick features. -/
noncomputable def initializationPostFirstKickOutputStrictComplementField
    (target : RealTrigPolynomial) {n r M : ℕ} (eta tau : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
    ((sourceActualCompressionStrictHighComplementMatrix (M := M)
      (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))

/-- The fixed target and initial output-bias part of the post-kick residual. -/
noncomputable def initializationPostFirstKickTargetBiasResidual
    (target : RealTrigPolynomial) {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (decodeInitialization z).2.outputBias • RealTrigPolynomial.oneL2 - target.evalL2

/-- The exact output-bias update contribution to the post-kick residual. -/
noncomputable def initializationPostFirstKickOutputBiasCorrection
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (eta * ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y
    ∂normalizedIntervalMeasure) • RealTrigPolynomial.oneL2

/-- The exact output-amplitude update contribution to the post-kick residual. -/
noncomputable def initializationPostFirstKickOutputAmplitudeCorrection
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  eta • outerFeatureSynthesis (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      eta)
    (fun k => ∫ y, residual (decodeInitialization z).1 (decodeInitialization z).2 target.eval y *
      outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k y
        ∂normalizedIntervalMeasure)

/-- At nonzero width, the standardized source map at the updated features is
exactly the initialized output field with its physical amplitudes. -/
theorem initializationPostFirstKickOutputInitialAmplitudeField_eq_synthesis
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    initializationPostFirstKickOutputInitialAmplitudeField target eta z =
      outerFeatureSynthesis (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta)
        (decodeInitialization z).2.outputAmplitude := by
  have hwidth : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hwidth)
  unfold initializationPostFirstKickOutputInitialAmplitudeField
  rw [initializationPostFirstKickOutputFeatureEuclideanSynthesis_apply,
    initializationStandardizedOutputAmplitudeEuclideanVector_eq_sqrt_smul,
    (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply]
  unfold outerFeatureSynthesis
  rw [Finset.smul_sum]
  simp only [Pi.smul_apply, initializationOutputAmplitudeVector,
    decodeInitialization_outputAmplitude]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]

/-- The literal initialized output field is the sum of its actual strict-high
and strict-complement source parts. -/
theorem initializationPostFirstKickOutputInitialAmplitudeField_eq_strictSourceSplit
    (target : RealTrigPolynomial) {n r M : ℕ} (eta tau : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    initializationPostFirstKickOutputInitialAmplitudeField target eta z =
      initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z +
        initializationPostFirstKickOutputStrictComplementField target (M := M) eta tau z := by
  unfold initializationPostFirstKickOutputInitialAmplitudeField
    initializationPostFirstKickOutputStrictHighField
    initializationPostFirstKickOutputStrictComplementField
  rw [← map_add, sourceActualCompressionStrictHighProjection_add_complement_apply]

/-- A comparison of the actual and frozen reference feature maps controls the
corresponding strict-complement fields by the standard operator-norm bound.
The required map comparison is deliberately an input, not a consequence of a
covariance comparison. -/
theorem norm_initializationPostFirstKickOutputStrictComplementField_sub_reference_le
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    ‖initializationPostFirstKickOutputStrictComplementField target (M := M) eta tau z -
        initializationPostFirstKickStrictReferenceComplementField condition z‖ ≤
      ‖initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z -
          condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
            ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ *
        ‖(sourceActualCompressionStrictHighComplementMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ := by
  unfold initializationPostFirstKickOutputStrictComplementField
    initializationPostFirstKickStrictReferenceComplementField
    initializationStrictHighReferenceComplementField
  rw [← sub_apply]
  exact ContinuousLinearMap.le_opNorm _ _

/-- The literal discrepancy between the actual and frozen-reference strict
complementary output fields. -/
noncomputable def initializationPostFirstKickStrictComplementFieldError
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  initializationPostFirstKickOutputStrictComplementField target (M := M) eta tau z -
    initializationPostFirstKickStrictReferenceComplementField condition z

/-- When the reference map is the literal frozen-high candidate, the field
error in the residual ledger is exactly the manuscript's vector-specific
feature-map discrepancy `d_X` applied to the strict complementary source.
This identity is intentionally weaker than an operator-norm comparison: the
entry ledger needs only this one random field. -/
theorem initializationPostFirstKickStrictComplementFieldError_eq_candidate
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta)
    (z : InitializationCoordinate n r → ℝ) :
    initializationPostFirstKickStrictComplementFieldError condition z =
      initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
        ((sourceActualCompressionStrictHighComplementMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta
          (nonAmplitudeEnvironmentTuple n r z)
          ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
          ((sourceActualCompressionStrictHighComplementMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) := by
  unfold initializationPostFirstKickStrictComplementFieldError
    initializationPostFirstKickOutputStrictComplementField
  rw [initializationPostFirstKickStrictReferenceComplementField_apply, hreference]

/-- The literal post-kick residual reassembled using the frozen-reference
complementary field and its explicit actual/reference discrepancy. -/
theorem initializationPostFirstKickOutputResidual_eq_referenceComplementSplit
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    initializationPostFirstKickOutputResidual target eta z =
      initializationPostFirstKickTargetBiasResidual target z +
        initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z +
          initializationPostFirstKickStrictReferenceComplementField condition z +
            initializationPostFirstKickStrictComplementFieldError condition z -
              initializationPostFirstKickOutputBiasCorrection target eta z -
                initializationPostFirstKickOutputAmplitudeCorrection target eta z := by
  unfold initializationPostFirstKickOutputResidual
  rw [residualL2_populationGradientStep_outputBlock_split_expanded]
  rw [← initializationPostFirstKickOutputInitialAmplitudeField_eq_synthesis target hn eta z,
    initializationPostFirstKickOutputInitialAmplitudeField_eq_strictSourceSplit]
  unfold initializationPostFirstKickTargetBiasResidual
    initializationPostFirstKickOutputBiasCorrection
    initializationPostFirstKickOutputAmplitudeCorrection
    initializationPostFirstKickStrictComplementFieldError
  abel

/-- The total canonical ridge quadratic is controlled by the exact five-part
post-kick ledger.  The displayed terms are precisely the target/bias field,
strict-high field, frozen complementary field, map-comparison error, and two
update corrections.  This contains no component bound or probability claim. -/
theorem initializationPostFirstKickOutputResidual_quadratic_le_referenceComplementLedger
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (R : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure)
    (hself : IsSelfAdjoint R) (hpositive : ∀ u, 0 ≤ inner ℝ (R u) u)
    (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    inner ℝ (R (initializationPostFirstKickOutputResidual target eta z))
        (initializationPostFirstKickOutputResidual target eta z) ≤
      8 * inner ℝ (R (initializationPostFirstKickTargetBiasResidual target z))
          (initializationPostFirstKickTargetBiasResidual target z) +
        8 * inner ℝ (R (initializationPostFirstKickOutputStrictHighField target (M := M)
          eta tau z)) (initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z) +
        8 * inner ℝ (R (initializationPostFirstKickStrictReferenceComplementField condition z))
          (initializationPostFirstKickStrictReferenceComplementField condition z) +
        8 * inner ℝ (R (initializationPostFirstKickStrictComplementFieldError condition z))
          (initializationPostFirstKickStrictComplementFieldError condition z) +
        4 * inner ℝ (R (initializationPostFirstKickOutputBiasCorrection target eta z))
          (initializationPostFirstKickOutputBiasCorrection target eta z) +
        4 * inner ℝ (R (initializationPostFirstKickOutputAmplitudeCorrection target eta z))
          (initializationPostFirstKickOutputAmplitudeCorrection target eta z) := by
  let a := initializationPostFirstKickTargetBiasResidual target z
  let b := initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z
  let c := initializationPostFirstKickStrictReferenceComplementField condition z
  let d := initializationPostFirstKickStrictComplementFieldError condition z
  let e := initializationPostFirstKickOutputBiasCorrection target eta z
  let f := initializationPostFirstKickOutputAmplitudeCorrection target eta z
  have hab := resolvent_quadratic_add_le R hself hpositive a b
  have hcd := resolvent_quadratic_add_le R hself hpositive c d
  have hef := resolvent_quadratic_add_le R hself hpositive e f
  have habcd := resolvent_quadratic_add_le R hself hpositive (a + b) (c + d)
  have htotal := resolvent_quadratic_add_le R hself hpositive
    ((a + b) + (c + d)) (-(e + f))
  have hneg : inner ℝ (R (-(e + f))) (-(e + f)) = inner ℝ (R (e + f)) (e + f) := by
    simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [hneg] at htotal
  have hsplit : initializationPostFirstKickOutputResidual target eta z =
      ((a + b) + (c + d)) + (-(e + f)) := by
    rw [initializationPostFirstKickOutputResidual_eq_referenceComplementSplit condition hn z]
    dsimp only [a, b, c, d, e, f]
    abel
  rw [hsplit]
  linarith

/-- The literal post-kick residual has the manuscript's target, strict-high,
strict-complement, bias-correction, and amplitude-correction decomposition.
This is an algebraic reassembly only; the frozen-reference comparison and the
three quantitative component bounds remain separate analytic obligations. -/
theorem initializationPostFirstKickOutputResidual_eq_strictSourceSplit
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (eta tau : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    initializationPostFirstKickOutputResidual target eta z =
      initializationPostFirstKickTargetBiasResidual target z +
        initializationPostFirstKickOutputStrictHighField target (M := M) eta tau z +
          initializationPostFirstKickOutputStrictComplementField target (M := M) eta tau z -
            initializationPostFirstKickOutputBiasCorrection target eta z -
              initializationPostFirstKickOutputAmplitudeCorrection target eta z := by
  unfold initializationPostFirstKickOutputResidual
  rw [residualL2_populationGradientStep_outputBlock_split_expanded]
  rw [← initializationPostFirstKickOutputInitialAmplitudeField_eq_synthesis target hn eta z,
    initializationPostFirstKickOutputInitialAmplitudeField_eq_strictSourceSplit]
  unfold initializationPostFirstKickTargetBiasResidual
    initializationPostFirstKickOutputBiasCorrection
    initializationPostFirstKickOutputAmplitudeCorrection
  abel

end

end MMNNTrain
