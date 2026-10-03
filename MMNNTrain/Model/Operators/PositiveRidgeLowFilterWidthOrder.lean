import MMNNTrain.Model.Operators.PositiveRidgeActualMovingPL
import MMNNTrain.Model.Operators.PositiveRidgeFiniteRankBridge
import MMNNTrain.Model.Operators.OuterCovariancePL
import MMNNTrain.Scaffold.OperatorTheory.Ridge.RealHilbertRidgeOrder
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickStrictReferenceRidgeTransfer
import MMNNTrain.Model.Target.TargetParametrixResolventTransfer
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickAnalyticCurveNetSafeParametrixRidge

/-!
# Output ridge to the full actual tangent low filter

The full tangent operator contains the output-amplitude covariance as a
positive block.  Inverse order and the exact width scaling therefore pass an
output-covariance ridge quadratic bound to the rational low filter used by
the actual moving-kernel PL theorem.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Scaling both a positive operator and its ridge leaves the rational low
filter unchanged. -/
theorem positiveRidgeLowFilter_widthScale
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hpositive : ∀ f : E, 0 ≤ inner ℝ (K f) f)
    (c : ℝ) (hc : 0 < c) {mu : ℝ} (hmu : 0 < mu) (f : E) :
    positiveRidgeLowFilter (c • K)
        (fun v ↦ by simpa only [smul_apply, real_inner_smul_left] using
          mul_nonneg hc.le (hpositive v))
        (mul_pos hc hmu) f =
      positiveRidgeLowFilter K hpositive hmu f := by
  let R := positiveRidgeResolvent K hpositive hmu
  let Rscaled := positiveRidgeResolvent (c • K)
    (fun v ↦ by simpa only [smul_apply, real_inner_smul_left] using
      mul_nonneg hc.le (hpositive v)) (mul_pos hc hmu)
  have hscaled := positiveRidgeResolvent_apply (c • K)
    (fun v ↦ by simpa only [smul_apply, real_inner_smul_left] using
      mul_nonneg hc.le (hpositive v)) (mul_pos hc hmu) f
  have hshift : positiveRidgeShift K mu (c • Rscaled f) = f := by
    change K (c • Rscaled f) + mu • (c • Rscaled f) = f
    simpa only [smul_apply, map_smul, smul_smul, mul_comm, mul_left_comm,
      mul_assoc] using hscaled
  have hleft : R * positiveRidgeShift K mu = 1 := by
    change (positiveRidgeShift_isUnit K hpositive hmu).unit.inv *
      positiveRidgeShift K mu = 1
    simpa only [← Units.inv_eq_val_inv] using
      (positiveRidgeShift_isUnit K hpositive hmu).val_inv_mul
  have hscale : c • Rscaled f = R f := by
    have h := congrArg (fun T : E →L[ℝ] E ↦ T (c • Rscaled f)) hleft
    simpa only [mul_apply_eq_comp, one_apply_eq_self, hshift] using h.symm
  rw [positiveRidgeLowFilter_apply, positiveRidgeLowFilter_apply]
  change (c * mu) • Rscaled f = mu • R f
  rw [← hscale, smul_smul]
  congr 1
  ring

/-- The quadratic form of the positive resolvent is antitone in the positive
operator order.  This is the resolvent-order input for transferring the
smooth spectral cutoff estimate from the normalized tangent operator to a
smaller output-covariance reference. -/
theorem positiveRidgeResolvent_quadratic_antitone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Ksmall Klarge : E →L[ℝ] E)
    (hself : IsSelfAdjoint Ksmall)
    (hsmall : ∀ f : E, 0 ≤ inner ℝ (Ksmall f) f)
    (hlarge : ∀ f : E, 0 ≤ inner ℝ (Klarge f) f)
    (horder : ∀ f : E, inner ℝ (Ksmall f) f ≤ inner ℝ (Klarge f) f)
    {mu : ℝ} (hmu : 0 < mu) (f : E) :
    inner ℝ (positiveRidgeResolvent Klarge hlarge hmu f) f ≤
      inner ℝ (positiveRidgeResolvent Ksmall hsmall hmu f) f := by
  have hshiftSelf : IsSelfAdjoint (positiveRidgeShift Ksmall mu) := by
    rw [positiveRidgeShift, ContinuousLinearMap.isSelfAdjoint_iff']
    simp only [map_add, map_smul, hself.adjoint_eq,
      ContinuousLinearMap.adjoint_id]
  have hshiftPositive (K : E →L[ℝ] E)
      (hK : ∀ f : E, 0 ≤ inner ℝ (K f) f) (u : E) :
      0 ≤ inner ℝ (positiveRidgeShift K mu u) u := by
    rw [positiveRidgeShift, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact add_nonneg (hK u) (mul_nonneg hmu.le (sq_nonneg _))
  have hshiftOrder (u : E) :
      inner ℝ (positiveRidgeShift Ksmall mu u) u ≤
        inner ℝ (positiveRidgeShift Klarge mu u) u := by
    simp only [positiveRidgeShift, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left]
    exact add_le_add (horder u) (le_refl _)
  exact inner_rightInverse_le_of_quadratic_order
    (positiveRidgeShift Ksmall mu) (positiveRidgeShift Klarge mu)
    (positiveRidgeResolvent Ksmall hsmall hmu)
    (positiveRidgeResolvent Klarge hlarge hmu)
    hshiftSelf (hshiftPositive Ksmall hsmall) hshiftOrder
    (positiveRidgeShift_mul_resolvent Ksmall hsmall hmu)
    (positiveRidgeShift_mul_resolvent Klarge hlarge hmu) f

/-- A positive-block quadratic order reverses under ridge inversion and
therefore bounds the low filter of the larger operator by the smaller
operator's ridge quadratic form. -/
theorem sq_norm_positiveRidgeLowFilter_le_orderedRidgeQuadratic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Ksmall Klarge : E →L[ℝ] E)
    (hself : IsSelfAdjoint Ksmall)
    (hsmall : ∀ f : E, 0 ≤ inner ℝ (Ksmall f) f)
    (hlarge : ∀ f : E, 0 ≤ inner ℝ (Klarge f) f)
    (horder : ∀ f : E, inner ℝ (Ksmall f) f ≤ inner ℝ (Klarge f) f)
    {mu : ℝ} (hmu : 0 < mu) (f : E) :
    ‖positiveRidgeLowFilter Klarge hlarge hmu f‖ ^ 2 ≤
      mu * inner ℝ (positiveRidgeResolvent Ksmall hsmall hmu f) f := by
  have hshiftSelf : IsSelfAdjoint (positiveRidgeShift Ksmall mu) := by
    rw [positiveRidgeShift, ContinuousLinearMap.isSelfAdjoint_iff']
    simp only [map_add, map_smul, hself.adjoint_eq,
      ContinuousLinearMap.adjoint_id]
  have hshiftPositive (u : E) :
      0 ≤ inner ℝ (positiveRidgeShift Ksmall mu u) u := by
    rw [positiveRidgeShift, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact add_nonneg (hsmall u) (mul_nonneg hmu.le (sq_nonneg _))
  have hshiftOrder (u : E) :
      inner ℝ (positiveRidgeShift Ksmall mu u) u ≤
        inner ℝ (positiveRidgeShift Klarge mu u) u := by
    simp only [positiveRidgeShift, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left]
    exact add_le_add (horder u) (le_refl _)
  have hresolvent := inner_rightInverse_le_of_quadratic_order
    (positiveRidgeShift Ksmall mu) (positiveRidgeShift Klarge mu)
    (positiveRidgeResolvent Ksmall hsmall hmu)
    (positiveRidgeResolvent Klarge hlarge hmu)
    hshiftSelf hshiftPositive hshiftOrder
    (positiveRidgeShift_mul_resolvent Ksmall hsmall hmu)
    (positiveRidgeShift_mul_resolvent Klarge hlarge hmu) f
  calc
    ‖positiveRidgeLowFilter Klarge hlarge hmu f‖ ^ 2 ≤
        mu * inner ℝ (positiveRidgeResolvent Klarge hlarge hmu f) f :=
      sq_norm_positiveRidgeLowFilter_le_resolvent_quadratic Klarge hlarge hmu f
    _ ≤ mu * inner ℝ (positiveRidgeResolvent Ksmall hsmall hmu f) f :=
      mul_le_mul_of_nonneg_left hresolvent hmu.le

/-- At any positive width and any actual trainable entry point, an
output-covariance ridge quadratic bound controls the rational low filter of
the *full unnormalized* population tangent operator at ridge `n * mu`. -/
theorem sq_norm_populationL2TangentOperator_positiveRidgeLowFilter_le_outputRidgeQuadratic
    {n r : ℕ} (fixed : FixedParameters n r)
    (entry : TrainableParameters n r) (hn : n ≠ 0)
    {mu : ℝ} (hmu : 0 < mu)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖positiveRidgeLowFilter (populationL2TangentOperator fixed entry)
        (populationL2TangentOperator_quadratic_nonneg fixed entry)
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu) f‖ ^ 2 ≤
      mu * inner ℝ
        (positiveRidgeResolvent (normalizedOutputFeatureCovariance fixed entry)
          (normalizedOutputFeatureCovariance_quadratic_nonneg fixed entry) hmu f) f := by
  have hnorm := sq_norm_positiveRidgeLowFilter_le_orderedRidgeQuadratic
    (normalizedOutputFeatureCovariance fixed entry)
    (normalizedL2TangentOperator fixed entry)
    (normalizedOutputFeatureCovariance_isSelfAdjoint fixed entry)
    (normalizedOutputFeatureCovariance_quadratic_nonneg fixed entry)
    (normalizedL2TangentOperator_quadratic_nonneg fixed entry)
    (normalizedOutputFeatureCovariance_quadratic_le_normalizedL2TangentOperator
      fixed entry) hmu f
  have hscale := positiveRidgeLowFilter_widthScale
    (normalizedL2TangentOperator fixed entry)
    (normalizedL2TangentOperator_quadratic_nonneg fixed entry)
    (n : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu f
  change positiveRidgeLowFilter (populationL2TangentOperator fixed entry)
      (populationL2TangentOperator_quadratic_nonneg fixed entry)
      (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu) f =
    positiveRidgeLowFilter (normalizedL2TangentOperator fixed entry)
      (normalizedL2TangentOperator_quadratic_nonneg fixed entry) hmu f at hscale
  rw [hscale]
  exact hnorm

/-- The literal post-kick output-covariance ridge quadratic controls the
fixed rational low filter of the full four-block actual tangent operator. -/
theorem sq_norm_postFirstKickFullActualLowFilter_le_outputRidgeQuadratic
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    {mu : ℝ} (hmu : 0 < mu)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖positiveRidgeLowFilter
        (populationL2TangentOperator (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) eta))
        (populationL2TangentOperator_quadratic_nonneg (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) eta))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu) f‖ ^ 2 ≤
      mu * inner ℝ
        (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
          target eta z mu hmu f) f := by
  let T := initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
  have h := sq_norm_populationL2TangentOperator_positiveRidgeLowFilter_le_outputRidgeQuadratic
    (decodeInitialization z).1
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1
        (decodeInitialization z).2 target.eval) eta) hn hmu f
  change _ ≤ mu * inner ℝ
    (positiveRidgeResolvent
      (initializationPostFirstKickOutputFeatureCovariance target eta z)
      (normalizedOutputFeatureCovariance_quadratic_nonneg (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) eta)) hmu f) f at h
  have hresolvent : positiveRidgeResolvent
      (initializationPostFirstKickOutputFeatureCovariance target eta z)
      (normalizedOutputFeatureCovariance_quadratic_nonneg (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) eta)) hmu =
      initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
        target eta z mu hmu := by
    simpa only [← finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
      target hn, initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent, T] using
      positiveRidgeResolvent_finiteSourceFeatureCovariance_eq_finiteRankCovarianceResolvent
        T (finiteSourceFeatureCovariance_quadratic_nonneg T) hmu
  rw [hresolvent] at h
  exact h

/-- The literal covariance reconstruction controls its positive resolvent,
shared by the rational and manuscript smooth-filter transfers. -/
theorem postFirstKickOutputRidgeQuadratic_le_of_output_reconstruction
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (f h remainder : Lp ℝ 2 normalizedIntervalMeasure)
    (hreconstruct : f = initializationPostFirstKickOutputFeatureCovariance target eta z h +
      remainder) :
    mu * inner ℝ (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
      target eta z mu hmu f) f ≤
      2 * mu * ‖h‖ * (‖f‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  let T := initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
  change mu * inner ℝ (finiteRankCovarianceResolvent T mu hmu f) f ≤ _
  apply resolvent_quadratic_le_of_parametrix_norm
    (T.comp (ContinuousLinearMap.adjoint T))
    (finiteRankCovarianceResolvent T mu hmu) hmu
    (finiteRankCovarianceResolvent_isSelfAdjoint T hmu)
    (finiteRankCovarianceResolvent_quadratic_nonneg T hmu)
    (finiteRankCovarianceResolvent_covariance_range_le T hmu) ?_ f h remainder ?_
  · intro u
    have hu := finiteRankCovarianceResolvent_quadratic_le_norm_sq T hmu u
    have hnonneg := finiteRankCovarianceResolvent_quadratic_nonneg T hmu u
    nlinarith
  · change f = finiteSourceFeatureCovariance T h + remainder
    rw [finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
      target hn]
    exact hreconstruct

#print axioms postFirstKickOutputRidgeQuadratic_le_of_output_reconstruction

/-- A reconstruction by the literal post-kick covariance directly bounds
the full actual low filter, without a strict-reference comparison premise. -/
theorem sq_norm_postFirstKickFullActualLowFilter_le_of_output_reconstruction
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (f h remainder : Lp ℝ 2 normalizedIntervalMeasure)
    (hreconstruct : f = initializationPostFirstKickOutputFeatureCovariance target eta z h +
      remainder) :
    ‖positiveRidgeLowFilter
        (populationL2TangentOperator (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) eta))
        (populationL2TangentOperator_quadratic_nonneg (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) eta))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu) f‖ ^ 2 ≤
      2 * mu * ‖h‖ * (‖f‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  exact (sq_norm_postFirstKickFullActualLowFilter_le_outputRidgeQuadratic
    target hn eta z hmu f).trans
      (postFirstKickOutputRidgeQuadratic_le_of_output_reconstruction
        target hn eta z hmu f h remainder hreconstruct)

#print axioms sq_norm_postFirstKickFullActualLowFilter_le_of_output_reconstruction

/-- The manuscript smooth cutoff is controlled by the same literal output
resolvent, with the explicit cutoff comparison factor three. -/
theorem sq_norm_postFirstKickSmoothLowFilter_le_outputRidgeQuadratic
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) eta) chi mu f‖ ^ 2 ≤
      3 * (mu * inner ℝ (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
        target eta z mu hmu f) f) := by
  let fixed := (decodeInitialization z).1
  let entry := simultaneousStep (decodeInitialization z).2
    (populationGradient fixed (decodeInitialization z).2 target.eval) eta
  let T := initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
  have horder := positiveRidgeResolvent_quadratic_antitone
    (initializationPostFirstKickOutputFeatureCovariance target eta z)
    (normalizedL2TangentOperator fixed entry)
    (normalizedOutputFeatureCovariance_isSelfAdjoint fixed entry)
    (initializationPostFirstKickOutputFeatureCovariance_quadratic_nonneg target eta z)
    (normalizedL2TangentOperator_quadratic_nonneg fixed entry)
    (normalizedOutputFeatureCovariance_quadratic_le_normalizedL2TangentOperator fixed entry)
    hmu f
  have hresolventEq : positiveRidgeResolvent
      (initializationPostFirstKickOutputFeatureCovariance target eta z)
      (initializationPostFirstKickOutputFeatureCovariance_quadratic_nonneg target eta z) hmu =
      initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu := by
    simpa only [← finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
      target hn, initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent, T] using
      positiveRidgeResolvent_finiteSourceFeatureCovariance_eq_finiteRankCovarianceResolvent
        T (finiteSourceFeatureCovariance_quadratic_nonneg T) hmu
  rw [hresolventEq] at horder
  have hsmooth := normalizedTangentSmoothSpectralLowFilter_sq_norm_le_resolvent_quadratic
    fixed entry chi hcut hmu f
  exact hsmooth.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left horder
      (by positivity : 0 ≤ 3 * mu))

/-- Approximate literal covariance reconstruction bounds the manuscript
smooth low filter; no strict-reference covariance premise is required. -/
theorem sq_norm_postFirstKickSmoothLowFilter_le_of_output_reconstruction
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (eta : ℝ)
    (z : InitializationCoordinate n r → ℝ) {mu : ℝ} (hmu : 0 < mu)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (f h remainder : Lp ℝ 2 normalizedIntervalMeasure)
    (hreconstruct : f = initializationPostFirstKickOutputFeatureCovariance target eta z h +
      remainder) :
    ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) eta) chi mu f‖ ^ 2 ≤
      3 * (2 * mu * ‖h‖ * (‖f‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2) := by
  exact (sq_norm_postFirstKickSmoothLowFilter_le_outputRidgeQuadratic
    target hn eta z hmu chi hcut f).trans
      (mul_le_mul_of_nonneg_left (postFirstKickOutputRidgeQuadratic_le_of_output_reconstruction
        target hn eta z hmu f h remainder hreconstruct) (by norm_num))

#print axioms sq_norm_postFirstKickSmoothLowFilter_le_outputRidgeQuadratic
#print axioms sq_norm_postFirstKickSmoothLowFilter_le_of_output_reconstruction

/-- The all-target safe hard-cutoff estimate at the output resolvent,
before choosing a rational or smooth full-tangent filter. -/
theorem postFirstKickOutputRidgeQuadratic_le_of_safeHardCutoffParametrix
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion : ℝ) {lower upper scale cutoff etaError mu : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) (herror : 0 ≤ etaError) (hmu : 0 < mu)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hoperator : ‖initializationPostFirstKickOutputFeatureCovariance
        target (etaKick n r expansion) z - postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ etaError)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    let B := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper
    let ε := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper + etaError * B
    mu * inner ℝ (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
      target (etaKick n r expansion) z mu hmu f) f ≤
      (2 * mu * B * (1 + ε) + 4 * ε ^ 2) * ‖f‖ ^ 2 := by
  let C := initializationPostFirstKickOutputFeatureCovariance target (etaKick n r expansion) z
  let P := postKickPopulationGaussianCovarianceOperator hr
    (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
  let Q := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffParametrixOperator
    hr target expansion hlower hupper hscale hcutoff hzLower hzUpper
  let B := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
    hr target expansion hlower hupper hscale hcutoff hzLower hzUpper
  let ε := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
    hr target expansion hlower hupper hscale hcutoff hzLower hzUpper + etaError * B
  have hB : 0 ≤ B := (target.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant_pos
    hr expansion hlower hupper hscale hcutoff hzLower hzUpper).le
  have hε : 0 ≤ ε := by
    dsimp only [ε, RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant]
    positivity
  have hbounds := target.norm_and_defect_safeHardCutoffParametrix_le_allTargets
    hr expansion hlower hupper hscale hcutoff hzLower hzUpper f hf
  change ‖Q f‖ ≤ B * ‖f‖ ∧ ‖f - P (Q f)‖ ≤
    RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper * ‖f‖ at hbounds
  let remainder := f - C (Q f)
  have hrem : ‖remainder‖ ≤ ε * ‖f‖ := by
    have haction : ‖(P - C) (Q f)‖ ≤ etaError * ‖Q f‖ := by
      apply ((P - C).le_opNorm _).trans
      exact mul_le_mul_of_nonneg_right (by simpa only [C, P, norm_sub_rev] using hoperator)
        (norm_nonneg _)
    calc
      _ ≤ ‖f - P (Q f)‖ + ‖(P - C) (Q f)‖ := by
        have hid : remainder = (f - P (Q f)) + (P - C) (Q f) := by
          dsimp only [remainder]
          simp only [sub_apply]
          module
        rw [hid]
        exact norm_add_le _ _
      _ ≤ _ := by
        have hs := add_le_add hbounds.2
          (haction.trans (mul_le_mul_of_nonneg_left hbounds.1 herror))
        dsimp only [ε]
        nlinarith [hs]
  have hreconstruct : f = C (Q f) + remainder := by dsimp only [remainder]; module
  have hfilter := postFirstKickOutputRidgeQuadratic_le_of_output_reconstruction
    target hn (etaKick n r expansion) z hmu f (Q f) remainder hreconstruct
  have hsum : ‖f‖ + ‖remainder‖ ≤ (1 + ε) * ‖f‖ := by nlinarith [hrem]
  have henergy := mul_le_mul hbounds.1 hsum (by positivity) (by positivity)
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hrem 2
  dsimp only
  nlinarith [mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ 2 * mu)]

#print axioms postFirstKickOutputRidgeQuadratic_le_of_safeHardCutoffParametrix

/-- The safe hard-cutoff reconstruction bounds the full actual low filter
for all targets. Only the literal empirical-to-population error is needed;
no strict-reference covariance or centered-energy premise is introduced. -/
theorem sq_norm_postFirstKickFullActualLowFilter_le_of_safeHardCutoffParametrix
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion : ℝ) {lower upper scale cutoff etaError mu : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) (herror : 0 ≤ etaError) (hmu : 0 < mu)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hoperator : ‖initializationPostFirstKickOutputFeatureCovariance
        target (etaKick n r expansion) z - postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ etaError)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    let B := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper
    let ε := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper + etaError * B
    ‖positiveRidgeLowFilter
        (populationL2TangentOperator (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) (etaKick n r expansion)))
        (populationL2TangentOperator_quadratic_nonneg (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) (etaKick n r expansion)))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu) f‖ ^ 2 ≤
      (2 * mu * B * (1 + ε) + 4 * ε ^ 2) * ‖f‖ ^ 2 := by
  exact (sq_norm_postFirstKickFullActualLowFilter_le_outputRidgeQuadratic
    target hn (etaKick n r expansion) z hmu f).trans
      (postFirstKickOutputRidgeQuadratic_le_of_safeHardCutoffParametrix
        target hn hr expansion hlower hupper hscale hcutoff herror hmu
        hzLower hzUpper hoperator f hf)

#print axioms sq_norm_postFirstKickFullActualLowFilter_le_of_safeHardCutoffParametrix

/-- The same safe hard-cutoff reconstruction controls the manuscript smooth
filter for every target, including its constant mode. -/
theorem sq_norm_postFirstKickSmoothLowFilter_le_of_safeHardCutoffParametrix
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion : ℝ) {lower upper scale cutoff etaError mu : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hcutoff : 0 ≤ cutoff) (herror : 0 ≤ etaError) (hmu : 0 < mu)
    {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hoperator : ‖initializationPostFirstKickOutputFeatureCovariance
        target (etaKick n r expansion) z - postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ etaError)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    let B := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper
    let ε := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
      hr target expansion hlower hupper hscale hcutoff hzLower hzUpper + etaError * B
    ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) (etaKick n r expansion)) chi mu f‖ ^ 2 ≤
      3 * ((2 * mu * B * (1 + ε) + 4 * ε ^ 2) * ‖f‖ ^ 2) := by
  exact (sq_norm_postFirstKickSmoothLowFilter_le_outputRidgeQuadratic
    target hn (etaKick n r expansion) z hmu chi hcut f).trans
      (mul_le_mul_of_nonneg_left (postFirstKickOutputRidgeQuadratic_le_of_safeHardCutoffParametrix
        target hn hr expansion hlower hupper hscale hcutoff herror hmu
        hzLower hzUpper hoperator f hf) (by norm_num))

#print axioms sq_norm_postFirstKickSmoothLowFilter_le_of_safeHardCutoffParametrix

/-- The existing strict-reference reconstruction estimate now bounds the
actual full-tangent fixed low filter, not just the output-block filter. -/
theorem InitializationPostFirstKickStrictReferenceCondition.sq_norm_fullActualLowFilter_le_of_reference_reconstruction
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2)
    (v h remainder : Lp ℝ 2 normalizedIntervalMeasure)
    (hreconstruct : v = initializationPostFirstKickStrictReferenceCovarianceAt condition z h +
      remainder) :
    ‖positiveRidgeLowFilter
        (populationL2TangentOperator (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) eta))
        (populationL2TangentOperator_quadratic_nonneg (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval) eta))
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hmu) v‖ ^ 2 ≤
      2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  exact (sq_norm_postFirstKickFullActualLowFilter_le_outputRidgeQuadratic
    target hn eta z hmu v).trans
      (condition.outputRidgeResolvent_quadratic_le_of_reference_reconstruction
        hn hz hsmall v h remainder hreconstruct)

#print axioms positiveRidgeLowFilter_widthScale
#print axioms positiveRidgeResolvent_quadratic_antitone
#print axioms sq_norm_positiveRidgeLowFilter_le_orderedRidgeQuadratic
#print axioms sq_norm_populationL2TangentOperator_positiveRidgeLowFilter_le_outputRidgeQuadratic
#print axioms sq_norm_postFirstKickFullActualLowFilter_le_outputRidgeQuadratic
#print axioms InitializationPostFirstKickStrictReferenceCondition.sq_norm_fullActualLowFilter_le_of_reference_reconstruction

end

end MMNNTrain
