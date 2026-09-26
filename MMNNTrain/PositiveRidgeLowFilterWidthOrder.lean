import MMNNTrain.PositiveRidgeActualMovingPL
import MMNNTrain.PositiveRidgeFiniteRankBridge
import MMNNTrain.OuterCovariancePL
import MMNNTrain.RealHilbertRidgeOrder
import MMNNTrain.InitializationPostKickStrictReferenceRidgeTransfer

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
