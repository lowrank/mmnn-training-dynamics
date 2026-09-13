import MMNNTrain.InitializationOuterResponseTaylor
import MMNNTrain.InitializationShiftedLegendrePolynomialApproximation

/-!
Componentwise shifted-Legendre projection bounds for both concrete source
column families.  The existing projection-minimum theorem is used directly;
no second orthogonal-projection argument is introduced.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The actual shifted-Legendre projection of an outer sine feature is no
farther than its explicit Taylor candidate. -/
theorem norm_sub_outerFeature_shiftedLegendreL2StarProjection_le {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (M : ℕ) [ (shiftedLegendreL2Subspace M).HasOrthogonalProjection] :
    ‖(outerFeature_memLpTwo fixed trainable k).toLp (outerFeature fixed trainable k) -
        (shiftedLegendreL2Subspace M).starProjection
          ((outerFeature_memLpTwo fixed trainable k).toLp (outerFeature fixed trainable k))‖ ≤
      outerFeatureDerivativeEnvelope fixed trainable k (M + 1) / M.factorial := by
  refine (norm_sub_shiftedLegendreL2StarProjection_le_sourcePolynomialTestL2
    ((outerFeature_memLpTwo fixed trainable k).toLp (outerFeature fixed trainable k))
    (sourceTaylorPolynomial (outerFeature fixed trainable k) M)
    (sourceTaylorPolynomial_mem_degreeLE (outerFeature fixed trainable k) M)).trans ?_
  exact norm_sub_outerFeature_sourceTaylorPolynomialTestL2_le fixed trainable k M

/-- The actual shifted-Legendre projection of a cosine--outer-weight response
column is no farther than its explicit Taylor candidate. -/
theorem norm_sub_outerWeightCosineFeature_shiftedLegendreL2StarProjection_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) (M : ℕ)
    [ (shiftedLegendreL2Subspace M).HasOrthogonalProjection] :
    ‖(outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
        (outerWeightCosineFeature fixed trainable k i) -
        (shiftedLegendreL2Subspace M).starProjection
          ((outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
            (outerWeightCosineFeature fixed trainable k i))‖ ≤
      outerWeightCosineDerivativeEnvelope fixed trainable k i (M + 1) / M.factorial := by
  refine (norm_sub_shiftedLegendreL2StarProjection_le_sourcePolynomialTestL2
    ((outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
      (outerWeightCosineFeature fixed trainable k i))
    (sourceTaylorPolynomial (outerWeightCosineFeature fixed trainable k i) M)
    (sourceTaylorPolynomial_mem_degreeLE (outerWeightCosineFeature fixed trainable k i) M)).trans ?_
  exact norm_sub_outerWeightCosineFeature_sourceTaylorPolynomialTestL2_le fixed trainable k i M

end

end MMNNTrain
