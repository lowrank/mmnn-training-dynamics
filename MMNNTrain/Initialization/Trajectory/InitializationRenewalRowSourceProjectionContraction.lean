import MMNNTrain.Initialization.Reference.InitializationActualStrictHighMixedOperatorBridge
import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreHilbertProjection

/-!
The finite shifted-Legendre source compression is an orthogonal projection of
the full initial source map.  Its adjoint therefore differs from the full
source adjoint only by an isometric inclusion on the right.  This is the
projection-contraction step needed before transferring a renewal-kernel
`L²` bound to the mixed operator used by the actual strict-high estimate.
-/

namespace MMNNTrain

noncomputable section

local instance {r M : ℕ} : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
  finiteDimensional_shiftedLegendreL2HilbertSubspace r M

local instance {r M : ℕ} : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
  FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)

/-- Projecting the source field to the finite shifted-Legendre subspace cannot
increase the mixed output/source operator norm. -/
theorem norm_comp_sourceShiftedLegendreCompression_adjoint_le_fullSource_adjoint
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] F) :
    ‖T.comp (sourceShiftedLegendreL2HilbertEuclideanCompression e M).adjoint‖ ≤
      ‖T.comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).adjoint‖ := by
  let E := shiftedLegendreL2HilbertSubspace r M
  let Q := shiftedLegendreL2HilbertProjection r M
  let U := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
  let S := sourceShiftedLegendreL2HilbertEuclideanCompression e M
  have hS : S = Q.comp U := by
    apply ContinuousLinearMap.ext
    intro x
    exact sourceShiftedLegendreL2HilbertEuclideanCompression_apply e M x
  have hQadjoint : Q.adjoint = E.subtypeL := by
    change (E.orthogonalProjectionOnto).adjoint = E.subtypeL
    exact Submodule.adjoint_orthogonalProjectionOnto E
  have hSadjoin : S.adjoint = U.adjoint.comp E.subtypeL := by
    rw [hS, ContinuousLinearMap.adjoint_comp, hQadjoint]
  have hcompose : T.comp S.adjoint = (T.comp U.adjoint).comp E.subtypeL := by
    rw [hSadjoin, ContinuousLinearMap.comp_assoc]
  let A := T.comp U.adjoint
  have hcontract : ‖A.comp E.subtypeL‖ ≤ ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    simpa only [Submodule.coe_norm] using A.le_opNorm (y : InitialAmplitudeL2HilbertField r)
  calc
    ‖T.comp S.adjoint‖ = ‖A.comp E.subtypeL‖ := by
      rw [hcompose]
    _ ≤ ‖A‖ := hcontract
    _ = ‖T.comp (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e).adjoint‖ := rfl

end

end MMNNTrain
