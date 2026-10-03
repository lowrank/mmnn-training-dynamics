import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeStandardization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The source's singular-value decomposition uses the Euclidean structure on
`ℝⁿ`.  Lean's raw function type `Fin n → ℝ` instead has its product norm, so
this file transfers the standardized amplitude coordinate and source maps to
Mathlib's `EuclideanSpace ℝ (Fin n)` before spectral arguments begin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The Euclidean realization of the source amplitude space `ℝⁿ`. -/
abbrev InitialAmplitudeEuclideanSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The standardized initialized amplitude vector, viewed in the source's
Euclidean Hilbert domain. -/
def initializationStandardizedOutputAmplitudeEuclideanVector (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) : InitialAmplitudeEuclideanSpace n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (initializationStandardizedOutputAmplitudeVector n r z)

/-- The Euclidean standardized vector is jointly Gaussian. -/
theorem initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw
    (n r : ℕ) :
    HasGaussianLaw (initializationStandardizedOutputAmplitudeEuclideanVector n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_standardizedOutputAmplitudeVector_hasGaussianLaw n r).map_fun
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap

/-- The source field operator with Euclidean amplitude domain. -/
noncomputable def sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeL2HilbertField r :=
  (sourceInitialAmplitudeL2HilbertContinuousLinearMap e).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

/-- The Euclidean source field uses exactly the same coordinate function as
the source map on `Fin n → ℝ`. -/
theorem sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ =
      sourceInitialAmplitudeL2HilbertContinuousLinearMap e
        (EuclideanSpace.equiv (Fin n) ℝ ξ) := rfl

/-- Standardizing a physical amplitude, transferring it into Euclidean space,
and applying the source field recovers the physical Hilbert field. -/
theorem sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_standardized_apply
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (a : Fin n → ℝ) :
    sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a)) =
      initialAmplitudeL2HilbertContinuousLinearMap e a := by
  change sourceInitialAmplitudeL2HilbertContinuousLinearMap e
    ((EuclideanSpace.equiv (Fin n) ℝ)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) =
    initialAmplitudeL2HilbertContinuousLinearMap e a
  rw [(EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply]
  exact sourceInitialAmplitudeL2HilbertContinuousLinearMap_standardized_apply hn e a

/-- The source's finite Legendre compression with its correct Euclidean
domain.  This is the map to which the manuscript's SVD must be applied. -/
noncomputable def sourceShiftedLegendreL2HilbertEuclideanCompression {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] shiftedLegendreL2HilbertSubspace r M :=
  (sourceShiftedLegendreL2HilbertCompression e M).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

/-- The Euclidean compression remains the Hilbert projection of the
Euclidean source field. -/
theorem sourceShiftedLegendreL2HilbertEuclideanCompression_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    sourceShiftedLegendreL2HilbertEuclideanCompression e M ξ =
      shiftedLegendreL2HilbertProjection r M
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ) := by
  simpa [sourceShiftedLegendreL2HilbertEuclideanCompression,
    sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap] using
    sourceShiftedLegendreL2HilbertCompression_apply e M
      (EuclideanSpace.equiv (Fin n) ℝ ξ)

/-- The correct Euclidean-domain source compression has the manuscript's
finite rank bound. -/
theorem finrank_range_sourceShiftedLegendreL2HilbertEuclideanCompression
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (LinearMap.range
          (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap) ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  calc
    Module.finrank ℝ
        (LinearMap.range
          (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap) ≤
      Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M) :=
        Submodule.finrank_le _
    _ ≤ (r + 1) * (M + 1) := finrank_shiftedLegendreL2HilbertSubspace_le r M

end

end MMNNTrain
