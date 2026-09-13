import MMNNTrain.InitializationShiftedLegendrePolynomialL2Span
import MMNNTrain.InitializationShiftedLegendreL2Projection
import MMNNTrain.InitializationAmplitudeCompressionApproximation

/-!
The scalar best-approximation consequence of the polynomial-to-`L²` span
bridge.  An analytic degree-bounded polynomial estimate can use this theorem
directly to control the actual shifted-Legendre projection error.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The scalar shifted-Legendre `L²` star projection is no farther from an
affine polynomial field than any degree-`≤ M` polynomial candidate. -/
theorem norm_sub_shiftedLegendreL2StarProjection_le_sourcePolynomialTestL2
    {M : ℕ} (f : Lp ℝ 2 normalizedIntervalMeasure) (p : Polynomial ℝ)
    [ (shiftedLegendreL2Subspace M).HasOrthogonalProjection]
    (hp : p ∈ Polynomial.degreeLE ℝ M) :
    ‖f - (shiftedLegendreL2Subspace M).starProjection f‖ ≤
      ‖f - sourcePolynomialTestL2 p‖ := by
  exact norm_sub_starProjection_le (shiftedLegendreL2Subspace M) f
    ⟨sourcePolynomialTestL2 p,
      sourcePolynomialTestL2_mem_shiftedLegendreL2Subspace_of_mem_degreeLE hp⟩

end

end MMNNTrain
