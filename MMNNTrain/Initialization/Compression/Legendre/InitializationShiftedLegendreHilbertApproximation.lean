import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreHilbertCandidate
import MMNNTrain.Initialization.Compression.Spectral.InitializationAmplitudeCompressionApproximation

/-!
The finite Hilbert shifted-Legendre projection compared with the assembled
componentwise polynomial candidates.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The Hilbert shifted-Legendre star projection is no farther from a field
than the finite assembly of any degree-bounded polynomial candidates. -/
theorem norm_sub_shiftedLegendreL2HilbertStarProjection_le_polynomialCandidate
    {r M : ℕ} (f : InitialAmplitudeL2HilbertField r)
    (p : Option (Fin r) → Polynomial ℝ)
    [ (shiftedLegendreL2HilbertSubspace r M).HasOrthogonalProjection]
    (hp : ∀ q, p q ∈ Polynomial.degreeLE ℝ M) :
    ‖f - (shiftedLegendreL2HilbertSubspace r M).starProjection f‖ ≤
      ‖f - ∑ q, shiftedLegendreHilbertSingleLinearMap q
        (sourcePolynomialTestL2 (p q))‖ := by
  exact norm_sub_starProjection_le (shiftedLegendreL2HilbertSubspace r M) f
    ⟨_, sum_shiftedLegendreHilbertSingleLinearMap_sourcePolynomialTestL2_mem p hp⟩

end

end MMNNTrain
