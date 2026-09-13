import MMNNTrain.InitializationAmplitudeEuclideanDomain
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
Mathlib's finite-dimensional singular-value API applied to the source-normalized
Legendre compression with its Euclidean `ℝⁿ` domain.  This records the exact
finite spectral data needed for later threshold projectors, without claiming
those projectors or their conditional Gaussian consequences.
-/

namespace MMNNTrain

noncomputable section

/-- The ordered singular values of the Euclidean source compression `S₀`.
Mathlib represents them as an infinite finitely-supported sequence. -/
noncomputable def sourceShiftedLegendreL2HilbertEuclideanSingularValues {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) : ℕ →₀ ℝ := by
  letI : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact (sourceShiftedLegendreL2HilbertEuclideanCompression e M).toLinearMap.singularValues

/-- At most `(r + 1)(M + 1)` singular values of the source compression are
nonzero. -/
theorem card_support_sourceShiftedLegendreL2HilbertEuclideanSingularValues_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceShiftedLegendreL2HilbertEuclideanSingularValues e M).support.card ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  rw [sourceShiftedLegendreL2HilbertEuclideanSingularValues,
    LinearMap.card_support_singularValues]
  exact finrank_range_sourceShiftedLegendreL2HilbertEuclideanCompression e M

/-- Every singular value after the finite compression count is zero. -/
theorem sourceShiftedLegendreL2HilbertEuclideanSingularValues_eq_zero_of_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M j : ℕ)
    (hj : (r + 1) * (M + 1) ≤ j) :
    sourceShiftedLegendreL2HilbertEuclideanSingularValues e M j = 0 := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  rw [sourceShiftedLegendreL2HilbertEuclideanSingularValues,
    LinearMap.singularValues_eq_zero_iff_le_finrank_range]
  exact (finrank_range_sourceShiftedLegendreL2HilbertEuclideanCompression e M).trans hj

/-- The source singular values are nonnegative. -/
theorem sourceShiftedLegendreL2HilbertEuclideanSingularValues_nonneg
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M j : ℕ) :
    0 ≤ sourceShiftedLegendreL2HilbertEuclideanSingularValues e M j := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact LinearMap.singularValues_nonneg _ _

/-- Mathlib orders the source singular values from largest to smallest. -/
theorem sourceShiftedLegendreL2HilbertEuclideanSingularValues_antitone
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Antitone (sourceShiftedLegendreL2HilbertEuclideanSingularValues e M) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact LinearMap.singularValues_antitone _

end

end MMNNTrain
