import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickLower
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianCovarianceLocalization

/-!
# Shell localization from the literal post-kick chord event

The uniform compactified-chord event already constructed from the exact first
kick is precisely the quadratic source-distance lower bound needed by the
population Gaussian kernel.  This file records that identification and removes
the free chord hypothesis from the off-diagonal localization estimate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A lower compactified-chord energy bound gives the corresponding quadratic
lower bound for the literal post-kick hidden-curve chord. -/
theorem postKickHiddenCurveChordSq_lower_of_mem_compactifiedChordUniformEnergyLowerEvent
    {n r : ℕ} {target : RealTrigPolynomial} {expansion lower : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    lower * (x - y) ^ 2 ≤
      postKickHiddenCurveChordSq r
        (hiddenCurve (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion))) x y := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
    exact postKickHiddenCurveChordSq_nonneg _ _ _ _
  · let k : CompactifiedChordEndpoint := ⟨(x, y), hx, hy⟩
    have hlower : lower ≤
        ∑ i, (hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) x y i) ^ 2 := by
      simpa only [k] using hz k
    unfold postKickHiddenCurveChordSq hiddenCurve
    calc
      lower * (x - y) ^ 2 ≤
          (∑ i, (hiddenCurveCompactifiedDividedDifference (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              (etaKick n r expansion)) x y i) ^ 2) * (x - y) ^ 2 :=
        mul_le_mul_of_nonneg_right hlower (sq_nonneg _)
      _ = ∑ i, (hiddenCoordinate (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              (etaKick n r expansion)) i x -
          hiddenCoordinate (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
              (etaKick n r expansion)) i y) ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        unfold hiddenCurveCompactifiedDividedDifference
          hiddenCoordinateCompactifiedDividedDifference
        rw [ite_eq_right hxy]
        field_simp [sub_ne_zero.mpr hxy]

/-- The literal post-kick population kernel inherits pointwise Gaussian
source-distance decay directly from membership in the uniform chord event. -/
theorem postKickPopulationGaussianCovarianceKernel_le_of_mem_uniformChordLower
    {n r : ℕ} (hr : r ≠ 0) {target : RealTrigPolynomial} {expansion lower : ℝ}
    (hlower : 0 ≤ lower) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    postKickPopulationGaussianCovarianceKernel r
        (hiddenCurve (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion))) x y ≤
      Real.exp (-(lower * (x - y) ^ 2 / (6 * (r : ℝ)))) / 2 := by
  apply postKickPopulationGaussianCovarianceKernel_le_of_chordSq_lower
    hr _ hlower x y
  exact postKickHiddenCurveChordSq_lower_of_mem_compactifiedChordUniformEnergyLowerEvent
    hz hx hy

/-- Uniform off-diagonal decay on the physical source interval, with no free
chord premise left in the statement. -/
theorem postKickPopulationGaussianCovarianceKernel_le_offDiagonal_of_mem_uniformChordLower
    {n r : ℕ} (hr : r ≠ 0) {target : RealTrigPolynomial} {expansion lower b : ℝ}
    (hlower : 0 ≤ lower) (hb : 0 ≤ b)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hfar : y ∈ postKickPopulationOffDiagonalSet x b) :
    postKickPopulationGaussianCovarianceKernel r
        (hiddenCurve (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion))) x y ≤
      Real.exp (-(lower * b ^ 2 / (6 * (r : ℝ)))) / 2 := by
  apply postKickPopulationGaussianCovarianceKernel_le_offDiagonal
    hr _ hlower hb x y _ hfar
  exact postKickHiddenCurveChordSq_lower_of_mem_compactifiedChordUniformEnergyLowerEvent
    hz hx hy

end

end MMNNTrain
