import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitDiagonalSectionNonzero

/-!
The unified compactified limiting sine-feature section.

It is the divided difference off the diagonal and its derivative-valued limit on the
diagonal.  This module records the algebraic nonvanishing needed before applying the
analytic zero-set theorem.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The limiting compactified chord section: quotient off the diagonal and derivative
section on it. -/
def uniformSineFeatureLimitCompactifiedChordSection (x y z : ℝ) : ℝ :=
  if x = y then uniformSineFeatureLimitDiagonalChordSection x z
  else (uniformSineFeatureInner x z - uniformSineFeatureInner y z) / (x - y)

/-- On the diagonal, the compactified section is the limiting derivative section. -/
theorem uniformSineFeatureLimitCompactifiedChordSection_self (x z : ℝ) :
    uniformSineFeatureLimitCompactifiedChordSection x x z =
      uniformSineFeatureLimitDiagonalChordSection x z := by
  simp [uniformSineFeatureLimitCompactifiedChordSection]

/-- Off the diagonal, the compactified section is the ordinary divided difference. -/
theorem uniformSineFeatureLimitCompactifiedChordSection_of_ne
    {x y : ℝ} (hxy : x ≠ y) (z : ℝ) :
    uniformSineFeatureLimitCompactifiedChordSection x y z =
      (uniformSineFeatureInner x z - uniformSineFeatureInner y z) / (x - y) := by
  simp [uniformSineFeatureLimitCompactifiedChordSection, hxy]

/-- Every compactified limiting chord section with endpoints in the source interval is
nonzero, including the derivative-valued diagonal. -/
theorem uniformSineFeatureLimitCompactifiedChordSection_ne_zero
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    uniformSineFeatureLimitCompactifiedChordSection x y ≠ 0 := by
  by_cases hxy : x = y
  · subst y
    intro hzero
    apply uniformSineFeatureLimitDiagonalChordSection_ne_zero hx
    funext z
    have hz := congrFun hzero z
    simpa only [uniformSineFeatureLimitCompactifiedChordSection_self] using hz
  · intro hzero
    have hnumerator : uniformSineFeatureLimitChordDifferenceSection x y = 0 := by
      funext z
      have hz := congrFun hzero z
      rw [uniformSineFeatureLimitCompactifiedChordSection_of_ne hxy] at hz
      change (uniformSineFeatureInner x z - uniformSineFeatureInner y z) / (x - y) = 0 at hz
      exact (div_eq_zero_iff.mp hz).resolve_right (sub_ne_zero.mpr hxy)
    exact (uniformSineFeatureLimitChordDifferenceSection_ne_zero hx hy hxy) hnumerator

end

end MMNNTrain
