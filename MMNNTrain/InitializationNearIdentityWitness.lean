import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Deterministic near-identity features for the raw five-row witness.

The compact initialization coordinate `epsilon` and a Gaussian hidden weight
`epsilon⁻¹` produce `sin (epsilon * x) / epsilon`.  On the source interval
this is uniformly close to `x`; outer sine features consequently approximate
the first two real Fourier modes.  This file contains only those elementary
deterministic estimates, not a determinant or probability conclusion.
-/

namespace MMNNTrain

noncomputable section

/-- The one-hidden-unit curve used to approximate the source identity. -/
def nearIdentityHidden (epsilon x : ℝ) : ℝ :=
  Real.sin (epsilon * x) / epsilon

/-- An outer sine feature of the near-identity hidden curve. -/
def nearIdentityOuterFeature (phase omega epsilon x : ℝ) : ℝ :=
  Real.sin (phase + omega * nearIdentityHidden epsilon x)

/-- The near-identity hidden curve is continuous for every fixed scale. -/
theorem continuous_nearIdentityHidden (epsilon : ℝ) :
    Continuous (nearIdentityHidden epsilon) := by
  unfold nearIdentityHidden
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const epsilon

/-- Every fixed near-identity outer sine feature is continuous. -/
theorem continuous_nearIdentityOuterFeature (phase omega epsilon : ℝ) :
    Continuous (nearIdentityOuterFeature phase omega epsilon) := by
  unfold nearIdentityOuterFeature
  exact Real.continuous_sin.comp
    (continuous_const.add (continuous_const.mul (continuous_nearIdentityHidden epsilon)))

/-- On `[-1, 1]`, the sine-normalized hidden curve has the explicit cubic
Taylor error. -/
theorem abs_nearIdentityHidden_sub_le {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |nearIdentityHidden epsilon x - x| ≤ epsilon ^ 2 / 6 := by
  have hepsilon_ne : epsilon ≠ 0 := ne_of_gt hepsilon
  have hxabs : |x| ≤ 1 := abs_le.mpr hx
  have hrewrite : nearIdentityHidden epsilon x - x =
      (Real.sin (epsilon * x) - epsilon * x) / epsilon := by
    unfold nearIdentityHidden
    field_simp
  rw [hrewrite, abs_div, abs_of_pos hepsilon]
  calc
    |Real.sin (epsilon * x) - epsilon * x| / epsilon =
        |epsilon * x - Real.sin (epsilon * x)| / epsilon := by rw [abs_sub_comm]
    _ ≤ (|epsilon * x| ^ 3 / 6) / epsilon :=
      div_le_div_of_nonneg_right (Real.abs_sub_sin_le (epsilon * x)) hepsilon.le
    _ = epsilon ^ 2 * |x| ^ 3 / 6 := by
      rw [abs_mul, abs_of_pos hepsilon]
      field_simp
    _ = (epsilon ^ 2 / 6) * |x| ^ 3 := by ring
    _ ≤ (epsilon ^ 2 / 6) * 1 := by
      gcongr
      exact pow_le_one₀ (abs_nonneg x) hxabs
    _ = epsilon ^ 2 / 6 := by ring

/-- A near-identity outer sine feature with zero phase approximates the
corresponding sine Fourier mode. -/
theorem abs_nearIdentityOuterFeature_sub_sin_le {omega epsilon : ℝ}
    (hepsilon : 0 < epsilon) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |nearIdentityOuterFeature 0 omega epsilon x - Real.sin (omega * x)| ≤
      |omega| * (epsilon ^ 2 / 6) := by
  unfold nearIdentityOuterFeature
  simp only [zero_add]
  calc
    |Real.sin (omega * nearIdentityHidden epsilon x) - Real.sin (omega * x)| ≤
        |omega * nearIdentityHidden epsilon x - omega * x| :=
      Real.abs_sin_sub_sin_le _ _
    _ = |omega| * |nearIdentityHidden epsilon x - x| := by
      rw [← mul_sub, abs_mul]
    _ ≤ |omega| * (epsilon ^ 2 / 6) :=
      mul_le_mul_of_nonneg_left (abs_nearIdentityHidden_sub_le hepsilon hx) (abs_nonneg omega)

/-- A near-identity outer sine feature with phase `pi / 2` approximates the
corresponding cosine Fourier mode. -/
theorem abs_nearIdentityOuterFeature_sub_cos_le {omega epsilon : ℝ}
    (hepsilon : 0 < epsilon) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |nearIdentityOuterFeature (Real.pi / 2) omega epsilon x - Real.cos (omega * x)| ≤
      |omega| * (epsilon ^ 2 / 6) := by
  unfold nearIdentityOuterFeature
  rw [show Real.pi / 2 + omega * nearIdentityHidden epsilon x =
      omega * nearIdentityHidden epsilon x + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two]
  calc
    |Real.cos (omega * nearIdentityHidden epsilon x) - Real.cos (omega * x)| ≤
        |omega * nearIdentityHidden epsilon x - omega * x| :=
      Real.abs_cos_sub_cos_le _ _
    _ = |omega| * |nearIdentityHidden epsilon x - x| := by
      rw [← mul_sub, abs_mul]
    _ ≤ |omega| * (epsilon ^ 2 / 6) :=
      mul_le_mul_of_nonneg_left (abs_nearIdentityHidden_sub_le hepsilon hx) (abs_nonneg omega)

end

end MMNNTrain
