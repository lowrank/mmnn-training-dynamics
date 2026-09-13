import MMNNTrain.OperatorQuadraticNearbyVector

/-!
Extension of a positive quadratic lower form from a finite unit net.

The proof reuses the existing nearby-vector bound.  It only records the
deterministic cover-to-sphere step and makes no claim that a suitable finite
net, operator norm, or net margin has been constructed.
-/

namespace MMNNTrain

noncomputable section

/-- A positive self-adjoint operator of norm at most `L` which is bounded
below on a finite unit net has the corresponding unit-sphere lower form, with
loss `2 * L * delta`. -/
theorem quadratic_lower_of_unit_finite_net_of_norm_le
    {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (C : E →L[ℝ] E) (hself : IsSelfAdjoint C)
    (hpositive : ∀ u : E, 0 ≤ inner ℝ (C u) u) (L : ℝ) (hnorm : ‖C‖ ≤ L)
    (κ delta : ℝ) (net : ι → E) (hunit : ∀ i, ‖net i‖ = 1)
    (hlower : ∀ i, κ ≤ inner ℝ (C (net i)) (net i))
    (hcover : ∀ f : E, ‖f‖ = 1 → ∃ i, ‖f - net i‖ ≤ delta) :
    ∀ f : E, ‖f‖ = 1 → κ - 2 * L * delta ≤ inner ℝ (C f) f := by
  intro f hf
  obtain ⟨i, hi⟩ := hcover f hf
  have hL : 0 ≤ L := (norm_nonneg _).trans hnorm
  have hnetlower : κ * ‖net i‖ ^ 2 ≤ inner ℝ (C (net i)) (net i) := by
    simpa [hunit i] using hlower i
  have hnearby :=
    quadratic_lower_of_nearby_vector_of_norm_le C hself hpositive L hnorm κ f (net i) hnetlower
  rw [hunit i] at hnearby
  norm_num at hnearby
  have hloss : 2 * L * ‖f - net i‖ ≤ 2 * L * delta :=
    mul_le_mul_of_nonneg_left hi (by positivity)
  linarith

/-- A positive self-adjoint contraction which is bounded below on a finite
unit net has the same lower form on the whole unit sphere, with loss `2δ`. -/
theorem quadratic_lower_of_unit_finite_net
    {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (C : E →L[ℝ] E) (hself : IsSelfAdjoint C)
    (hpositive : ∀ u : E, 0 ≤ inner ℝ (C u) u) (hnorm : ‖C‖ ≤ 1)
    (κ δ : ℝ) (net : ι → E) (hunit : ∀ i, ‖net i‖ = 1)
    (hlower : ∀ i, κ ≤ inner ℝ (C (net i)) (net i))
    (hcover : ∀ f : E, ‖f‖ = 1 → ∃ i, ‖f - net i‖ ≤ δ) :
    ∀ f : E, ‖f‖ = 1 → κ - 2 * δ ≤ inner ℝ (C f) f := by
  simpa using quadratic_lower_of_unit_finite_net_of_norm_le C hself hpositive 1 hnorm κ δ net
    hunit hlower hcover

end

end MMNNTrain
