import MMNNTrain.Initialization.SourceOutput.InitializationUnitIntervalMesh

/-!
An explicit finite endpoint grid for compactified inner-kernel chords.

The source measure in the MMNN model is supported on `[-1, 1]`.  Affinely
transporting the existing unit-interval grid gives a concrete endpoint cover;
the Cartesian square is the finite net needed for residual-weighted chord
sections.  The integration variable remains inside those `L²` sections and is
not discretized here.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The equally spaced source grid `{-1, -1 + 2/N, ..., 1}`. -/
def compactifiedChordSourceGrid (N : ℕ) : Finset ℝ :=
  (unitIntervalMesh N).image fun q ↦ 2 * q - 1

/-- The Cartesian endpoint grid for compactified chords. -/
def compactifiedChordEndpointGrid (N : ℕ) : Finset (ℝ × ℝ) :=
  compactifiedChordSourceGrid N ×ˢ compactifiedChordSourceGrid N

/-- Every positive-resolution source-grid node belongs to the actual source interval. -/
theorem mem_Icc_of_mem_compactifiedChordSourceGrid {N : ℕ} (hN : 0 < N)
    {q : ℝ} (hq : q ∈ compactifiedChordSourceGrid N) : q ∈ Icc (-1 : ℝ) 1 := by
  rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
  have huIcc := mem_Icc_of_mem_unitIntervalMesh hN hu
  rcases huIcc with ⟨hu0, hu1⟩
  constructor <;> linarith

/-- The affine source grid has exactly `N + 1` nodes at positive resolution. -/
theorem card_compactifiedChordSourceGrid {N : ℕ} (hN : 0 < N) :
    (compactifiedChordSourceGrid N).card = N + 1 := by
  have hinj : Function.Injective (fun q : ℝ ↦ 2 * q - 1) := by
    intro a b hab
    linarith
  rw [compactifiedChordSourceGrid, Finset.card_image_of_injective _ hinj,
    card_unitIntervalMesh hN]

/-- The Cartesian endpoint grid has exactly `(N + 1)^2` nodes. -/
theorem card_compactifiedChordEndpointGrid {N : ℕ} (hN : 0 < N) :
    (compactifiedChordEndpointGrid N).card = (N + 1) ^ 2 := by
  rw [compactifiedChordEndpointGrid, Finset.card_product,
    card_compactifiedChordSourceGrid hN, pow_two]

/-- The source grid covers `[-1, 1]` at the explicit radius `2 / N`. -/
theorem compactifiedChordSourceGrid_covers {N : ℕ} (hN : 0 < N) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∃ q ∈ compactifiedChordSourceGrid N,
      q ∈ Icc (-1 : ℝ) 1 ∧ |x - q| ≤ 2 / N := by
  intro x hx
  rcases hx with ⟨hxLower, hxUpper⟩
  have hxUnit : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith
  obtain ⟨u, hu, huIcc, huBound⟩ := unitIntervalMesh_covers hN ((x + 1) / 2) hxUnit
  rcases huIcc with ⟨hu0, hu1⟩
  refine ⟨2 * u - 1, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_, ?_⟩
  · constructor <;> linarith
  · calc
      |x - (2 * u - 1)| = 2 * |(x + 1) / 2 - u| := by
        rw [show x - (2 * u - 1) = 2 * ((x + 1) / 2 - u) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (1 / N) := by gcongr
      _ = 2 / N := by ring

/-- The Cartesian endpoint grid covers all compactified chord endpoints in
the `ℓ¹` metric at radius `4 / N`. -/
theorem compactifiedChordEndpointGrid_covers {N : ℕ} (hN : 0 < N) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∃ q ∈ compactifiedChordEndpointGrid N,
        q.1 ∈ Icc (-1 : ℝ) 1 ∧ q.2 ∈ Icc (-1 : ℝ) 1 ∧
          |x - q.1| + |y - q.2| ≤ 4 / N := by
  intro x hx y hy
  obtain ⟨qx, hqx, hqxIcc, hqxBound⟩ := compactifiedChordSourceGrid_covers hN x hx
  obtain ⟨qy, hqy, hqyIcc, hqyBound⟩ := compactifiedChordSourceGrid_covers hN y hy
  refine ⟨(qx, qy), Finset.mem_product.mpr ⟨hqx, hqy⟩, hqxIcc, hqyIcc, ?_⟩
  calc
    |x - qx| + |y - qy| ≤ 2 / N + 2 / N := add_le_add hqxBound hqyBound
    _ = 4 / N := by ring

end

end MMNNTrain
