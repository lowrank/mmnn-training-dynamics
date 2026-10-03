import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenFixedPointTail

/-!
Deterministic finite-mesh transfer for centred complex hidden coordinates.

The pointwise complex hidden tails can be unioned over a finite collection of
sites.  This file records the separate analytic implication needed to turn
such a finite event into a disk bound: an actual covering hypothesis and a
per-inner-feature complex modulus.  It contains no probability estimate and
does not manufacture a circle or disk supremum from node values alone.
-/

namespace MMNNTrain

open scoped BigOperators

noncomputable section

/-- If every complex inner feature has the displayed modulus between two
points, the centred complex hidden coordinate has the corresponding weighted
row modulus.  The random hidden bias cancels exactly. -/
theorem norm_initializationCenteredComplexHiddenCoordinate_sub_le_of_inner_modulus
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r)
    (ζ ξ : ℂ) (z : InitializationCoordinate n r → ℝ) (L : Fin n → ℝ)
    (hinner : ∀ j, ‖complexInnerFeature fixed j ζ - complexInnerFeature fixed j ξ‖ ≤
      L j * ‖ζ - ξ‖) :
    ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z -
      initializationCenteredComplexHiddenCoordinate fixed i ξ z‖ ≤
      (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * L j) * ‖ζ - ξ‖ := by
  rw [initializationCenteredComplexHiddenCoordinate_eq_sum,
    initializationCenteredComplexHiddenCoordinate_eq_sum]
  have hsum :
      (∑ j, (z (.hiddenWeight i j) : ℂ) * complexInnerFeature fixed j ζ) -
          ∑ j, (z (.hiddenWeight i j) : ℂ) * complexInnerFeature fixed j ξ =
        ∑ j, (z (.hiddenWeight i j) : ℂ) *
          (complexInnerFeature fixed j ζ - complexInnerFeature fixed j ξ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  calc
    ‖∑ j, (z (.hiddenWeight i j) : ℂ) *
        (complexInnerFeature fixed j ζ - complexInnerFeature fixed j ξ)‖ ≤
        ∑ j, ‖(z (.hiddenWeight i j) : ℂ) *
          (complexInnerFeature fixed j ζ - complexInnerFeature fixed j ξ)‖ :=
      norm_sum_le _ _
    _ = ∑ j, |z (.hiddenWeight i j)| *
        ‖complexInnerFeature fixed j ζ - complexInnerFeature fixed j ξ‖ := by
      simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j, |z (.hiddenWeight i j)| * (L j * ‖ζ - ξ‖) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hinner j) (abs_nonneg _)
    _ = (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * L j) * ‖ζ - ξ‖ := by
      calc
        ∑ j, |z (.hiddenWeight i j)| * (L j * ‖ζ - ξ‖) =
            ∑ j, (|z (.hiddenWeight i j)| * L j) * ‖ζ - ξ‖ := by
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * L j) * ‖ζ - ξ‖ := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro j _
              rw [decodeInitialization_hiddenWeight]

/-- A finite complex mesh, a proved per-inner-feature modulus, and an
explicit row-modulus bound control a centred complex hidden coordinate on the
covered disk.  The covering hypothesis is literal: it is the only step here
that permits finite site values to control all disk points. -/
theorem norm_initializationCenteredComplexHiddenCoordinate_le_of_finite_mesh
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r)
    (center : ℂ) (R : ℝ) (sites : Finset ℂ) (nodeBound modulusBound δ : ℝ)
    {z : InitializationCoordinate n r → ℝ} (L : Fin n → ℝ)
    (hL : ∀ j, 0 ≤ L j) (hδ : 0 ≤ δ)
    (hmesh : ∀ ζ : ℂ, ‖ζ - center‖ ≤ R → ∃ ξ ∈ sites, ‖ζ - ξ‖ ≤ δ)
    (hnode : ∀ ξ ∈ sites,
      ‖initializationCenteredComplexHiddenCoordinate fixed i ξ z‖ ≤ nodeBound)
    (hinner : ∀ ζ ξ : ℂ, ∀ j,
      ‖complexInnerFeature fixed j ζ - complexInnerFeature fixed j ξ‖ ≤
        L j * ‖ζ - ξ‖)
    (hrow : ∑ j, |(decodeInitialization z).2.hiddenWeight i j| * L j ≤ modulusBound)
    {ζ : ℂ} (hζ : ‖ζ - center‖ ≤ R) :
    ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖ ≤
      nodeBound + modulusBound * δ := by
  obtain ⟨ξ, hξsites, hξdist⟩ := hmesh ζ hζ
  have hrow_nonneg : 0 ≤ ∑ j, |(decodeInitialization z).2.hiddenWeight i j| * L j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hL j)
  have hmodulus :=
    norm_initializationCenteredComplexHiddenCoordinate_sub_le_of_inner_modulus
      fixed i ζ ξ z L (hinner ζ ξ)
  have htransfer :
      (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * L j) * ‖ζ - ξ‖ ≤
        modulusBound * δ := by
    calc
      (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * L j) * ‖ζ - ξ‖ ≤
          (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * L j) * δ :=
        mul_le_mul_of_nonneg_left hξdist hrow_nonneg
      _ ≤ modulusBound * δ := mul_le_mul_of_nonneg_right hrow hδ
  calc
    ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖ =
        ‖initializationCenteredComplexHiddenCoordinate fixed i ξ z +
          (initializationCenteredComplexHiddenCoordinate fixed i ζ z -
            initializationCenteredComplexHiddenCoordinate fixed i ξ z)‖ := by
      congr 1
      ring
    _ ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ξ z‖ +
        ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z -
          initializationCenteredComplexHiddenCoordinate fixed i ξ z‖ :=
      norm_add_le _ _
    _ ≤ nodeBound +
        (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * L j) * ‖ζ - ξ‖ := by
      exact add_le_add (hnode ξ hξsites) hmodulus
    _ ≤ nodeBound + modulusBound * δ := by linarith [htransfer]

end

end MMNNTrain
