import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailGrid

/-!
Finite-grid scalar positivity for the deterministic Gaussian-chord reference.
The literal minimum over a nonempty ordered source grid supplies a positive
common deviation for the reference-centered source-grid tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The finite set of deterministic Gaussian-chord reference values at all
ordered pairs of prescribed source sites. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceGridValues
    (n r : ℕ) (sites : Finset ℝ) : Finset ℝ :=
  (sites.product sites).image fun p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r p.1 p.2

/-- The literal least deterministic reference value on a nonempty ordered
finite source grid. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum
    (n r : ℕ) (sites : Finset ℝ) (hsites : sites.Nonempty) : ℝ :=
  (initializationOuterFeatureMatrixFiberGaussianChordReferenceGridValues n r sites).min'
    (by
      rcases hsites with ⟨x, hx⟩
      refine ⟨initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x x, ?_⟩
      refine Finset.mem_image.mpr ⟨((x, x) : ℝ × ℝ), ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨hx, hx⟩)

/-- Scalar reference positivity gives a strictly positive finite-grid minimum. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum_pos
    {n r : ℕ} (k : Fin n) (sites : Finset ℝ) (hsites : sites.Nonempty) :
    0 < initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum
      n r sites hsites := by
  have hmem : initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum
      n r sites hsites ∈
      initializationOuterFeatureMatrixFiberGaussianChordReferenceGridValues n r sites :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨p, hp, hvalue⟩
  rw [← hvalue]
  exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_pos k p.1 p.2

/-- The finite-grid minimum is no larger than every ordered grid reference
value. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum_le
    (n r : ℕ) (sites : Finset ℝ) (hsites : sites.Nonempty)
    {x y : ℝ} (hx : x ∈ sites) (hy : y ∈ sites) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum n r sites hsites ≤
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y := by
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

/-- Half the positive finite-grid reference minimum is strictly below every
ordered grid reference value. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum_half_lt
    {n r : ℕ} (k : Fin n) (sites : Finset ℝ) (hsites : sites.Nonempty)
    {x y : ℝ} (hx : x ∈ sites) (hy : y ∈ sites) :
    initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum n r sites hsites / 2 <
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y := by
  have hpos := initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum_pos
    (r := r) k sites hsites
  have hle := initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum_le
    n r sites hsites hx hy
  linarith

/-- The reference-centered actual Gaussian-chord grid tail is unconditional
at half the explicitly positive finite-grid reference minimum. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordReferenceAbsTail_grid_halfMin_le
    {n r : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r)
    (sites : Finset ℝ) (hsites : sites.Nonempty) (profileEpsilon : ℝ)
    (hprofileEpsilon : 0 ≤ profileEpsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailSourceGridEvent
        n r sites
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum
            n r sites hsites / 2)) ≤
      ∑ x ∈ sites, ∑ y : sites,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
          n r x y profileEpsilon
            (initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum
              n r sites hsites / 2) := by
  apply initialization_outerFeatureMatrixFiberGaussianChordReferenceAbsTail_grid_measureReal_le_sum
    k hn hr sites profileEpsilon
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum n r sites hsites / 2)
    hprofileEpsilon
  · exact div_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum_pos
        (r := r) k sites hsites).le (by norm_num)
  · intro x hx y hy
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceGridMinimum_half_lt
      k sites hsites hx hy

end

end MMNNTrain
