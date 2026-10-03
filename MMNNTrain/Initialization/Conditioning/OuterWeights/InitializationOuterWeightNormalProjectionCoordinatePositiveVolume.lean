import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateVolumeCharts
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
Qualitative positive-volume coordinate charts for the hidden-Taylor normal
space.

The preceding diagonal-mass argument does not control correlations between
selected normal coordinates.  This file supplies the exact qualitative fact
needed before any quantitative volume estimate: whenever the normal space has
dimension at least five, five *fixed coordinate directions* have a positive
normal Gram determinant.  The proof reuses Mathlib's finite spanning-family
selector and Gram positive-definiteness theorem.

This intentionally does not claim a uniform positive lower bound.  A
quantitative determinant floor is still the analytic/geometric tail required
by the compactified common-section route.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- From a finite spanning family of rank at least five, select five distinct
indices whose vectors are linearly independent.  This is the finite selector
used for normal coordinate volume charts. -/
theorem exists_injective_finFive_linearIndependent_of_finrank_span_ge
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ} (v : Fin r → E)
    (hfinrank : 5 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v))) :
    ∃ a : Fin 5 → Fin r, Function.Injective a ∧ LinearIndependent ℝ (v ∘ a) := by
  obtain ⟨f, hfmem, _hfspan, hflinear⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range v)
  let b : Fin 5 → Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range v))) :=
    Fin.castLE hfinrank
  have hsublinear : LinearIndependent ℝ (f ∘ b) :=
    hflinear.comp b (Fin.castLE_injective hfinrank)
  have hmem (i : Fin 5) : f (b i) ∈ Set.range v := hfmem (b i)
  choose a ha using hmem
  have hidentify : v ∘ a = f ∘ b := by
    funext i
    exact ha i
  refine ⟨a, ?_, ?_⟩
  · intro i j hij
    apply hsublinear.injective
    rw [Function.comp_apply, Function.comp_apply, ← ha i, ← ha j, hij]
  · rw [hidentify]
    exact hsublinear

/-- The normal projections of the standard Euclidean coordinates span the
normal complement exactly. -/
theorem span_range_outerWeightNormalProjection_basisFun
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    Submodule.span ℝ (Set.range (fun i : Fin r ↦
      outerWeightNormalProjection r V (EuclideanSpace.basisFun (Fin r) ℝ i))) = Vᗮ := by
  let _ : CompleteSpace (Vᗮ) := FiniteDimensional.complete ℝ (Vᗮ)
  have hmap := LinearMap.map_span (Vᗮ).starProjection.toLinearMap
    (Set.range (EuclideanSpace.basisFun (Fin r) ℝ))
  have htop : Submodule.span ℝ (Set.range (EuclideanSpace.basisFun (Fin r) ℝ)) = ⊤ := by
    exact (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.span_eq
  rw [htop, Submodule.map_top] at hmap
  have himage : (↑Vᗮ.starProjection '' Set.range (EuclideanSpace.basisFun (Fin r) ℝ)) =
      Set.range (fun i : Fin r ↦ Vᗮ.starProjection (EuclideanSpace.basisFun (Fin r) ℝ i)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨EuclideanSpace.basisFun (Fin r) ℝ i, ⟨i, rfl⟩, rfl⟩
  change Submodule.span ℝ (Set.range (fun i : Fin r ↦
    Vᗮ.starProjection (EuclideanSpace.basisFun (Fin r) ℝ i))) = Vᗮ
  rw [← himage]
  exact hmap.symm.trans (Submodule.range_starProjection (Vᗮ))

/-- A normal complement of dimension at least five contains five distinct
standard-coordinate projections with strictly positive Gram determinant. -/
theorem exists_injective_outerWeightNormalCoordinates_det_pos_of_finrank_ge
    (r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r))
    (hfinrank : 5 ≤ Module.finrank ℝ Vᗮ) :
    ∃ a : Fin 5 → Fin r, Function.Injective a ∧
      0 < (Matrix.gram ℝ (fun i ↦
        outerWeightNormalProjection r V
          (EuclideanSpace.basisFun (Fin r) ℝ (a i)))).det := by
  let v : Fin r → OuterWeightRowEuclideanSpace r := fun i ↦
    outerWeightNormalProjection r V (EuclideanSpace.basisFun (Fin r) ℝ i)
  have hspan : Submodule.span ℝ (Set.range v) = Vᗮ := by
    simpa only [v] using span_range_outerWeightNormalProjection_basisFun r V
  have hspanRank : 5 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
    rw [hspan]
    exact hfinrank
  obtain ⟨a, ha, hlinear⟩ :=
    exists_injective_finFive_linearIndependent_of_finrank_span_ge v hspanRank
  refine ⟨a, ha, ?_⟩
  change 0 < (Matrix.gram ℝ ((fun i : Fin r ↦
    outerWeightNormalProjection r V (EuclideanSpace.basisFun (Fin r) ℝ i)) ∘ a)).det
  exact (Matrix.posDef_gram_of_linearIndependent hlinear).det_pos

/-- The hidden-Taylor phase-rank bound already forces a pointwise positive
five-coordinate normal volume at the manuscript rank threshold. -/
theorem exists_injective_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinates_det_pos
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (hrank : 2 * (M + 3) < r) :
    ∃ a : Fin 5 → Fin r, Function.Injective a ∧
      0 < (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M e a).det := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  have hphase : Module.finrank ℝ V ≤ M + 1 := by
    simpa only [V] using finrank_outerWeightMatrixEnvironmentHiddenTaylorSubspace_le n r M e
  have hnormal : r - (M + 1) ≤ Module.finrank ℝ Vᗮ :=
    finrank_orthogonal_ge_sub_of_finrank_le r (M + 1) V hphase
  have hfive : 5 ≤ Module.finrank ℝ Vᗮ := by omega
  obtain ⟨a, ha, hdet⟩ :=
    exists_injective_outerWeightNormalCoordinates_det_pos_of_finrank_ge r V hfive
  refine ⟨a, ha, ?_⟩
  simpa only [outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram, V] using hdet

/-- A strict positive-volume chart.  It is the qualitative precursor to the
threshold charts used by quantitative Gaussian small-ball bounds. -/
def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinatePositiveVolumeChart
    (n r M : ℕ) (a : Fin 5 → Fin r) : Set (OuterWeightMatrixEnvironment n r) :=
  {e | 0 < (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M e a).det}

/-- Positive-volume coordinate charts are Borel. -/
theorem measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinatePositiveVolumeChart
    (n r M : ℕ) (a : Fin 5 → Fin r) :
    MeasurableSet
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinatePositiveVolumeChart n r M a) := by
  change MeasurableSet ((fun e ↦
    (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M e a).det) ⁻¹' Ioi 0)
  exact measurableSet_Ioi.preimage
    (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram_det n r M a)

/-- At the rank threshold, the finite union of strict positive-volume charts
covers every exposed environment.  This proves availability of a genuine
normal five-volume without selecting coordinates after conditioning. -/
theorem
    univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinatePositiveVolumeChart
    (n r M : ℕ) (hrank : 2 * (M + 3) < r) :
    (Set.univ : Set (OuterWeightMatrixEnvironment n r)) ⊆
      ⋃ a : Fin 5 → Fin r,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinatePositiveVolumeChart n r M a := by
  intro e _
  obtain ⟨a, _ha, hdet⟩ :=
    exists_injective_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinates_det_pos
      n r M e hrank
  exact Set.mem_iUnion.2 ⟨a, hdet⟩

end

end MMNNTrain
