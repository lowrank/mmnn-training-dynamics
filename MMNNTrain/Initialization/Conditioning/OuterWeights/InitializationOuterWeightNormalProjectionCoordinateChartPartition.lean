import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateCharts
import Mathlib.Data.Fintype.EquivFin

/-!
A measurable disjoint refinement of the finite normal-coordinate atlas.

The chart enumeration is empty after its finite cardinality.  Applying
`disjointed` to that enumeration preserves the cover while making the pieces
pairwise disjoint.  This is the economical form for later conditional-kernel
integration: uniform fiber bounds are weighted by the disjoint chart masses,
not multiplied by the number of coordinate tuples.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The finite number of ordered five-coordinate tuples. -/
abbrev outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount (r : ℕ) : ℕ :=
  Fintype.card (Fin 5 → Fin r)

/-- The coordinate tuple at one finite atlas index. -/
noncomputable def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple
    (r : ℕ) (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) :
    Fin 5 → Fin r :=
  (Fintype.equivFin (Fin 5 → Fin r)).symm k

/-- Enumerate all ordered five-coordinate tuples by a finite initial segment. -/
noncomputable def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration
    (n r M k : ℕ) : Set (OuterWeightMatrixEnvironment n r) :=
  if hk : k < outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r then
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r ⟨k, hk⟩)
  else ∅

/-- The canonical disjoint refinement of the finite chart enumeration. -/
noncomputable def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum
    (n r M k : ℕ) : Set (OuterWeightMatrixEnvironment n r) :=
  disjointed
    (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration n r M) k

/-- Every enumerated chart is measurable. -/
theorem measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration
    (n r M k : ℕ) :
    MeasurableSet (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration
      n r M k) := by
  unfold outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration
  split_ifs with hk
  · exact measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M _
  · exact MeasurableSet.empty

/-- Every disjoint chart stratum is measurable. -/
theorem measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum
    (n r M k : ℕ) :
    MeasurableSet (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum
      n r M k) := by
  unfold outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum
  apply MeasurableSet.disjointed
  intro j
  exact measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration
    n r M j

/-- Distinct normal-coordinate strata are disjoint. -/
theorem pairwiseDisjoint_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum
    (n r M : ℕ) :
    Pairwise (fun k l ↦ Disjoint
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum n r M k)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum n r M l)) := by
  exact disjoint_disjointed _

/-- A stratum remains inside its own fixed-coordinate chart. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum_subset_enumeration
    (n r M k : ℕ) :
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum n r M k ⊆
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration n r M k := by
  exact disjointed_subset _ _

/-- Above the rank threshold, the disjoint chart strata cover every
environment. -/
theorem univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum
    (n r M : ℕ) (hrank : 2 * (M + 3) < r) :
    (Set.univ : Set (OuterWeightMatrixEnvironment n r)) ⊆
      ⋃ k : ℕ, outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum n r M k := by
  change (Set.univ : Set (OuterWeightMatrixEnvironment n r)) ⊆
    ⋃ k : ℕ, disjointed
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration n r M) k
  rw [iUnion_disjointed]
  intro e _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1
    (univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M hrank
      (Set.mem_univ e))
  let k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r) :=
    Fintype.equivFin (Fin 5 → Fin r) a
  refine Set.mem_iUnion.2 ⟨k.1, ?_⟩
  have hk : k.1 < outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r := k.2
  rw [outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration, dif_pos hk]
  have hkEq : (⟨k.1, hk⟩ :
      Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) = k :=
    Fin.ext rfl
  simpa only [hkEq, k, outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple,
    Equiv.symm_apply_apply] using ha

/-- No chart stratum survives after the finite tuple enumeration ends. -/
theorem outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum_eq_empty_of_card_le
    (n r M k : ℕ) (hk : outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r ≤ k) :
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum n r M k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro e he
  have henumeration : e ∈
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration n r M k :=
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum_subset_enumeration
      n r M k he
  rw [outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration, dif_neg
    (not_lt_of_ge hk)] at henumeration
  exact henumeration.elim

/-- Lift a disjoint normal-coordinate stratum to the environment-and-phase
conditioning space. -/
noncomputable def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift
    (n r M k : ℕ) : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  Prod.fst ⁻¹' outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum n r M k

/-- Every lifted disjoint chart stratum is measurable. -/
theorem measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift
    (n r M k : ℕ) :
    MeasurableSet (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift
      n r M k) := by
  exact MeasurableSet.preimage
    (measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum
      n r M k) measurable_fst

/-- The lifted disjoint chart strata cover the full conditioning space. -/
theorem univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift
    (n r M : ℕ) (hrank : 2 * (M + 3) < r) :
    (Set.univ : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))) ⊆
      ⋃ k : ℕ,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift n r M k := by
  intro ep _
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1
    (univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum
      n r M hrank (Set.mem_univ ep.1))
  refine Set.mem_iUnion.2 ⟨k, ?_⟩
  change ep.1 ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum n r M k
  exact hk

/-- The finite-indexed version of a disjoint normal-coordinate stratum. -/
noncomputable def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum
    (n r M : ℕ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) :
    Set (OuterWeightMatrixEnvironment n r) :=
  outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum n r M k

/-- Every finite-indexed normal-coordinate stratum is measurable. -/
theorem measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum
    (n r M : ℕ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) :
    MeasurableSet (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum
      n r M k) := by
  exact measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum
    n r M k

/-- The finite normal-coordinate strata are pairwise disjoint. -/
theorem pairwiseDisjoint_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum
    (n r M : ℕ) :
    Pairwise (fun k l ↦ Disjoint
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum n r M k)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum n r M l)) := by
  intro k l hkl
  apply pairwiseDisjoint_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum
    n r M
  intro hval
  apply hkl
  exact Fin.ext hval

/-- The finite-indexed disjoint strata cover every environment above the
normal-coordinate rank threshold. -/
theorem univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateFiniteStratum
    (n r M : ℕ) (hrank : 2 * (M + 3) < r) :
    (Set.univ : Set (OuterWeightMatrixEnvironment n r)) ⊆
      ⋃ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum n r M k := by
  intro e _
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1
    (univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum
      n r M hrank (Set.mem_univ e))
  by_cases hcard : k < outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r
  · refine Set.mem_iUnion.2 ⟨⟨k, hcard⟩, ?_⟩
    exact hk
  · have hempty :=
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum_eq_empty_of_card_le
        n r M k (le_of_not_gt hcard)
    rw [hempty] at hk
    exact hk.elim

/-- Lift a finite-indexed disjoint normal-coordinate stratum to the full
conditioning space. -/
noncomputable def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
    (n r M : ℕ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) :
    Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  Prod.fst ⁻¹' outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum n r M k

/-- Every lifted finite-indexed normal-coordinate stratum is measurable. -/
theorem
    measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
    (n r M : ℕ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) :
    MeasurableSet (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratumLift
      n r M k) := by
  exact
    (measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartFiniteStratum
      n r M k).preimage measurable_fst

end

end MMNNTrain
