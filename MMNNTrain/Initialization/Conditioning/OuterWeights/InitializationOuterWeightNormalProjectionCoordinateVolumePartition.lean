import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionPrincipalMinors
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateChartPartition

/-!
A measurable finite disjoint partition for quantitative normal-volume charts.

The normal-volume floor is supplied by a finite family indexed by ordered
five-coordinate tuples.  `disjointed` turns this overlapping finite atlas
into a measurable partition without making an adaptive choice after
conditioning.  The construction keeps its determinant threshold explicit;
the `1 / 32` cover is then an immediate specialization of the principal-minor
normal-volume estimate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Enumerate the fixed normal-coordinate volume charts, with the empty set
past the finite tuple cardinality. -/
noncomputable def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
    (n r M : ℕ) (gamma : ℝ) (k : ℕ) : Set (OuterWeightMatrixEnvironment n r) :=
  if hk : k < outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r then
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChart n r M
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r ⟨k, hk⟩) gamma
  else ∅

/-- The finite disjoint stratum assigned to a fixed normal-coordinate volume
chart. -/
noncomputable def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum
    (n r M : ℕ) (gamma : ℝ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) :
    Set (OuterWeightMatrixEnvironment n r) :=
  disjointed
    (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration n r M gamma)
    k

/-- Every enumerated fixed normal-coordinate volume chart is measurable. -/
theorem measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
    (n r M : ℕ) (gamma : ℝ) (k : ℕ) :
    MeasurableSet
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
        n r M gamma k) := by
  unfold outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
  split_ifs with hk
  · exact measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChart
      n r M _ gamma
  · exact MeasurableSet.empty

/-- Every finite normal-volume stratum is measurable. -/
theorem measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum
    (n r M : ℕ) (gamma : ℝ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) :
    MeasurableSet
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum
        n r M gamma k) := by
  unfold outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum
  apply MeasurableSet.disjointed
  intro j
  exact measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
    n r M gamma j

/-- Distinct finite normal-volume strata are disjoint. -/
theorem pairwiseDisjoint_normalVolumeFiniteStratum
    (n r M : ℕ) (gamma : ℝ) :
    Pairwise (fun k l ↦ Disjoint
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum
        n r M gamma k)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum
        n r M gamma l)) := by
  intro k l hkl
  apply disjoint_disjointed
  intro hvalue
  apply hkl
  exact Fin.ext hvalue

/-- Each finite normal-volume stratum remains inside its assigned fixed
coordinate-volume chart. -/
theorem
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum_subset_volumeChart
    (n r M : ℕ) (gamma : ℝ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) :
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum n r M gamma k ⊆
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChart n r M
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) gamma := by
  intro e he
  have henumeration : e ∈
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
        n r M gamma k :=
    disjointed_subset
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
        n r M gamma) k he
  have hkEq : (⟨k.1, k.2⟩ :
      Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) = k :=
    Fin.ext rfl
  simpa only [outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration,
    dif_pos k.2, hkEq] using henumeration

/-- A chart past the finite tuple enumeration is empty. -/
theorem
    normalVolumeChartEnumeration_eq_empty_of_card_le
    (n r M : ℕ) (gamma : ℝ) (k : ℕ)
    (hk : outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r ≤ k) :
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
      n r M gamma k = ∅ := by
  rw [outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration,
    dif_neg (not_lt_of_ge hk)]

/-- Lift a finite normal-volume stratum to the full environment-and-phase
conditioning space. -/
noncomputable def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
    (n r M : ℕ) (gamma : ℝ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) :
    Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  Prod.fst ⁻¹'
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum n r M gamma k

/-- Every lifted finite normal-volume stratum is measurable. -/
theorem
    measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
    (n r M : ℕ) (gamma : ℝ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) :
    MeasurableSet
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
        n r M gamma k) := by
  exact
    (measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum
      n r M gamma k).preimage measurable_fst

/-- Distinct lifted finite normal-volume strata are disjoint. -/
theorem pairwiseDisjoint_normalVolumeFiniteStratumLift
    (n r M : ℕ) (gamma : ℝ) :
    Pairwise (fun k l ↦ Disjoint
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
        n r M gamma k)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
        n r M gamma l)) := by
  intro k l hkl
  exact Disjoint.preimage Prod.fst
    (pairwiseDisjoint_normalVolumeFiniteStratum n r M gamma hkl)

/-- A lifted finite normal-volume stratum remains in the lift of its assigned
fixed coordinate-volume chart. -/
theorem
    normalVolumeFiniteStratumLift_subset_volumeChart
    (n r M : ℕ) (gamma : ℝ)
    (k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)) :
    outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift n r M gamma k ⊆
      Prod.fst ⁻¹'
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChart n r M
          (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) gamma := by
  exact Set.preimage_mono
    (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum_subset_volumeChart
      n r M gamma k)

/-- At the explicit principal-minor threshold, the finite normal-volume
strata cover every exposed environment. -/
theorem
    univ_subset_iUnion_normalVolumeFiniteStratum_one_div_32
    (n r M : ℕ) (hrank : 2 * (M + 3) < r) :
    (Set.univ : Set (OuterWeightMatrixEnvironment n r)) ⊆
      ⋃ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratum
          n r M (1 / 32) k := by
  intro e _
  have hvolume : e ∈ ⋃ a : Fin 5 → Fin r,
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChart n r M a (1 / 32) := by
    exact univ_subset_iUnion_hiddenTaylorNormalVolumeChart_one_div_32
      n r M hrank (Set.mem_univ e)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hvolume
  let k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r) :=
    Fintype.equivFin (Fin 5 → Fin r) a
  have henumeration : e ∈
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
        n r M (1 / 32) k := by
    have hka : (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r k) = a := by
      dsimp only [k, outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple]
      rw [Equiv.symm_apply_apply]
    rw [outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration,
      dif_pos k.2, hka]
    exact ha
  have hdisjointed : e ∈ ⋃ j : ℕ,
      disjointed
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
          n r M (1 / 32)) j := by
    rw [iUnion_disjointed]
    exact Set.mem_iUnion.2 ⟨k, henumeration⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hdisjointed
  by_cases hjcard : j < outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r
  · exact Set.mem_iUnion.2 ⟨⟨j, hjcard⟩, hj⟩
  · have hempty :
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
          n r M (1 / 32) j = ∅ :=
      normalVolumeChartEnumeration_eq_empty_of_card_le
        n r M (1 / 32) j (le_of_not_gt hjcard)
    have henum : e ∈
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
          n r M (1 / 32) j :=
      disjointed_subset
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeChartEnumeration
          n r M (1 / 32)) j hj
    rw [hempty] at henum
    have : False := by simpa only [Set.mem_empty_iff_false] using henum
    exact this.elim

/-- The lifted finite normal-volume strata cover the full conditioning space
at the explicit principal-minor threshold. -/
theorem
    univ_subset_iUnion_normalVolumeFiniteStratumLift_one_div_32
    (n r M : ℕ) (hrank : 2 * (M + 3) < r) :
    (Set.univ : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))) ⊆
      ⋃ k : Fin (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r),
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateVolumeFiniteStratumLift
          n r M (1 / 32) k := by
  intro ep _
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1
    (univ_subset_iUnion_normalVolumeFiniteStratum_one_div_32
      n r M hrank (Set.mem_univ ep.1))
  refine Set.mem_iUnion.2 ⟨k, ?_⟩
  exact hk

end

end MMNNTrain
