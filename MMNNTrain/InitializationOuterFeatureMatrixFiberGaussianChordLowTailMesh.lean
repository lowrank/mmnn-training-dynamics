import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordHighTailMesh
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordLowTailGrid

/-!
The compactified-source continuation of the actual initialized Gaussian-chord
lower tail.  It combines the literal finite grid tail with the deterministic
source modulus, retaining the all-hidden-row energy tail as a separate charge.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The actual initialized Gaussian chord falls below its grid lower-tail
level minus the deterministic mesh excess at some compactified source pair. -/
def initializationOuterFeatureMatrixFiberGaussianChordCompactifiedLowTailEvent
    (n r N : ℕ) (threshold tau : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ x ∈ Icc (-1 : ℝ) 1, ∃ y ∈ Icc (-1 : ℝ) 1,
    outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y <
      uniformFixedBlockGaussianChordHighTailLevel r threshold -
        initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau}

/-- Outside the literal compactified grid lower tail and the hidden-row energy
tail, the actual Gaussian chord stays above the grid level minus its mesh
excess. -/
theorem initialization_outerFeatureMatrixFiberGaussianChord_highTailLevel_sub_meshExcess_le
    {n r N : ℕ} (hN : 0 < N) (z : InitializationCoordinate n r → ℝ)
    {threshold tau : ℝ} (htau : 0 ≤ tau)
    (hfrequency : z ∈ allInnerFrequencyUnitEvent n r)
    (henergyTail : z ∉ allHiddenWeightRowEnergyTailEvent n r tau)
    (hgrid : z ∉ initializationOuterFeatureMatrixFiberGaussianChordLowTailSourceGridEvent
      n r (compactifiedChordSourceGrid N) threshold)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    uniformFixedBlockGaussianChordHighTailLevel r threshold -
        initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau ≤
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y := by
  have hfixedFrequency : ∀ j : Fin n, |(decodeInitialization z).1.innerFrequency j| ≤ 1 :=
    decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z hfrequency
  have henergy : ∀ i : Fin r, ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2 ≤ tau := by
    intro i
    have hrow : z ∉ hiddenWeightRowEnergyTailEvent n r i tau := by
      intro htail
      apply henergyTail
      exact Set.mem_iUnion.mpr ⟨i, htail⟩
    change ¬ tau ≤ ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 at hrow
    have hlt : ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 < tau :=
      lt_of_not_ge hrow
    simpa only [decodeInitialization_hiddenWeight, sq_abs] using hlt.le
  obtain ⟨q, hq, hclose⟩ :=
    initialization_outerFeatureMatrixFiberGaussianChordKernel_exists_mesh_close hN z htau
      hfixedFrequency henergy hx hy
  rcases Finset.mem_product.mp hq with ⟨hq₁, hq₂⟩
  have hnode : uniformFixedBlockGaussianChordHighTailLevel r threshold ≤
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2 := by
    apply le_of_not_gt
    intro hlt
    apply hgrid
    simp only [initializationOuterFeatureMatrixFiberGaussianChordLowTailSourceGridEvent,
      finiteSourceGridBadEvent, Set.mem_iUnion]
    refine ⟨q.1, hq₁, (⟨q.2, hq₂⟩ : compactifiedChordSourceGrid N), ?_⟩
    change outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2 <
      uniformFixedBlockGaussianChordHighTailLevel r threshold
    exact hlt
  have hsub : outerFeatureMatrixFiberGaussianChordKernel
      (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2 -
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y ≤
      initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau := by
    calc
      outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2 -
          outerFeatureMatrixFiberGaussianChordKernel
            (outerFeatureMatrixEnvironmentTuple n r z) x y ≤
          |outerFeatureMatrixFiberGaussianChordKernel
              (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2 -
            outerFeatureMatrixFiberGaussianChordKernel
              (outerFeatureMatrixEnvironmentTuple n r z) x y| :=
        by exact le_abs_self _
      _ = |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
          outerFeatureMatrixFiberGaussianChordKernel
            (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2| := by
        rw [abs_sub_comm]
      _ ≤ initializationOuterFeatureMatrixFiberGaussianChordMeshExcess n r N tau := by
        simpa only [initializationOuterFeatureMatrixFiberGaussianChordMeshExcess] using hclose
  linarith

/-- The compactified lower-tail event cannot occur under simultaneous unit
frequency support, a hidden-row energy cap, and avoidance of the grid tail. -/
theorem not_mem_initializationOuterFeatureMatrixFiberGaussianChordCompactifiedLowTailEvent
    {n r N : ℕ} (hN : 0 < N) (z : InitializationCoordinate n r → ℝ)
    {threshold tau : ℝ} (htau : 0 ≤ tau)
    (hfrequency : z ∈ allInnerFrequencyUnitEvent n r)
    (henergyTail : z ∉ allHiddenWeightRowEnergyTailEvent n r tau)
    (hgrid : z ∉ initializationOuterFeatureMatrixFiberGaussianChordLowTailSourceGridEvent
      n r (compactifiedChordSourceGrid N) threshold) :
    z ∉ initializationOuterFeatureMatrixFiberGaussianChordCompactifiedLowTailEvent
      n r N threshold tau := by
  intro htail
  rcases htail with ⟨x, hx, y, hy, hlt⟩
  exact (not_lt_of_ge
    (initialization_outerFeatureMatrixFiberGaussianChord_highTailLevel_sub_meshExcess_le
      hN z htau hfrequency henergyTail hgrid hx hy)) hlt

/-- The literal compactified lower tail is bounded by the compactified grid
charge plus the all-hidden-row energy charge; unit-frequency support costs
nothing because it holds almost everywhere. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordCompactifiedLowTail_measureReal_le
    {n r N : ℕ} (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (threshold tau : ℝ) (htau : 0 ≤ tau) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordCompactifiedLowTailEvent
        n r N threshold tau) ≤
      ∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
        Real.exp (-threshold / 4) *
          ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let continuum := initializationOuterFeatureMatrixFiberGaussianChordCompactifiedLowTailEvent
    n r N threshold tau
  let grid := initializationOuterFeatureMatrixFiberGaussianChordLowTailSourceGridEvent
    n r (compactifiedChordSourceGrid N) threshold
  let energy := allHiddenWeightRowEnergyTailEvent n r tau
  let supported : Set (InitializationCoordinate n r → ℝ) :=
    Set.inter (allInnerFrequencyUnitEvent n r) continuum
  have hae : continuum =ᵐ[μ] supported := by
    filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with z hz
    apply propext
    constructor
    · intro h
      exact ⟨hz, h⟩
    · exact fun h ↦ h.2
  have hsubset : supported ⊆ energy ∪ grid := by
    intro z hz
    rcases hz with ⟨hfrequency, hcontinuum⟩
    by_cases henergy : z ∈ energy
    · exact Or.inl henergy
    right
    by_contra hgrid
    exact not_mem_initializationOuterFeatureMatrixFiberGaussianChordCompactifiedLowTailEvent
      hN z htau hfrequency henergy hgrid hcontinuum
  have hgridBound : μ.real grid ≤
      ∑ _x ∈ compactifiedChordSourceGrid N, ∑ _y : compactifiedChordSourceGrid N,
        Real.exp (-threshold / 4) *
          ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ := by
    dsimp only [μ, grid]
    exact initialization_outerFeatureMatrixFiberGaussianChordLowTail_sourceGrid_measureReal_le_sum
      hn hr (compactifiedChordSourceGrid N) threshold
  have henergyBound : μ.real energy ≤
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
    dsimp only [μ, energy]
    exact initialization_allHiddenWeight_row_energy_tail_measureReal_le_two_mul_r_mul_n_mul_exp
      n r hn htau
  change μ.real continuum ≤ _
  rw [measureReal_congr hae]
  calc
    μ.real supported ≤ μ.real (energy ∪ grid) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real energy + μ.real grid := measureReal_union_le _ _
    _ ≤ _ := by simpa only [add_comm] using add_le_add henergyBound hgridBound

end

end MMNNTrain
