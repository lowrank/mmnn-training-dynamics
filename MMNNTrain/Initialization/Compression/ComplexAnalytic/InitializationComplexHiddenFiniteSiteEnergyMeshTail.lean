import MMNNTrain.Initialization.EntryEvent.InitializationAllHiddenWeightRowEnergyTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenFiniteSiteUnionTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenFrequencyMeshEnergyEnvelope
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedComplexHiddenFixedPointTail

/-!
The finite-site probability ledger for the centred complex hidden-coordinate
mesh envelope.  A node failure is measured for the *actual decoded* fixed
parameters, so its unconditional tail is obtained from the uniform fixed-block
calculation rather than by freezing random parameters.  The separate all-row
energy event supplies the deterministic modulus budget.

No disk cover is constructed here: the final envelope assumes an arbitrary
finite collection of sites together with the covering property it needs.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The actual decoded-initialization version of the finite-site complex node
tail event.  Unlike the fixed-parameter event, its inner features vary with
the initialization sample. -/
def initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent
    (n r : ℕ) (sites : Finset ℂ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ ζ ∈ sites, ⋃ i : Fin r,
    {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate
      (decodeInitialization z).1 i ζ z‖}

/-- Membership in the actual finite-site event has a literal site and row
witness. -/
theorem mem_initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent_iff
    {n r : ℕ} (sites : Finset ℂ) (ε : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent n r sites ε ↔
      ∃ ζ ∈ sites, ∃ i : Fin r,
        ε ≤ ‖initializationCenteredComplexHiddenCoordinate
          (decodeInitialization z).1 i ζ z‖ := by
  simp only [initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent,
    mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, hζ, i, htail⟩
    exact ⟨ζ, hζ, i, htail⟩
  · rintro ⟨ζ, hζ, i, htail⟩
    exact ⟨ζ, hζ, i, htail⟩

/-- The actual decoded finite-site complex tail costs the literal sum of its
one-site, one-row unconditional disk tails. -/
theorem initialization_actualCenteredComplexHiddenFiniteSiteNormTail_measure_le
    (n r : ℕ) (R : ℝ) (sites : Finset ℂ)
    (hsites : ∀ ζ ∈ sites, ‖ζ‖ ≤ R) (hn : n ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent n r sites ε) ≤
      ∑ _ζ ∈ sites, ∑ _i : Fin r,
        ENNReal.ofReal
          (4 * Real.exp (-(ε / 2) ^ 2 /
            (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  calc
    μ (initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent n r sites ε) =
        μ (⋃ ζ ∈ sites, ⋃ i : Fin r,
          {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate
            (decodeInitialization z).1 i ζ z‖}) := rfl
    _ ≤ ∑ ζ ∈ sites, μ (⋃ i : Fin r,
        {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate
          (decodeInitialization z).1 i ζ z‖}) :=
      measure_biUnion_finset_le sites (fun ζ => ⋃ i : Fin r,
        {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate
          (decodeInitialization z).1 i ζ z‖})
    _ ≤ ∑ ζ ∈ sites, ∑ i : Fin r, μ
        {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate
          (decodeInitialization z).1 i ζ z‖} := by
      apply Finset.sum_le_sum
      intro ζ hζ
      exact measure_iUnion_fintype_le μ (fun i : Fin r =>
        {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate
          (decodeInitialization z).1 i ζ z‖})
    _ ≤ ∑ ζ ∈ sites, ∑ _i : Fin r,
        ENNReal.ofReal
          (4 * Real.exp (-(ε / 2) ^ 2 /
            (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) := by
      apply Finset.sum_le_sum
      intro ζ hζ
      apply Finset.sum_le_sum
      intro i _
      have hreal := initialization_centeredComplexHiddenCoordinate_unconditional_norm_tail_measure_le
        n r i ζ hn (hsites ζ hζ) hε
      have hne : μ {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate
          (decodeInitialization z).1 i ζ z‖} ≠ ∞ :=
        measure_ne_top _ _
      calc
        μ {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate
            (decodeInitialization z).1 i ζ z‖} =
            ENNReal.ofReal (μ.real {z | ε ≤
              ‖initializationCenteredComplexHiddenCoordinate
                (decodeInitialization z).1 i ζ z‖}) := by
              rw [Measure.real]
              exact (ENNReal.ofReal_toReal hne).symm
        _ ≤ ENNReal.ofReal
            (4 * Real.exp (-(ε / 2) ^ 2 /
              (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) :=
          ENNReal.ofReal_le_ofReal hreal

/-- The two finite bad events needed for the complex mesh envelope: a complex
node exceedance at one selected site and row, or an excessive hidden-row
energy. -/
def initializationComplexHiddenFiniteSiteEnergyMeshBadEvent
    (n r : ℕ) (sites : Finset ℂ) (nodeBound energyBound : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent n r sites nodeBound ∪
    allHiddenWeightRowEnergyTailEvent n r energyBound

/-- The complex finite-site/energy bad event has exactly the sum of the
literal site-row Gaussian node ledger and the all-row energy ledger. -/
theorem initialization_complexHiddenFiniteSiteEnergyMeshBadEvent_measure_le
    (n r : ℕ) (R : ℝ) (sites : Finset ℂ)
    (hsites : ∀ ζ ∈ sites, ‖ζ‖ ≤ R) (hn : n ≠ 0)
    {nodeBound energyBound : ℝ} (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationComplexHiddenFiniteSiteEnergyMeshBadEvent
        n r sites nodeBound energyBound) ≤
      (∑ _ζ ∈ sites, ∑ _i : Fin r,
        ENNReal.ofReal
          (4 * Real.exp (-(nodeBound / 2) ^ 2 /
            (2 * (Real.exp (2 * (1 : ℝ) * R) / 3))))) +
        ENNReal.ofReal
          (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hnode : μ (initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent
      n r sites nodeBound) ≤
      ∑ _ζ ∈ sites, ∑ _i : Fin r,
        ENNReal.ofReal
          (4 * Real.exp (-(nodeBound / 2) ^ 2 /
            (2 * (Real.exp (2 * (1 : ℝ) * R) / 3)))) :=
    initialization_actualCenteredComplexHiddenFiniteSiteNormTail_measure_le
      n r R sites hsites hn hnodeBound
  have henergyReal : μ.real (allHiddenWeightRowEnergyTailEvent n r energyBound) ≤
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2)) :=
    initialization_allHiddenWeight_row_energy_tail_measureReal_le_two_mul_r_mul_n_mul_exp
      n r hn henergyBound
  have henergy : μ (allHiddenWeightRowEnergyTailEvent n r energyBound) ≤
      ENNReal.ofReal
        (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) := by
    have hne : μ (allHiddenWeightRowEnergyTailEvent n r energyBound) ≠ ∞ :=
      measure_ne_top _ _
    calc
      μ (allHiddenWeightRowEnergyTailEvent n r energyBound) =
          ENNReal.ofReal (μ.real (allHiddenWeightRowEnergyTailEvent n r energyBound)) := by
        rw [Measure.real]
        exact (ENNReal.ofReal_toReal hne).symm
      _ ≤ ENNReal.ofReal
          (2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * energyBound / 2))) :=
        ENNReal.ofReal_le_ofReal henergyReal
  change μ
    (initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent
      n r sites nodeBound ∪ allHiddenWeightRowEnergyTailEvent n r energyBound) ≤ _
  exact (measure_union_le _ _).trans (add_le_add hnode henergy)

/-- Outside the finite complex site/energy bad event, any supplied finite mesh
of the disk transfers its node envelope to a centred complex hidden-coordinate
envelope.  The finite sites and their covering property remain explicit. -/
theorem norm_initializationCenteredComplexHiddenCoordinate_le_of_actual_finiteSite_energy_mesh
    {n r : ℕ} (sites : Finset ℂ) (R Ω nodeBound δ : ℝ)
    {z : InitializationCoordinate n r → ℝ} {energyBound : ℝ}
    (hbad : z ∉ initializationComplexHiddenFiniteSiteEnergyMeshBadEvent
      n r sites nodeBound energyBound)
    (hΩ : 0 ≤ Ω) (hδ : 0 ≤ δ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ Ω)
    (hsites : ∀ ξ ∈ sites, ‖ξ‖ ≤ R)
    (hmesh : ∀ ζ : ℂ, ‖ζ‖ ≤ R → ∃ ξ ∈ sites, ‖ζ - ξ‖ ≤ δ)
    (i : Fin r) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ζ z‖ ≤
      nodeBound +
        (√energyBound * √(n : ℝ) * (Ω * Real.exp (Ω * R))) * δ := by
  have hnodeTail : z ∉ initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent
      n r sites nodeBound := by
    intro htail
    exact hbad (Or.inl htail)
  have henergyTail : z ∉ allHiddenWeightRowEnergyTailEvent n r energyBound := by
    intro htail
    exact hbad (Or.inr htail)
  have hnode : ∀ ξ ∈ sites,
      ‖initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ξ z‖ ≤
        nodeBound := by
    intro ξ hξ
    have hnot : ¬ nodeBound ≤
        ‖initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ξ z‖ := by
      intro hle
      apply hnodeTail
      exact mem_initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent_iff
        sites nodeBound z |>.mpr ⟨ξ, hξ, i, hle⟩
    exact (lt_of_not_ge hnot).le
  have henergy : ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2 ≤ energyBound := by
    have hrow : z ∉ hiddenWeightRowEnergyTailEvent n r i energyBound := by
      intro htail
      apply henergyTail
      exact Set.mem_iUnion.mpr ⟨i, htail⟩
    change ¬ energyBound ≤
      ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 at hrow
    have hlt : ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 < energyBound :=
      lt_of_not_ge hrow
    simpa only [decodeInitialization_hiddenWeight, sq_abs] using hlt.le
  exact norm_initializationCenteredComplexHiddenCoordinate_le_of_frequency_mesh_energy
    (decodeInitialization z).1 i R Ω sites nodeBound δ hΩ hδ hfrequency hsites hmesh
    hnode henergy hζ

end

end MMNNTrain
