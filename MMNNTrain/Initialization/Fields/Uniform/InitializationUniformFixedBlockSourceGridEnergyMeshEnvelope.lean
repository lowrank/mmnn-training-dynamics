import MMNNTrain.Initialization.EntryEvent.InitializationAllHiddenWeightRowEnergyTail
import MMNNTrain.Initialization.Reference.InitializationFixedBlockSourceGridEnergyMeshEnvelope
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockSourceGridHiddenTail

/-!
The actual initialized source-grid mesh envelope under the two finite bad-event
complements: derivative nodes and hidden-row energy.  Its probability ledger is
left separate, so each failure source remains visible.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- On unit-frequency support, the complements of the actual finite
source-grid derivative tail and all-row energy tail give a uniform source
derivative envelope.  This is a deterministic event assembly only. -/
theorem abs_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le_of_actual_gridTail_energy
    {n r : ℕ} (sites : Finset ℝ) (orders : Finset ℕ)
    (m : ℕ) (nodeBound : ℝ) {τ δ : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hm : m ∈ orders)
    (hgrid : z ∉ initializationSourceGridHiddenTaylorDerivativeAbsTailEvent
      n r sites orders nodeBound)
    (hfrequency : initializationUniformFixedBlock n r z ∈
      uniformFixedBlockInnerFrequencyUnitEvent n)
    (henergyTail : z ∉ allHiddenWeightRowEnergyTailEvent n r τ)
    (hmesh : ∀ x ∈ Icc (0 : ℝ) 1, ∃ q ∈ sites,
      q ∈ Icc (0 : ℝ) 1 ∧ |x - q| ≤ δ)
    (i : Fin r) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i)) (Icc 0 1) x| ≤
      nodeBound + (√τ * √((n : ℝ) * 4 ^ (m + 1))) * δ := by
  have hfixedFrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    have hrawFrequency : ∀ j, |z (.innerFrequency j : InitializationCoordinate n r)| ≤ 1 := by
      simpa [initializationUniformFixedBlock, uniformFixedBlockInnerFrequencyUnitEvent,
      fixedParametersOfUniformFixedBlock] using hfrequency
    intro j
    simpa only [decodeInitialization_innerFrequency] using hrawFrequency j
  have hfixedGrid : z ∉ fixedBlockSourceGridHiddenTaylorDerivativeAbsTailEvent
      (decodeInitialization z).1 sites orders nodeBound := by
    intro htail
    apply hgrid
    simp only [fixedBlockSourceGridHiddenTaylorDerivativeAbsTailEvent,
      finiteSourceGridBadEvent, Set.mem_iUnion] at htail
    obtain ⟨t, ht, q, hq⟩ := htail
    simp only [initializationSourceGridHiddenTaylorDerivativeAbsTailEvent, Set.mem_iUnion]
    exact ⟨t, ht, q.1, q.2, hq⟩
  have henergy : ∀ i : Fin r,
      ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2 ≤ τ := by
    intro i
    have hrow : z ∉ hiddenWeightRowEnergyTailEvent n r i τ := by
      intro htail
      apply henergyTail
      exact Set.mem_iUnion.mpr ⟨i, htail⟩
    change ¬ τ ≤ ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 at hrow
    have hlt : ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 < τ :=
      lt_of_not_ge hrow
    simpa only [decodeInitialization_hiddenWeight, sq_abs] using hlt.le
  exact abs_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le_of_gridTail_energy
    (decodeInitialization z).1 sites orders m nodeBound hm hfixedGrid hfixedFrequency
    henergy hmesh i hx

end

end MMNNTrain
