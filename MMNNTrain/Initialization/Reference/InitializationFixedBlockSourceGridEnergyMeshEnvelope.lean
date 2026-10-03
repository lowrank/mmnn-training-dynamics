import MMNNTrain.Initialization.Reference.InitializationFixedBlockSourceGridHiddenEnvelope
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenRowEnergyMeshModulus

/-!
The deterministic source-grid mesh envelope with its row-modulus premise
discharged by hidden-row energy on unit frequency support.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- A finite derivative grid plus per-row energy caps controls the selected
positive derivative throughout the source interval on unit frequency support.
The probability of the grid and energy assumptions is intentionally separate.
-/
theorem abs_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le_of_gridTail_energy
    {n r : ℕ} (fixed : FixedParameters n r) (sites : Finset ℝ) (orders : Finset ℕ)
    (m : ℕ) (nodeBound : ℝ) {τ δ : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hm : m ∈ orders)
    (htail : z ∉ fixedBlockSourceGridHiddenTaylorDerivativeAbsTailEvent
      fixed sites orders nodeBound)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (henergy : ∀ i : Fin r,
      ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2 ≤ τ)
    (hmesh : ∀ x ∈ Icc (0 : ℝ) 1, ∃ q ∈ sites,
      q ∈ Icc (0 : ℝ) 1 ∧ |x - q| ≤ δ)
    (i : Fin r) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
      (Icc 0 1) x| ≤
      nodeBound + (√τ * √((n : ℝ) * 4 ^ (m + 1))) * δ := by
  let modulusBound : ℝ := √τ * √((n : ℝ) * 4 ^ (m + 1))
  have hmodulus : ∀ i : Fin r,
      (∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
        |2 * fixed.innerFrequency j| ^ (m + 1)) ≤ modulusBound := by
    intro i
    exact hiddenDerivativeRowModulus_le_of_energy_le_frequencyUnit m fixed
      (decodeInitialization z).2 i (henergy i) hfrequency
  have hgood := mem_fixedBlockSourceGridHiddenDerivativeMeshGoodEvent_of_not_mem_tail
    fixed sites orders m nodeBound modulusBound hm htail hmodulus
  simpa only [modulusBound] using
    abs_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le_of_mem_meshGoodEvent
      fixed sites m nodeBound modulusBound hmesh hgood i hx

end

end MMNNTrain
