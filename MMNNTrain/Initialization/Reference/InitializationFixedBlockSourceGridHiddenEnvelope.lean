import MMNNTrain.Initialization.Reference.InitializationFixedBlockSourceGridHiddenTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenDerivativeVariation

/-!
Deterministic source-grid-to-interval transfer for initialized hidden
derivatives.  The event below joins a finite collection of node bounds with a
separately supplied weighted row-modulus bound.  It intentionally carries no
probability estimate: a later layer may obtain its two components from
different tail arguments and take their union there.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The deterministic good event for one positive hidden derivative order:
every row is bounded at every source-grid site, and its adjacent-order
weighted derivative modulus is bounded. -/
def fixedBlockSourceGridHiddenDerivativeMeshGoodEvent {n r : ℕ}
    (fixed : FixedParameters n r) (sites : Finset ℝ) (m : ℕ)
    (nodeBound modulusBound : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ i : Fin r,
    (∀ q ∈ sites,
      |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) q| ≤ nodeBound) ∧
    (∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
      |2 * fixed.innerFrequency j| ^ (m + 1)) ≤ modulusBound}

/-- The complement of the existing finite source-grid bad event supplies the
node component of the mesh good event.  The weighted row-modulus hypothesis
is deliberately independent, so it can later be discharged by a row-norm or
another analytic event without changing the source-grid probability bound. -/
theorem mem_fixedBlockSourceGridHiddenDerivativeMeshGoodEvent_of_not_mem_tail
    {n r : ℕ} (fixed : FixedParameters n r) (sites : Finset ℝ) (orders : Finset ℕ)
    (m : ℕ) (nodeBound modulusBound : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hm : m ∈ orders)
    (htail : z ∉ fixedBlockSourceGridHiddenTaylorDerivativeAbsTailEvent
      fixed sites orders nodeBound)
    (hmodulus : ∀ i : Fin r,
      (∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
        |2 * fixed.innerFrequency j| ^ (m + 1)) ≤ modulusBound) :
    z ∈ fixedBlockSourceGridHiddenDerivativeMeshGoodEvent
      fixed sites m nodeBound modulusBound := by
  intro i
  constructor
  · intro q hq
    by_contra hnot
    apply htail
    simp only [fixedBlockSourceGridHiddenTaylorDerivativeAbsTailEvent,
      finiteSourceGridBadEvent, Set.mem_iUnion]
    refine ⟨q, hq, (i, ⟨m, hm⟩), ?_⟩
    exact le_of_not_ge hnot
  · exact hmodulus i

/-- On the deterministic mesh good event, a mesh covering with radius `δ`
transfers each row's node bound to a uniform bound on the whole source
interval.  This is the required analytic handoff from finite source-grid
events to the Taylor-remainder interface. -/
theorem abs_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le_of_mem_meshGoodEvent
    {n r : ℕ} (fixed : FixedParameters n r) (sites : Finset ℝ) (m : ℕ)
    (nodeBound modulusBound : ℝ)
    {z : InitializationCoordinate n r → ℝ} {δ : ℝ}
    (hmesh : ∀ x ∈ Icc (0 : ℝ) 1, ∃ q ∈ sites,
      q ∈ Icc (0 : ℝ) 1 ∧ |x - q| ≤ δ)
    (hgood : z ∈ fixedBlockSourceGridHiddenDerivativeMeshGoodEvent
      fixed sites m nodeBound modulusBound)
    (i : Fin r) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |iteratedDerivWithin m
      (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
      (Icc 0 1) x| ≤ nodeBound + modulusBound * δ := by
  have hδ : 0 ≤ δ := by
    obtain ⟨q, hqsites, hqIcc, hqdist⟩ := hmesh 0 (by norm_num)
    exact le_trans (abs_nonneg (0 - q)) hqdist
  have hmeshBound :=
    abs_iteratedDerivWithin_sourceTaylorRescaled_hiddenCoordinate_le_of_finite_mesh
      m fixed (decodeInitialization z).2 i sites hmesh (hgood i).1 hx
  calc
    |iteratedDerivWithin m
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 i))
        (Icc 0 1) x| ≤
        nodeBound +
          (∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
            |2 * fixed.innerFrequency j| ^ (m + 1)) * δ := hmeshBound
    _ ≤ nodeBound + modulusBound * δ := by
      gcongr
      exact (hgood i).2

end

end MMNNTrain
