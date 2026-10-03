import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedFiniteNet

/-!
# Finite-grid union bound for sampled normal chord nodes

Once a conditional Gaussian estimate is available at each fixed endpoint,
the explicit two-dimensional chord grid costs exactly `(N + 1)^2` nodes.
This module keeps the node event and ambient measure abstract, so the same
bound applies to conditional source laws and to unconditional pushforwards.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Some compactified chord grid node belongs to its prescribed bad event. -/
def frozenChordGridNodeBadUnion {Ω : Type*} (N : ℕ) (bad : ℝ × ℝ → Set Ω) : Set Ω :=
  {ω | ∃ q ∈ compactifiedChordEndpointGrid N, ω ∈ bad q}

private theorem frozenChordGridNodeBadUnion_eq_biUnion {Ω : Type*}
    (N : ℕ) (bad : ℝ × ℝ → Set Ω) :
    frozenChordGridNodeBadUnion N bad = ⋃ q ∈ compactifiedChordEndpointGrid N, bad q := by
  ext ω
  simp [frozenChordGridNodeBadUnion]

/-- Measurability of every node event gives measurability of their finite union. -/
theorem measurableSet_frozenChordGridNodeBadUnion {Ω : Type*} [MeasurableSpace Ω]
    (N : ℕ) (bad : ℝ × ℝ → Set Ω)
    (hbad : ∀ q ∈ compactifiedChordEndpointGrid N, MeasurableSet (bad q)) :
    MeasurableSet (frozenChordGridNodeBadUnion N bad) := by
  rw [frozenChordGridNodeBadUnion_eq_biUnion]
  exact Finset.measurableSet_biUnion _ hbad

/-- A fixed-node `exp (-r/32)` charge sums over the full two-dimensional
compactified chord grid with only the exact quadratic node count. -/
theorem measure_frozenChordGridNodeBadUnion_le_exp_rank
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N r : ℕ} (hN : 0 < N)
    (bad : ℝ × ℝ → Set Ω)
    (hbad : ∀ q ∈ compactifiedChordEndpointGrid N, MeasurableSet (bad q))
    (hnode : ∀ q ∈ compactifiedChordEndpointGrid N,
      μ (bad q) ≤ ENNReal.ofReal (Real.exp (-(r : ℝ) / 32))) :
    μ (frozenChordGridNodeBadUnion N bad) ≤
      ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
  have _ := measurableSet_frozenChordGridNodeBadUnion N bad hbad
  rw [frozenChordGridNodeBadUnion_eq_biUnion]
  calc
    μ (⋃ q ∈ compactifiedChordEndpointGrid N, bad q) ≤
        ∑ q ∈ compactifiedChordEndpointGrid N, μ (bad q) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ compactifiedChordEndpointGrid N,
        ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hnode q hq
    _ = ((N + 1) ^ 2 : ℕ) * ENNReal.ofReal (Real.exp (-(r : ℝ) / 32)) := by
      simp only [Finset.sum_const, card_compactifiedChordEndpointGrid hN, nsmul_eq_mul]

#print axioms measurableSet_frozenChordGridNodeBadUnion
#print axioms measure_frozenChordGridNodeBadUnion_le_exp_rank

end

end MMNNTrain
