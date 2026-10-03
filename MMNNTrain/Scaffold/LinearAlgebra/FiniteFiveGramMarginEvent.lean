import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramEntrywisePerturbation
import MMNNTrain.Scaffold.Probability.Concentration.FiniteFiveGramEntrywiseUnion

/-!
Deterministic transfer from a simultaneous entrywise `5 × 5` Gram estimate
to a quadratic or spectral lower margin.

The module identifies the only bad event introduced by the transfer.  A
population margin for the deterministic matrix remains a supplied hypothesis.
-/

namespace MMNNTrain

noncomputable section

/-- The event that the transferred quadratic margin fails for at least one vector. -/
def finiteFiveGramQuadraticMarginBadEvent
    {Ω : Type*} (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (gamma epsilon : ℝ) : Set Ω :=
  {ω | ∃ x : Fin 5 → ℝ,
    dotProduct x (Matrix.mulVec (G ω) x) < (gamma - 5 * epsilon) * dotProduct x x}

/-- Outside the simultaneous entrywise deviation event, the perturbed matrix has the
transferred quadratic lower margin. -/
theorem quadratic_lower_finFive_of_not_mem_finiteFiveGramEntryDeviationBadEvent
    {Ω : Type*} (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ)
    {gamma epsilon : ℝ}
    (hlower : ∀ x, gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec A x))
    (hepsilon : 0 ≤ epsilon) {ω : Ω}
    (hω : ω ∉ finiteFiveGramEntryDeviationBadEvent G A epsilon) (x : Fin 5 → ℝ) :
    (gamma - 5 * epsilon) * dotProduct x x ≤ dotProduct x (Matrix.mulVec (G ω) x) := by
  apply Matrix.quadratic_lower_finFive_of_entrywise_abs_sub_le A (G ω) hlower hepsilon
  exact (not_mem_finiteFiveGramEntryDeviationBadEvent_iff G A epsilon ω).mp hω

/-- A failure of the transferred quadratic margin can only occur on the simultaneous
entrywise deviation event. -/
theorem finiteFiveGramQuadraticMarginBadEvent_subset_entryDeviationBadEvent
    {Ω : Type*} (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ)
    {gamma epsilon : ℝ}
    (hlower : ∀ x, gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec A x))
    (hepsilon : 0 ≤ epsilon) :
    finiteFiveGramQuadraticMarginBadEvent G gamma epsilon ⊆
      finiteFiveGramEntryDeviationBadEvent G A epsilon := by
  intro ω hmargin
  by_contra hω
  rcases hmargin with ⟨x, hx⟩
  exact (not_lt_of_ge
    (quadratic_lower_finFive_of_not_mem_finiteFiveGramEntryDeviationBadEvent G A hlower
      hepsilon hω x)) hx

/-- If the empirical matrix is positive semidefinite, the same good event lower-bounds each
of its Hermitian eigenvalues. -/
theorem eigenvalue_lower_finFive_of_not_mem_finiteFiveGramEntryDeviationBadEvent
    {Ω : Type*} (G : Ω → Matrix (Fin 5) (Fin 5) ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ)
    {gamma epsilon : ℝ}
    (hlower : ∀ x, gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec A x))
    (hepsilon : 0 ≤ epsilon) {ω : Ω}
    (hω : ω ∉ finiteFiveGramEntryDeviationBadEvent G A epsilon) (hG : (G ω).PosSemidef)
    (i : Fin 5) :
    gamma - 5 * epsilon ≤ hG.isHermitian.eigenvalues i := by
  apply Matrix.eigenvalue_lower_finFive_of_entrywise_abs_sub_le A (G ω) hG hlower hepsilon
  exact (not_mem_finiteFiveGramEntryDeviationBadEvent_iff G A epsilon ω).mp hω

end

end MMNNTrain
