import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveGramMarginEvent

/-!
Dynamic-center entrywise transfer for real `5 × 5` Gram matrices.

The center matrix may depend on the sample.  Every population lower margin is
an explicit pointwise hypothesis, so this module introduces no analytic or
probabilistic assertion.
-/

namespace MMNNTrain

noncomputable section

/-- The bad event that a random `5 × 5` matrix deviates entrywise from its dynamic center. -/
def finiteFiveDynamicGramEntryDeviationBadEvent
    {Ω : Type*} (G A : Ω → Matrix (Fin 5) (Fin 5) ℝ) (epsilon : ℝ) : Set Ω :=
  finiteFiveEntryBadEvent fun i j ↦ {ω | epsilon < |G ω i j - A ω i j|}

/-- Outside the dynamic entrywise bad event, every entry lies within `epsilon`. -/
theorem not_mem_finiteFiveDynamicGramEntryDeviationBadEvent_iff
    {Ω : Type*} (G A : Ω → Matrix (Fin 5) (Fin 5) ℝ) (epsilon : ℝ) (ω : Ω) :
    ω ∉ finiteFiveDynamicGramEntryDeviationBadEvent G A epsilon ↔
      ∀ i j, |G ω i j - A ω i j| ≤ epsilon := by
  simp only [finiteFiveDynamicGramEntryDeviationBadEvent, finiteFiveEntryBadEvent,
    Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt]

/-- A pointwise lower margin for a dynamic center transfers outside its entrywise bad event. -/
theorem quadratic_lower_finFive_of_not_mem_finiteFiveDynamicGramEntryDeviationBadEvent
    {Ω : Type*} (G A : Ω → Matrix (Fin 5) (Fin 5) ℝ) {gamma epsilon : ℝ} {ω : Ω}
    (hlower : ∀ x, gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec (A ω) x))
    (hepsilon : 0 ≤ epsilon)
    (hω : ω ∉ finiteFiveDynamicGramEntryDeviationBadEvent G A epsilon) (x : Fin 5 → ℝ) :
    (gamma - 5 * epsilon) * dotProduct x x ≤ dotProduct x (Matrix.mulVec (G ω) x) := by
  apply Matrix.quadratic_lower_finFive_of_entrywise_abs_sub_le (A ω) (G ω) hlower hepsilon
  exact (not_mem_finiteFiveDynamicGramEntryDeviationBadEvent_iff G A epsilon ω).mp hω

/-- On an event carrying the dynamic-center margin, a transferred-margin failure is entrywise. -/
theorem finiteFiveGramQuadraticMarginBadEvent_inter_subset_dynamicEntryDeviationBadEvent
    {Ω : Type*} (G A : Ω → Matrix (Fin 5) (Fin 5) ℝ) (E : Set Ω) {gamma epsilon : ℝ}
    (hlower : ∀ ω ∈ E, ∀ x,
      gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec (A ω) x))
    (hepsilon : 0 ≤ epsilon) :
    finiteFiveGramQuadraticMarginBadEvent G gamma epsilon ∩ E ⊆
      finiteFiveDynamicGramEntryDeviationBadEvent G A epsilon := by
  intro ω hω
  by_contra hdeviation
  rcases hω.1 with ⟨x, hx⟩
  exact (not_lt_of_ge
    (quadratic_lower_finFive_of_not_mem_finiteFiveDynamicGramEntryDeviationBadEvent G A
      (hlower ω hω.2) hepsilon hdeviation x)) hx

/-- A dynamic-center margin holding at every sample gives an unconditional event containment. -/
theorem finiteFiveGramQuadraticMarginBadEvent_subset_dynamicEntryDeviationBadEvent
    {Ω : Type*} (G A : Ω → Matrix (Fin 5) (Fin 5) ℝ) {gamma epsilon : ℝ}
    (hlower : ∀ ω x, gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec (A ω) x))
    (hepsilon : 0 ≤ epsilon) :
    finiteFiveGramQuadraticMarginBadEvent G gamma epsilon ⊆
      finiteFiveDynamicGramEntryDeviationBadEvent G A epsilon := by
  intro ω hω
  exact
    finiteFiveGramQuadraticMarginBadEvent_inter_subset_dynamicEntryDeviationBadEvent G A Set.univ
      (fun ω _ x ↦ hlower ω x) hepsilon ⟨hω, Set.mem_univ ω⟩

/-- Under positive semidefiniteness, the same dynamic good event lower-bounds every eigenvalue. -/
theorem eigenvalue_lower_finFive_of_not_mem_finiteFiveDynamicGramEntryDeviationBadEvent
    {Ω : Type*} (G A : Ω → Matrix (Fin 5) (Fin 5) ℝ) {gamma epsilon : ℝ} {ω : Ω}
    (hlower : ∀ x, gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec (A ω) x))
    (hepsilon : 0 ≤ epsilon)
    (hω : ω ∉ finiteFiveDynamicGramEntryDeviationBadEvent G A epsilon) (hG : (G ω).PosSemidef)
    (i : Fin 5) :
    gamma - 5 * epsilon ≤ hG.isHermitian.eigenvalues i := by
  apply Matrix.eigenvalue_lower_finFive_of_entrywise_abs_sub_le (A ω) (G ω) hG hlower hepsilon
  exact (not_mem_finiteFiveDynamicGramEntryDeviationBadEvent_iff G A epsilon ω).mp hω

end

end MMNNTrain
