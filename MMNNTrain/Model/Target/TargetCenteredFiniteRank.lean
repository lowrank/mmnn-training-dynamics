import MMNNTrain.Model.Target.TargetCenteredCoordinateCoercivity

/-!
Finite-rank bookkeeping for the actual target subspace in centered
coordinates.  This is deterministic target-space algebra only and makes no
claim about MMNN covariance or a ridge operator.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The centered coordinate family has exactly the advertised two-element
range. -/
theorem range_centeredTargetL2Basis (target : RealTrigPolynomial) :
    Set.range target.centeredTargetL2Basis = {oneL2, target.centeredTargetL2} := by
  ext f
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [centeredTargetL2Basis]
  · intro hf
    rcases hf with rfl | rfl
    · exact ⟨0, by simp [centeredTargetL2Basis]⟩
    · exact ⟨1, by simp [centeredTargetL2Basis]⟩

/-- Every member of the actual target space has a literal constant/centered
two-coordinate synthesis representation. -/
theorem exists_centeredTargetL2Synthesis_eq_of_mem
    (target : RealTrigPolynomial) {f : Lp ℝ 2 normalizedIntervalMeasure}
    (hf : f ∈ target.targetL2Subspace) :
    ∃ a b : ℝ, target.centeredTargetL2Synthesis a b = f := by
  rw [target.targetL2Subspace_eq_span_oneL2_centeredTargetL2] at hf
  rcases Submodule.mem_span_pair.mp hf with ⟨a, b, hab⟩
  exact ⟨a, b, by simpa [centeredTargetL2Synthesis] using hab⟩

/-- The actual target subspace has rank at most its two centered coordinates.
This reuses Mathlib's finite-range rank bound rather than reproving it. -/
theorem finrank_targetL2Subspace_le_two_centered
    (target : RealTrigPolynomial) :
    Module.finrank ℝ target.targetL2Subspace ≤ 2 := by
  rw [target.targetL2Subspace_eq_span_oneL2_centeredTargetL2,
    ← target.range_centeredTargetL2Basis]
  change (Set.range target.centeredTargetL2Basis).finrank ℝ ≤ 2
  simpa using finrank_range_le_card target.centeredTargetL2Basis

end RealTrigPolynomial

end

end MMNNTrain
