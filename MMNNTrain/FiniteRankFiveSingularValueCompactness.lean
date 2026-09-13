import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Topology.Order.Compact

/-!
The compactness half of a uniform fifth-singular-value margin.

Mathlib's singular-value API does not currently provide continuity or a
perturbation estimate for `LinearMap.singularValues`.  Accordingly, the
continuity of the scalar fifth singular value is an explicit hypothesis here.
-/

namespace MMNNTrain

noncomputable section

/-- A positive continuous fifth singular value has a positive uniform lower
bound on a nonempty compact parameter set. -/
theorem exists_pos_uniform_fifth_singularValue_lower_bound_of_isCompact
    {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Set X) (hK : IsCompact K) (hKne : K.Nonempty) (H : X → E →ₗ[ℝ] F)
    (hcontinuous : ContinuousOn (fun x ↦ (H x).singularValues 4) K)
    (hpositive : ∀ x ∈ K, 0 < (H x).singularValues 4) :
    ∃ σ > 0, ∀ x ∈ K, σ ≤ (H x).singularValues 4 := by
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn hKne hcontinuous
  exact ⟨(H x).singularValues 4, hpositive x hxK, fun y hy ↦ hmin hy⟩

end

end MMNNTrain
