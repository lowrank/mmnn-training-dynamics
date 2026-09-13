import MMNNTrain.InitializationShiftedLegendreL2Projection
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
Finite unit nets in finite-dimensional Hilbert spaces.

The finite-dimensional shifted-Legendre subspace, unlike the ambient `L²`
space, has compact unit sphere.  This file uses Mathlib compactness to obtain
a finite net, without asserting an entropy/cardinality bound.
-/

namespace MMNNTrain

noncomputable section

universe u

/-- Every finite-dimensional real Hilbert space has a finite unit `delta`-net
for positive `delta`. -/
theorem exists_finite_unit_net_of_finite_dimensional
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ (ι : Type u) (_ : Fintype ι) (net : ι → E),
      (∀ i, ‖net i‖ = 1) ∧
      ∀ f : E, ‖f‖ = 1 → ∃ i, ‖f - net i‖ ≤ delta := by
  classical
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨t, htsphere, htfinite, hcover⟩ :=
    (isCompact_sphere (0 : E) 1).finite_cover_balls hdelta
  let _ : Fintype {x : E // x ∈ t} := htfinite.fintype
  refine ⟨{x : E // x ∈ t}, inferInstance, fun x ↦ x.1, ?_, ?_⟩
  · intro x
    simpa only [Metric.mem_sphere, dist_zero_right] using htsphere x.2
  · intro f hf
    have hfsphere : f ∈ Metric.sphere (0 : E) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hf
    obtain ⟨x, hxt, hfx⟩ := Set.mem_iUnion₂.1 (hcover hfsphere)
    refine ⟨⟨x, hxt⟩, ?_⟩
    change dist f x < delta at hfx
    simpa only [dist_eq_norm] using hfx.le

/-- The scalar shifted-Legendre `L²` subspace has a finite unit net at every
positive radius. -/
theorem exists_finite_unit_net_shiftedLegendreL2Subspace
    (M : ℕ) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ (ι : Type) (_ : Fintype ι) (net : ι → shiftedLegendreL2Subspace M),
      (∀ i, ‖net i‖ = 1) ∧
      ∀ f : shiftedLegendreL2Subspace M, ‖f‖ = 1 → ∃ i, ‖f - net i‖ ≤ delta := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2Subspace M) :=
    finiteDimensional_shiftedLegendreL2Subspace M
  exact exists_finite_unit_net_of_finite_dimensional delta hdelta

end

end MMNNTrain
