import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendrePolynomialL2Span
import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreHilbertProjection

/-!
Linear assembly of scalar polynomial candidates into the finite Hilbert
shifted-Legendre subspace.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Linear injection of one scalar `L²` field into an output/response
component of the finite Hilbert field. -/
noncomputable def shiftedLegendreHilbertSingleLinearMap {r : ℕ}
    (q : Option (Fin r)) :
    Lp ℝ 2 normalizedIntervalMeasure →ₗ[ℝ] InitialAmplitudeL2HilbertField r :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    (LinearMap.single ℝ (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) q)

/-- The linear injection is the existing `PiLp.single` constructor. -/
theorem shiftedLegendreHilbertSingleLinearMap_apply {r : ℕ}
    (q : Option (Fin r)) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    shiftedLegendreHilbertSingleLinearMap q f = PiLp.single 2 q f := by
  rfl

private theorem map_shiftedLegendreL2Subspace_le_shiftedLegendreL2HilbertSubspace
    {r M : ℕ} (q : Option (Fin r)) :
    (shiftedLegendreL2Subspace M).map (shiftedLegendreHilbertSingleLinearMap q) ≤
      shiftedLegendreL2HilbertSubspace r M := by
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.mpr ?_
  rintro f ⟨j, rfl⟩
  change shiftedLegendreHilbertSingleLinearMap q (shiftedLegendreTests M j) ∈
    shiftedLegendreL2HilbertSubspace r M
  rw [shiftedLegendreHilbertSingleLinearMap_apply]
  simpa [shiftedLegendreHilbertGenerator, shiftedLegendreTests] using
    shiftedLegendreHilbertGenerator_mem_shiftedLegendreL2HilbertSubspace r M (q, j)

/-- A scalar shifted-Legendre member remains in the finite Hilbert
shifted-Legendre subspace after injection into any component. -/
theorem shiftedLegendreHilbertSingleLinearMap_mem_shiftedLegendreL2HilbertSubspace
    {r M : ℕ} (q : Option (Fin r)) (f : Lp ℝ 2 normalizedIntervalMeasure)
    (hf : f ∈ shiftedLegendreL2Subspace M) :
    shiftedLegendreHilbertSingleLinearMap q f ∈ shiftedLegendreL2HilbertSubspace r M := by
  apply map_shiftedLegendreL2Subspace_le_shiftedLegendreL2HilbertSubspace q
  exact ⟨f, hf, rfl⟩

/-- Assemble a degree-bounded polynomial candidate in every output/response
component into the exact finite Hilbert shifted-Legendre subspace. -/
theorem sum_shiftedLegendreHilbertSingleLinearMap_sourcePolynomialTestL2_mem
    {r M : ℕ} (p : Option (Fin r) → Polynomial ℝ)
    (hp : ∀ q, p q ∈ Polynomial.degreeLE ℝ M) :
    (∑ q, shiftedLegendreHilbertSingleLinearMap q (sourcePolynomialTestL2 (p q))) ∈
      shiftedLegendreL2HilbertSubspace r M := by
  apply Submodule.sum_mem
  intro q _
  apply shiftedLegendreHilbertSingleLinearMap_mem_shiftedLegendreL2HilbertSubspace
  exact sourcePolynomialTestL2_mem_shiftedLegendreL2Subspace_of_mem_degreeLE (hp q)

end

end MMNNTrain
