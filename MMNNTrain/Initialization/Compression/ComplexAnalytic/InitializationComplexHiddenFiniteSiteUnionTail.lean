import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenFixedPointTail

/-!
Finite simultaneous tail bound for centred complex hidden coordinates at a
deterministic finite collection of complex sites.  This is just the literal
finite union of the fixed-site, fixed-row norm tails; it does not turn the
sites into a circle or disk supremum.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The event that a centred complex hidden coordinate exceeds `ε` at one
hidden row and one site of a deterministic finite complex set. -/
def initializationCenteredComplexHiddenFiniteSiteNormTailEvent {n r : ℕ}
    (fixed : FixedParameters n r) (sites : Finset ℂ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ ζ ∈ sites, ⋃ i : Fin r,
    {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖}

/-- Membership in the finite-site event has a literal witness site and hidden
row. -/
theorem mem_initializationCenteredComplexHiddenFiniteSiteNormTailEvent_iff
    {n r : ℕ} (fixed : FixedParameters n r) (sites : Finset ℂ) (ε : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    z ∈ initializationCenteredComplexHiddenFiniteSiteNormTailEvent fixed sites ε ↔
      ∃ ζ ∈ sites, ∃ i : Fin r,
        ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖ := by
  simp only [initializationCenteredComplexHiddenFiniteSiteNormTailEvent,
    mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, hζ, i, htail⟩
    exact ⟨ζ, hζ, i, htail⟩
  · rintro ⟨ζ, hζ, i, htail⟩
    exact ⟨ζ, hζ, i, htail⟩

/-- A deterministic finite collection of complex sites and hidden rows costs
the literal sum of the fixed-site complex-norm tail bounds.  The exact real
and imaginary variance proxies are retained at each site. -/
theorem initialization_centeredComplexHiddenFiniteSiteNormTail_measure_le
    {n r : ℕ} (fixed : FixedParameters n r) (sites : Finset ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationCenteredComplexHiddenFiniteSiteNormTailEvent fixed sites ε) ≤
      ∑ ζ ∈ sites, ∑ _ : Fin r,
        (2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexHiddenRealVarianceProxy fixed ζ : ℝ))) +
        2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexHiddenImagVarianceProxy fixed ζ : ℝ)))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationCenteredComplexHiddenFiniteSiteNormTailEvent fixed sites ε) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ ζ ∈ sites, ⋃ i : Fin r,
          {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖}) := rfl
    _ ≤ ∑ ζ ∈ sites, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (⋃ i : Fin r,
          {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖}) :=
      measureReal_biUnion_finset_le sites (fun ζ => ⋃ i : Fin r,
        {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖})
    _ ≤ ∑ ζ ∈ sites, ∑ i : Fin r,
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖} := by
      apply Finset.sum_le_sum
      intro ζ hζ
      exact measureReal_iUnion_fintype_le (fun i : Fin r =>
        {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖})
    _ ≤ ∑ ζ ∈ sites, ∑ _ : Fin r,
        (2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexHiddenRealVarianceProxy fixed ζ : ℝ))) +
        2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (complexHiddenImagVarianceProxy fixed ζ : ℝ)))) := by
      apply Finset.sum_le_sum
      intro ζ hζ
      apply Finset.sum_le_sum
      intro i hi
      exact initialization_centeredComplexHiddenCoordinate_norm_tail_measure_le fixed i ζ hε

end

end MMNNTrain
