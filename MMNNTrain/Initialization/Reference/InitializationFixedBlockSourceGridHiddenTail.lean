import MMNNTrain.Initialization.Compression.Spectral.InitializationFiniteSourceGridUnion
import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenTaylorFixedPointTail

/-!
Finite source-grid/row/order Gaussian tails for positive derivatives of the
initialized hidden coordinates at a deterministic fixed block.  This is only
a finite union bound.  In particular it neither controls points between the
grid sites nor supplies a complex or outer-layer estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The bad event that a selected positive hidden derivative exceeds `ε` at
one site of a deterministic finite source grid. -/
def fixedBlockSourceGridHiddenTaylorDerivativeAbsTailEvent {n r : ℕ}
    (fixed : FixedParameters n r) (sites : Finset ℝ) (orders : Finset ℕ)
    (ε : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  finiteSourceGridBadEvent sites (fun (t : ℝ) (q : Fin r × {m // m ∈ orders}) =>
    {z | ε ≤ |iteratedDerivWithin q.2
      (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 q.1))
      (Icc 0 1) t|})

/-- A deterministic finite source grid costs the literal sum of the
fixed-point row/order Gaussian tails.  The site-membership hypothesis is used
only to apply the pointwise derivative identity; no interpolation between
sites is claimed. -/
theorem initialization_fixedBlockSourceGridHiddenTaylorDerivative_absTail_measureReal_le
    {n r : ℕ} (fixed : FixedParameters n r) (sites : Finset ℝ) (orders : Finset ℕ)
    (hsites : ∀ t ∈ sites, t ∈ Icc (0 : ℝ) 1)
    (horders : ∀ m ∈ orders, 0 < m) (hn : n ≠ 0)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (fixedBlockSourceGridHiddenTaylorDerivativeAbsTailEvent fixed sites orders ε) ≤
      ∑ t ∈ sites, ∑ q : Fin r × {m // m ∈ orders},
        2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (q.2 : ℕ) / 3))) := by
  apply measureReal_finiteSourceGridBadEvent_le_of_site_bounds
    (μ := initializationProbabilitySpace n r) sites
    (fun (t : ℝ) (q : Fin r × {m // m ∈ orders}) =>
      {z | ε ≤ |iteratedDerivWithin q.2
        (sourceTaylorRescaled (hiddenCoordinate fixed (decodeInitialization z).2 q.1))
        (Icc 0 1) t|})
    (fun _t q => 2 * Real.exp (-ε ^ 2 / (2 * ((4 : ℝ) ^ (q.2 : ℕ) / 3))) )
  intro t ht q
  exact initialization_sourceRescaledHiddenTaylorDerivativeAt_absTail_measure_le_four_pow_div_three
    fixed q.1 q.2 (horders q.2 q.2.2) t (hsites t ht) hn hfrequency hε

end

end MMNNTrain
