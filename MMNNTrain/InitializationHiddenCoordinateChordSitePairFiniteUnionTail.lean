import MMNNTrain.InitializationFiniteSourceGridUnion
import MMNNTrain.InitializationHiddenCoordinateChordFiniteUnionTail

/-!
Finite source-site-pair union bound for initialized hidden-coordinate chords.

This wraps the existing generic finite-source-grid union interface.  It is a
literal statement about a prescribed finite set of source pairs, with no mesh
coverage, interpolation, continuum, shell, lower-chord, or adaptive claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- The bad event that some ordered pair from a prescribed finite source set
has a large initialized hidden-coordinate chord on some hidden row. -/
def initializationHiddenCoordinateChordSitePairAbsTailEvent
    (n r : ℕ) (sites : Finset ℝ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteSourceGridBadEvent sites (fun x (y : sites) =>
    initializationHiddenCoordinateChordRowsAbsTailEvent n r x y ε)

/-- The prescribed finite source-pair event has the literal double sum of
the row-union Gaussian chord tails. -/
theorem initialization_hiddenCoordinateChordSitePair_absTail_measure_le_sum
    (n r : ℕ) (sites : Finset ℝ) (hn : n ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationHiddenCoordinateChordSitePairAbsTailEvent n r sites ε) ≤
      ∑ _x ∈ sites, ∑ _y : sites,
        2 * (r : ℝ) * Real.exp (-ε ^ 2 /
          (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
  apply measureReal_finiteSourceGridBadEvent_le_of_site_bounds
    (μ := initializationProbabilitySpace n r) sites
    (fun x (y : sites) =>
      initializationHiddenCoordinateChordRowsAbsTailEvent n r x y ε)
    (fun _x _y => 2 * (r : ℝ) * Real.exp (-ε ^ 2 /
      (2 * ((4 / 3 : ℝ≥0) : ℝ))))
  intro x hx y
  exact initialization_hiddenCoordinateChordRows_absTail_measure_le
    n r x y hn hε

/-- Collapsing the literal finite source-pair sum gives the `sites.card^2`
prefactor. -/
theorem initialization_hiddenCoordinateChordSitePair_absTail_measure_le
    (n r : ℕ) (sites : Finset ℝ) (hn : n ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationHiddenCoordinateChordSitePairAbsTailEvent n r sites ε) ≤
      2 * (r : ℝ) * (sites.card : ℝ) ^ 2 * Real.exp (-ε ^ 2 /
        (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationHiddenCoordinateChordSitePairAbsTailEvent n r sites ε) ≤
        ∑ _x ∈ sites, ∑ _y : sites,
          2 * (r : ℝ) * Real.exp (-ε ^ 2 /
            (2 * ((4 / 3 : ℝ≥0) : ℝ))) :=
      initialization_hiddenCoordinateChordSitePair_absTail_measure_le_sum
        n r sites hn hε
    _ = 2 * (r : ℝ) * (sites.card : ℝ) ^ 2 * Real.exp (-ε ^ 2 /
        (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul]
      ring

end

end MMNNTrain
