import MMNNTrain.InitializationFiniteSourceGridUnion
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordLowTail

/-!
Finite source-grid union for the actual initialized Gaussian-chord lower tail.

The unconditional pointwise charge is common to every ordered source pair, so
the finite-grid bookkeeping remains a literal double sum.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The actual initialized Gaussian chord falls below its energy level at
some ordered pair of prescribed source sites. -/
def initializationOuterFeatureMatrixFiberGaussianChordLowTailSourceGridEvent
    (n r : ℕ) (sites : Finset ℝ) (threshold : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteSourceGridBadEvent sites (fun x (y : sites) ↦
    initializationOuterFeatureMatrixFiberGaussianChordLowTailEvent n r x y threshold)

/-- The literal low-tail source-grid event has the double finite sum of the
uniform fixed-pair charges. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordLowTail_sourceGrid_measureReal_le_sum
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r) (sites : Finset ℝ) (threshold : ℝ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordLowTailSourceGridEvent n r sites
        threshold) ≤
      ∑ _x ∈ sites, ∑ _y : sites,
        Real.exp (-threshold / 4) *
          ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹ := by
  unfold initializationOuterFeatureMatrixFiberGaussianChordLowTailSourceGridEvent
  apply measureReal_finiteSourceGridBadEvent_le_of_site_bounds
    (μ := initializationProbabilitySpace n r) sites
    (fun x (y : sites) ↦
      initializationOuterFeatureMatrixFiberGaussianChordLowTailEvent n r x y threshold)
    (fun _x _y ↦ Real.exp (-threshold / 4) *
      ∏ _ : Fin r, (Real.sqrt (1 / 3 : ℝ))⁻¹)
  intro x hx y
  exact initialization_outerFeatureMatrixFiberGaussianChordLowTail_measureReal_le
    hn hr x y threshold

end

end MMNNTrain
