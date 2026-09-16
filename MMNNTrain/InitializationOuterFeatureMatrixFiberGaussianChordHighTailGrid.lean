import MMNNTrain.InitializationFiniteSourceGridUnion
import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordHighTail

/-!
Finite source-grid union for the actual initialized Gaussian-chord high tail.
The charges remain pair-dependent, so this module does not replace them by a
coarser uniform bound before a later continuum argument requires one.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The event that the actual initialized Gaussian chord exceeds its common
high-tail level at some ordered pair of prescribed source sites. -/
def initializationOuterFeatureMatrixFiberGaussianChordHighTailSourceGridEvent
    (n r : ℕ) (sites : Finset ℝ) (threshold : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteSourceGridBadEvent sites (fun x (y : sites) ↦
    initializationOuterFeatureMatrixFiberGaussianChordHighTailEvent n r x y threshold)

/-- The pair-dependent charge inherited by one source-grid pair from the
reference-profile tail and the conditional Gaussian-tail transfer. -/
def initializationOuterFeatureMatrixFiberGaussianChordHighTailSourceGridCharge
    (n r : ℕ) (sites : Finset ℝ) (epsilon threshold : ℝ) (x : ℝ) (y : sites) : ℝ :=
  2 * Real.exp (-epsilon ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
    boundedIntervalSubgaussianVariance 0 4)) +
    2 * Real.exp ((outerWeightVariance r : ℝ) * threshold / 2) *
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y +
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y epsilon)

/-- The literal actual-chord source-grid high-tail event has the double finite
sum of the proved pairwise profile-reference charges. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordHighTail_sourceGrid_measureReal_le_sum
    (n r : ℕ) (k : Fin n) (sites : Finset ℝ) (hr : 0 < r)
    (epsilon threshold : ℝ) (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordHighTailSourceGridEvent n r sites
        threshold) ≤
      ∑ x ∈ sites, ∑ y,
        initializationOuterFeatureMatrixFiberGaussianChordHighTailSourceGridCharge n r sites epsilon
          threshold x y := by
  unfold initializationOuterFeatureMatrixFiberGaussianChordHighTailSourceGridEvent
  apply measureReal_finiteSourceGridBadEvent_le_of_site_bounds
    (μ := initializationProbabilitySpace n r) sites
    (fun x (y : sites) ↦
      initializationOuterFeatureMatrixFiberGaussianChordHighTailEvent n r x y threshold)
    (initializationOuterFeatureMatrixFiberGaussianChordHighTailSourceGridCharge n r sites epsilon
      threshold)
  intro x hx y
  simpa only [initializationOuterFeatureMatrixFiberGaussianChordHighTailSourceGridCharge] using
    initialization_outerFeatureMatrixFiberGaussianChordHighTail_measureReal_le_reference
      k hr x y epsilon threshold hepsilon

end

end MMNNTrain
