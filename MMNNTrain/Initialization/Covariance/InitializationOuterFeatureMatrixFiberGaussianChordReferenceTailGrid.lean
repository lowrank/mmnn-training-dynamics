import MMNNTrain.Initialization.Compression.Spectral.InitializationFiniteSourceGridUnion
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTail

/-!
Finite source-grid union for the reference-centered actual Gaussian-chord
tail.  The pairwise charge is retained literally, together with the explicit
condition that the shared deviation lie below every grid reference value.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The actual Gaussian chord differs from its deterministic reference by more
than the displayed tolerance at some ordered finite source-grid pair. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailSourceGridEvent
    (n r : ℕ) (sites : Finset ℝ) (deviation : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteSourceGridBadEvent sites (fun x (y : sites) ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailEvent n r x y deviation)

/-- The literal reference-centered source-grid event has the double finite sum
of the already proved fixed-pair charges. -/
theorem
    initialization_outerFeatureMatrixFiberGaussianChordReferenceAbsTail_grid_measureReal_le_sum
    {n r : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r)
    (sites : Finset ℝ) (profileEpsilon deviation : ℝ) (hprofileEpsilon : 0 ≤ profileEpsilon)
    (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ sites, ∀ y ∈ sites,
      deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailSourceGridEvent
        n r sites deviation) ≤
      ∑ x ∈ sites, ∑ y : sites,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
          n r x y profileEpsilon deviation := by
  unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailSourceGridEvent
  apply measureReal_finiteSourceGridBadEvent_le_of_site_bounds
    (μ := initializationProbabilitySpace n r) sites
    (fun x (y : sites) ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailEvent n r x y deviation)
    (fun x (y : sites) ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
        n r x y profileEpsilon deviation)
  intro x hx y
  exact initialization_outerFeatureMatrixFiberGaussianChordReferenceAbsTail_measureReal_le
    k hn hr x y profileEpsilon deviation hprofileEpsilon hdeviation
    (hdeviation_lt_reference x hx y y.property)

end

end MMNNTrain
