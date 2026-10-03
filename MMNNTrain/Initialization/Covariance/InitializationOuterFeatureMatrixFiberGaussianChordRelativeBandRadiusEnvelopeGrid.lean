import MMNNTrain.Initialization.Compression.Spectral.InitializationFiniteSourceGridUnion
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusEnvelope
import MMNNTrain.Model.MathematicalAdapters.CompactifiedChordFiniteGrid

/-!
Finite source-grid union for the rank-calibrated relative Gaussian-chord tail.

The radius exception has already been removed pointwise.  This module only
applies the existing finite-union interface, retaining the explicit two-term
charge until a later mesh and covariance calibration selects its parameters.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The rank-calibrated fixed-pair charge: the variance-free relative-band
Chernoff term plus the common-block profile Hoeffding term. -/
def initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
    (n r : ℕ) (delta eta : ℝ) : ℝ :=
  uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta +
    2 * Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
      boundedIntervalSubgaussianVariance 0 4))

/-- The rank-calibrated reference-tail event at some ordered finite source
pair. -/
def initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent
    (n r : ℕ) (sites : Finset ℝ) (delta eta : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  finiteSourceGridBadEvent sites (fun x (y : sites) ↦
    {z | 2 * delta / 9 +
      initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta <
      |outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|})

/-- The rank-calibrated relative-band reference tail has the literal ordered
source-grid sum of its universal Chernoff and profile Hoeffding charges. -/
theorem initialization_relativeBandReferenceTail_grid_measureReal_le_sum
    {n r : ℕ} (k : Fin n) (hr : 0 < r) (sites : Finset ℝ) (delta eta : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent
        n r sites delta eta) ≤
      ∑ _x ∈ sites, ∑ _y : sites,
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta := by
  unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent
  apply measureReal_finiteSourceGridBadEvent_le_of_site_bounds
    (μ := initializationProbabilitySpace n r) sites
    (fun x (y : sites) ↦
      {z | 2 * delta / 9 +
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta <
        |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|})
    (fun _ _ ↦
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
        n r delta eta)
  intro x hx y
  simpa only [initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge]
    using
      initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_referenceTail_le_of_rank
      k hr x y delta eta hdelta hdelta_lt_one hdelta_rank heta

/-- Collapsing the constant pointwise charge gives the square of the source
grid cardinality. -/
theorem initialization_relativeBandReferenceTail_grid_measureReal_le
    {n r : ℕ} (k : Fin n) (hr : 0 < r) (sites : Finset ℝ) (delta eta : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent
        n r sites delta eta) ≤
      (sites.card : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent
          n r sites delta eta) ≤
        ∑ _x ∈ sites, ∑ _y : sites,
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta :=
      initialization_relativeBandReferenceTail_grid_measureReal_le_sum
        k hr sites delta eta hdelta hdelta_lt_one hdelta_rank heta
    _ = (sites.card : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring

/-- On a positive-resolution compactified mesh, the tail costs `(N + 1)^2`
copies of the same two-term fixed-pair charge. -/
theorem initialization_relativeBandReferenceTail_compactifiedGrid_measureReal_le
    {n r N : ℕ} (k : Fin n) (hr : 0 < r) (delta eta : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta) (hN : 0 < N) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent
        n r (compactifiedChordSourceGrid N) delta eta) ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta := by
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailSourceGridEvent
          n r (compactifiedChordSourceGrid N) delta eta) ≤
        ((compactifiedChordSourceGrid N).card : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta :=
      initialization_relativeBandReferenceTail_grid_measureReal_le
        k hr (compactifiedChordSourceGrid N) delta eta hdelta hdelta_lt_one hdelta_rank heta
    _ = ((N + 1 : ℕ) : ℝ) ^ 2 *
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
          n r delta eta := by
      rw [card_compactifiedChordSourceGrid hN]

end

end MMNNTrain
