import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeL2HilbertFields
import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreL2Projection
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
The genuine finite Hilbert-space shifted-Legendre compression of the
initialized amplitude field.  It has the source coefficient count in `L²`;
the separate analytic task is to prove the manuscript's `H^10` tail estimate
for this projection.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The componentwise shifted-Legendre generators in the finite Hilbert
direct sum of output and hidden-response `L²` fields. -/
def shiftedLegendreHilbertGenerator (r M : ℕ) :
    Option (Fin r) × Fin (M + 1) → InitialAmplitudeL2HilbertField r :=
  fun q => PiLp.single 2 q.1 (shiftedLegendreTestL2 q.2)

/-- The finite componentwise shifted-Legendre subspace of the Hilbert field
space. -/
def shiftedLegendreL2HilbertSubspace (r M : ℕ) :
    Submodule ℝ (InitialAmplitudeL2HilbertField r) :=
  Submodule.span ℝ (Set.range (shiftedLegendreHilbertGenerator r M))

/-- Each coordinate-injected shifted-Legendre test belongs to the finite
Hilbert subspace. -/
theorem shiftedLegendreHilbertGenerator_mem_shiftedLegendreL2HilbertSubspace
    (r M : ℕ) (q : Option (Fin r) × Fin (M + 1)) :
    shiftedLegendreHilbertGenerator r M q ∈ shiftedLegendreL2HilbertSubspace r M :=
  Submodule.subset_span ⟨q, rfl⟩

/-- The Hilbert shifted-Legendre subspace is finite-dimensional. -/
theorem finiteDimensional_shiftedLegendreL2HilbertSubspace (r M : ℕ) :
    FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
  FiniteDimensional.span_of_finite ℝ
    (Set.finite_range (shiftedLegendreHilbertGenerator r M))

/-- The finite Hilbert subspace carries its standard Borel measurable
structure.  This is deliberately installed only after replacing the raw
sup-norm product by the genuine finite Hilbert direct sum. -/
noncomputable instance shiftedLegendreL2HilbertSubspaceMeasurableSpace (r M : ℕ) :
    MeasurableSpace (shiftedLegendreL2HilbertSubspace r M) :=
  borel _

/-- The finite Hilbert subspace uses the Borel sigma-algebra of its induced
topology. -/
noncomputable instance shiftedLegendreL2HilbertSubspaceBorelSpace (r M : ℕ) :
    BorelSpace (shiftedLegendreL2HilbertSubspace r M) where
  measurable_eq := rfl

/-- The componentwise finite Hilbert subspace has at most the source count
`(r + 1) * (M + 1)`. -/
theorem finrank_shiftedLegendreL2HilbertSubspace_le (r M : ℕ) :
    Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M) ≤ (r + 1) * (M + 1) := by
  change (Set.range (shiftedLegendreHilbertGenerator r M)).finrank ℝ ≤
    (r + 1) * (M + 1)
  simpa using (finrank_range_le_card (shiftedLegendreHilbertGenerator r M))

/-- Orthogonally project a Hilbert field onto the finite componentwise
shifted-Legendre subspace. -/
noncomputable def shiftedLegendreL2HilbertProjection (r M : ℕ) :
    InitialAmplitudeL2HilbertField r →L[ℝ] shiftedLegendreL2HilbertSubspace r M := by
  letI : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  letI : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
    FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)
  exact (shiftedLegendreL2HilbertSubspace r M).orthogonalProjectionOnto

/-- The same projection as a Hilbert-field endomorphism. -/
noncomputable def shiftedLegendreL2HilbertStarProjection (r M : ℕ) :
    InitialAmplitudeL2HilbertField r →L[ℝ] InitialAmplitudeL2HilbertField r := by
  letI : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  letI : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
    FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)
  exact (shiftedLegendreL2HilbertSubspace r M).starProjection

/-- The endomorphism form is the coercion of the subtype-valued Hilbert
projection. -/
theorem shiftedLegendreL2HilbertStarProjection_apply (r M : ℕ)
    (f : InitialAmplitudeL2HilbertField r) :
    shiftedLegendreL2HilbertStarProjection r M f =
      (shiftedLegendreL2HilbertProjection r M f : InitialAmplitudeL2HilbertField r) := by
  rfl

/-- The Hilbert shifted-Legendre projector has exactly its designated finite
subspace as range. -/
theorem range_shiftedLegendreL2HilbertStarProjection (r M : ℕ) :
    LinearMap.range (shiftedLegendreL2HilbertStarProjection r M).toLinearMap =
      shiftedLegendreL2HilbertSubspace r M := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  let _ : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
    FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)
  exact Submodule.range_starProjection (shiftedLegendreL2HilbertSubspace r M)

/-- The finite physical-amplitude compression obtained by applying the true
Hilbert shifted-Legendre projector to the initialized field. -/
noncomputable def initialShiftedLegendreL2HilbertCompression {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (Fin n → ℝ) →L[ℝ] shiftedLegendreL2HilbertSubspace r M :=
  (shiftedLegendreL2HilbertProjection r M).comp
    (initialAmplitudeL2HilbertContinuousLinearMap e)

/-- The physical `L²` compression has rank bounded by the source finite
coefficient count.  It is not yet the source's standardized `H^10` operator. -/
theorem finrank_range_initialShiftedLegendreL2HilbertCompression {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (LinearMap.range (initialShiftedLegendreL2HilbertCompression e M).toLinearMap) ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  calc
    Module.finrank ℝ
        (LinearMap.range (initialShiftedLegendreL2HilbertCompression e M).toLinearMap) ≤
      Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M) :=
        Submodule.finrank_le _
    _ ≤ (r + 1) * (M + 1) := finrank_shiftedLegendreL2HilbertSubspace_le r M

/-- The finite Hilbert projection of the initial field is a jointly Gaussian
finite-dimensional image of the physical initialized amplitude vector. -/
theorem initialization_outputAmplitudeVector_hasGaussianLaw_shiftedLegendreL2HilbertCompression
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    HasGaussianLaw (fun z =>
      initialShiftedLegendreL2HilbertCompression e M
        (initializationOutputAmplitudeVector n r z))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) :=
  initialization_outputAmplitudeVector_hasGaussianLaw_map
    (initialShiftedLegendreL2HilbertCompression e M)

end

end MMNNTrain
