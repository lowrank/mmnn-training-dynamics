import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreHilbertProjection
import MMNNTrain.Initialization.SourceOutput.InitializationSourceCoordinateGramRidge
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeSourceGram
import MMNNTrain.Initialization.Compression.Spectral.InitializationCompressedSourceGramMeasurability
import MMNNTrain.Scaffold.LinearAlgebra.FiniteMatrixGramProjector
import Mathlib.Analysis.CStarAlgebra.Module.Defs

/-!
An orthonormal coordinate system for the fixed finite shifted-Legendre
Hilbert subspace.  It avoids a separate proof that the concrete generator
family is orthonormal: every chosen basis vector is instead recorded as a
finite linear combination of those generators.  Later measurability work can
therefore reduce its coordinates to the existing measurable test integrals.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A deterministic orthonormal basis of the fixed finite componentwise
shifted-Legendre Hilbert subspace. -/
noncomputable def shiftedLegendreHilbertOrthonormalBasis (r M : ℕ) :
    OrthonormalBasis
      (Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M)))
      ℝ (shiftedLegendreL2HilbertSubspace r M) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact stdOrthonormalBasis ℝ (shiftedLegendreL2HilbertSubspace r M)

/-- Fixed generator coordinates of one vector of the chosen orthonormal
basis.  The coordinates are noncomputable but depend only on `r`, `M`, and
the basis index, never on the initialization environment. -/
noncomputable def shiftedLegendreHilbertOrthonormalBasisCoefficient
    (r M : ℕ) (i : Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M))) :
    (Option (Fin r) × Fin (M + 1)) → ℝ :=
  Classical.choose <|
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (by
      simpa only [shiftedLegendreL2HilbertSubspace] using
        (shiftedLegendreHilbertOrthonormalBasis r M i).property)

/-- Every chosen orthonormal coordinate vector is the corresponding finite
linear combination of the original componentwise shifted-Legendre generators. -/
theorem shiftedLegendreHilbertOrthonormalBasisCoefficient_sum
    (r M : ℕ) (i : Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M))) :
    ∑ q, shiftedLegendreHilbertOrthonormalBasisCoefficient r M i q •
      shiftedLegendreHilbertGenerator r M q =
      (shiftedLegendreHilbertOrthonormalBasis r M i : InitialAmplitudeL2HilbertField r) := by
  unfold shiftedLegendreHilbertOrthonormalBasisCoefficient
  exact Classical.choose_spec <|
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (by
      simpa only [shiftedLegendreL2HilbertSubspace] using
        (shiftedLegendreHilbertOrthonormalBasis r M i).property)

/-- Pairing one original componentwise shifted-Legendre generator with a
normalized source column is exactly its pre-existing measurable analysis
coefficient. -/
theorem inner_shiftedLegendreHilbertGenerator_sourceColumn_eq_analysisCoefficient
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (q : Option (Fin r) × Fin (M + 1)) (k : Fin n) :
    inner ℝ (shiftedLegendreHilbertGenerator r M q)
      (sourceInitialAmplitudeCoordinateGramColumn e k) =
      sourceShiftedLegendreAnalysisCoefficient e q.1 q.2 k := by
  unfold shiftedLegendreHilbertGenerator
  rw [PiLp.inner_apply, Finset.sum_eq_single q.1]
  · rw [PiLp.single_eq_same]
    change inner ℝ (shiftedLegendreTestL2 q.2)
      (sourceInitialAmplitudeCoordinateGramColumn e k q.1) = _
    rw [MeasureTheory.L2.inner_def, sourceShiftedLegendreAnalysisCoefficient]
    apply integral_congr_ae
    filter_upwards [shiftedLegendreTestL2_coeFn_ae q.2,
      sourceInitialAmplitudeCoordinateGramColumn_coeFn_ae e k q.1] with x htest hcolumn
    rw [htest, hcolumn, Real.inner_apply]
    ring
  · intro q' _ hq'
    rw [PiLp.single_eq_of_ne 2 hq' _, inner_zero_left]
  · simp

/-- The coordinate of a normalized source column along one deterministic
orthonormal basis vector of the finite shifted-Legendre subspace. -/
noncomputable def sourceShiftedLegendreHilbertOrthonormalCoordinate
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (i : Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M)))
    (k : Fin n) : ℝ :=
  inner ℝ (shiftedLegendreHilbertOrthonormalBasis r M i : InitialAmplitudeL2HilbertField r)
    (sourceInitialAmplitudeCoordinateGramColumn e k)

/-- Every deterministic orthonormal coordinate is a fixed finite linear
combination of the measurable shifted-Legendre analysis coefficients. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinate_eq_sum_analysis
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (i : Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M)))
    (k : Fin n) :
    sourceShiftedLegendreHilbertOrthonormalCoordinate e M i k =
      ∑ q, shiftedLegendreHilbertOrthonormalBasisCoefficient r M i q *
        sourceShiftedLegendreAnalysisCoefficient e q.1 q.2 k := by
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinate
  rw [← shiftedLegendreHilbertOrthonormalBasisCoefficient_sum r M i]
  rw [sum_inner]
  simp only [inner_smul_left, starRingEnd_apply, star_trivial]
  apply Finset.sum_congr rfl
  intro q _
  rw [inner_shiftedLegendreHilbertGenerator_sourceColumn_eq_analysisCoefficient]

/-- The finite source-column coordinate along every fixed orthonormal basis
vector is measurable in the complementary initialization environment. -/
theorem measurable_sourceShiftedLegendreHilbertOrthonormalCoordinate
    {n r : ℕ} (M : ℕ)
    (i : Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M))) (k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceShiftedLegendreHilbertOrthonormalCoordinate e M i k) := by
  have hformula : (fun e : NonAmplitudeEnvironment n r ↦
      sourceShiftedLegendreHilbertOrthonormalCoordinate e M i k) =
      fun e ↦ ∑ q, shiftedLegendreHilbertOrthonormalBasisCoefficient r M i q *
        sourceShiftedLegendreAnalysisCoefficient e q.1 q.2 k := by
    funext e
    exact sourceShiftedLegendreHilbertOrthonormalCoordinate_eq_sum_analysis e M i k
  rw [hformula]
  apply Finset.measurable_sum
  intro q _
  exact measurable_const.mul
    (measurable_sourceShiftedLegendreAnalysisCoefficient q.1 q.2 k)

/-- On a Euclidean coordinate vector, the source field is exactly the
corresponding concrete normalized source column. -/
theorem sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basisFun_eq_column
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (EuclideanSpace.basisFun (Fin n) ℝ k) =
      sourceInitialAmplitudeCoordinateGramColumn e k := by
  rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply,
    EuclideanSpace.basisFun_apply]
  change sourceInitialAmplitudeL2HilbertContinuousLinearMap e (Pi.single k 1) = _
  rw [← sourceInitialAmplitudeCoordinateGramColumn_eq_source_apply]

/-- The finite matrix of the actual Hilbert compression in deterministic
orthonormal output coordinates and standard Euclidean input coordinates. -/
noncomputable def sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    Matrix (Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M))) (Fin n) ℝ :=
  fun i k => sourceShiftedLegendreHilbertOrthonormalCoordinate e M i k

/-- This coordinate matrix is measurable in the frozen complementary
environment. -/
theorem measurable_sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix
    {n r M : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e) := by
  exact measurable_pi_lambda _ fun i ↦
    measurable_pi_lambda _ fun k ↦
      measurable_sourceShiftedLegendreHilbertOrthonormalCoordinate M i k

/-- The matrix entry is the literal coordinate of the true Hilbert
compression, rather than an auxiliary unnormalized test analysis. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix_apply_eq_compression_basisFun
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (i : Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M))) (k : Fin n) :
    sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e i k =
      inner ℝ (shiftedLegendreHilbertOrthonormalBasis r M i)
        (sourceShiftedLegendreL2HilbertEuclideanCompression e M
          (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  let _ : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
    FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix
    sourceShiftedLegendreHilbertOrthonormalCoordinate
  rw [← sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basisFun_eq_column,
    sourceShiftedLegendreL2HilbertEuclideanCompression_apply]
  change inner ℝ (shiftedLegendreHilbertOrthonormalBasis r M i :
      InitialAmplitudeL2HilbertField r)
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (EuclideanSpace.basisFun (Fin n) ℝ k)) =
    inner ℝ (shiftedLegendreHilbertOrthonormalBasis r M i :
      InitialAmplitudeL2HilbertField r)
      ((shiftedLegendreL2HilbertSubspace r M).orthogonalProjectionOnto
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (EuclideanSpace.basisFun (Fin n) ℝ k)))
  exact ((shiftedLegendreL2HilbertSubspace r M).inner_orthogonalProjectionOnto_eq_of_mem_left
    (shiftedLegendreHilbertOrthonormalBasis r M i) _).symm

/-- Before projecting, a matrix entry is the corresponding deterministic
orthonormal coordinate of the Euclidean source field. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix_apply_eq_source_basisFun
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (i : Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M))) (k : Fin n) :
    sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e i k =
      inner ℝ (shiftedLegendreHilbertOrthonormalBasis r M i :
        InitialAmplitudeL2HilbertField r)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix
    sourceShiftedLegendreHilbertOrthonormalCoordinate
  rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basisFun_eq_column]

/-- The coordinate of the full Euclidean source field is the finite matrix
row applied to the Euclidean amplitude vector. -/
theorem inner_shiftedLegendreHilbertOrthonormalBasis_source_apply_eq_sum_coordinateMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (i : Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M)))
    (ξ : InitialAmplitudeEuclideanSpace n) :
    inner ℝ (shiftedLegendreHilbertOrthonormalBasis r M i :
      InitialAmplitudeL2HilbertField r)
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ) =
      ∑ k, sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e i k * ξ k := by
  nth_rw 1 [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ξ]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr]
  rw [inner_sum]
  simp only [inner_smul_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [← sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix_apply_eq_source_basisFun]
  ring

/-- The true finite Hilbert compression is exactly reconstructed from the
measurable coordinate matrix.  Thus this matrix, rather than an auxiliary
test Gram, is the finite object to which a measurable spectral-cutoff
argument can be applied. -/
theorem sourceShiftedLegendreL2HilbertEuclideanCompression_eq_sum_coordinateMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    sourceShiftedLegendreL2HilbertEuclideanCompression e M ξ =
      ∑ i, (∑ k,
        sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e i k * ξ k) •
          shiftedLegendreHilbertOrthonormalBasis r M i := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  let _ : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
    FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)
  rw [sourceShiftedLegendreL2HilbertEuclideanCompression_apply]
  change (shiftedLegendreL2HilbertSubspace r M).orthogonalProjectionOnto
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ) = _
  rw [(shiftedLegendreHilbertOrthonormalBasis r M).orthogonalProjectionOnto_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_shiftedLegendreHilbertOrthonormalBasis_source_apply_eq_sum_coordinateMatrix]

/-- The actual finite compression Gram in standard Euclidean source
coordinates.  Unlike the earlier raw-test Gram, this is formed from the
orthonormal coordinate matrix of the genuine Hilbert projection. -/
noncomputable def sourceShiftedLegendreHilbertOrthonormalCoordinateGram
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) : Matrix (Fin n) (Fin n) ℝ :=
  (sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e).transpose *
    sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e

/-- The true finite compression Gram is measurable in the complementary
initialization environment. -/
theorem measurable_sourceShiftedLegendreHilbertOrthonormalCoordinateGram
    {n r M : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e) := by
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinateGram
  let A : NonAmplitudeEnvironment n r →
      Matrix (Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M))) (Fin n) ℝ :=
    fun e ↦ sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e
  have hA : Measurable A :=
    measurable_sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix
  exact Measurable.matrix_mul _ _ (Measurable.matrix_transpose A hA) hA

/-- The actual finite compression Gram is positive semidefinite. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinateGram_posSemidef
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    Matrix.PosSemidef (sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e) := by
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinateGram
  let A : Matrix (Fin (Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M))) (Fin n) ℝ :=
    sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e
  change Matrix.PosSemidef (Matrix.transpose A * A)
  have hconj : Matrix.conjTranspose A = Matrix.transpose A := by
    ext i j
    simp
  rw [← hconj]
  exact Matrix.posSemidef_conjTranspose_mul_self A

/-- Every entry of the finite matrix Gram is the actual Hilbert inner product
of the corresponding compressed Euclidean basis columns. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinateGram_apply
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (k l : Fin n) :
    sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e k l =
      inner ℝ
        (sourceShiftedLegendreL2HilbertEuclideanCompression e M
          (EuclideanSpace.basisFun (Fin n) ℝ k))
        (sourceShiftedLegendreL2HilbertEuclideanCompression e M
          (EuclideanSpace.basisFun (Fin n) ℝ l)) := by
  unfold sourceShiftedLegendreHilbertOrthonormalCoordinateGram
  change ∑ i,
    sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e i k *
      sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e i l = _
  rw [← (shiftedLegendreHilbertOrthonormalBasis r M).sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix_apply_eq_compression_basisFun,
    sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix_apply_eq_compression_basisFun]
  rw [real_inner_comm]

/-- In the standard Euclidean source basis, the preceding measurable matrix
is the bilinear-coordinate representation of the existing operator
`S₀† S₀`. -/
theorem inner_basisFun_sourceShiftedLegendreL2HilbertEuclideanGram_basisFun_eq_coordinateGram
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (k l : Fin n) :
    inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
      (sourceShiftedLegendreL2HilbertEuclideanGram e M
        (EuclideanSpace.basisFun (Fin n) ℝ l)) =
      sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e k l := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  rw [sourceShiftedLegendreL2HilbertEuclideanGram, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right]
  exact (sourceShiftedLegendreHilbertOrthonormalCoordinateGram_apply e k l).symm

/-- The measurable finite coordinate Gram is the full Euclidean matrix of
the genuine operator `S₀† S₀`, not merely an entrywise comparison on a
distinguished family of vectors. -/
theorem sourceShiftedLegendreL2HilbertEuclideanGram_eq_coordinateGram_toEuclideanLin
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) :
    sourceShiftedLegendreL2HilbertEuclideanGram e M =
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e).toEuclideanLin := by
  change sourceShiftedLegendreL2HilbertEuclideanGram e M =
    Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e)
  rw [← Matrix.toLin_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (sourceShiftedLegendreL2HilbertEuclideanGram e M)]
  congr 1
  ext k l
  rw [LinearMap.toMatrix_apply]
  change (EuclideanSpace.basisFun (Fin n) ℝ).repr
    (sourceShiftedLegendreL2HilbertEuclideanGram e M
      ((EuclideanSpace.basisFun (Fin n) ℝ) l)) k = _
  rw [EuclideanSpace.basisFun_repr]
  simpa only [EuclideanSpace.basisFun_inner] using
    inner_basisFun_sourceShiftedLegendreL2HilbertEuclideanGram_basisFun_eq_coordinateGram e k l

/-- Parseval identifies the norm of the genuine Hilbert compression with the
Euclidean norm of the measurable coordinate-matrix image. -/
theorem sq_norm_sourceShiftedLegendreL2HilbertEuclideanCompression_eq_sum_sq_coordinateMatrix
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M ξ‖ ^ 2 =
      ∑ i,
        ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateMatrix (M := M) e).mulVec ξ i‖ ^ 2 := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  let _ : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
    FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)
  rw [← (shiftedLegendreHilbertOrthonormalBasis r M).sum_sq_norm_inner_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [sourceShiftedLegendreL2HilbertEuclideanCompression_apply]
  change ‖inner ℝ (shiftedLegendreHilbertOrthonormalBasis r M i)
      ((shiftedLegendreL2HilbertSubspace r M).orthogonalProjectionOnto
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ))‖ ^ 2 = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    inner_shiftedLegendreHilbertOrthonormalBasis_source_apply_eq_sum_coordinateMatrix]
  rfl

end

end MMNNTrain
