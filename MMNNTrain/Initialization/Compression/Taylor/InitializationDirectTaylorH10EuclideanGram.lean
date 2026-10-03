import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10FiniteRank
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
The Euclidean `T†T` Gram operator for the finite direct-Taylor `H^10` map.

This is the direct smooth-core analogue of the existing `L²` direct-Taylor
Gram.  Its quadratic form is exactly the squared `H^10` norm of the finite
direct-Taylor map.  The remaining measurable-coordinate step must express
this Gram as a measurable finite matrix in the non-amplitude environment.
-/

namespace MMNNTrain

noncomputable section

set_option maxHeartbeats 2000000

/-- The source-normalized direct-Taylor smooth-core compression on the
Euclidean amplitude domain. -/
noncomputable def sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] directTaylorH10HilbertSubspace r M :=
  (sourceInitialAmplitudeDirectTaylorH10JetFiniteCompression e M).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

/-- The Euclidean smooth-core direct-Taylor compression is the raw-coordinate
finite compression after the canonical Euclidean equivalence. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M xi =
      sourceInitialAmplitudeDirectTaylorH10JetFiniteCompression e M
        (EuclideanSpace.equiv (Fin n) ℝ xi) :=
  rfl

/-- The Euclidean smooth-core compression viewed in the ambient smooth-core
Hilbert field. -/
noncomputable def sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAmbient
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] InitialAmplitudeH10JetHilbertField r :=
  (directTaylorH10HilbertSubspace r M).subtypeL.toLinearMap.comp
    (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M)

/-- The ambient Euclidean smooth-core compression is exactly the coercion of
the finite-codomain map. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAmbient_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAmbient e M xi =
      (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M xi :
        InitialAmplitudeH10JetHilbertField r) :=
  rfl

/-- The Euclidean direct-Taylor smooth-core compression has the explicit
degree-count rank budget. -/
theorem finrank_range_sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M).range ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
    finiteDimensional_directTaylorH10HilbertSubspace r M
  calc
    Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M).range ≤
      Module.finrank ℝ (directTaylorH10HilbertSubspace r M) :=
        Submodule.finrank_le _
    _ ≤ (r + 1) * (M + 1) := finrank_directTaylorH10HilbertSubspace_le r M

/-- The Hilbert adjoint of the finite smooth-core compression.  Keeping this
as a named map avoids re-elaborating the large `PiLp` inner-product
instances at every Gram lemma below. -/
noncomputable def sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    directTaylorH10HilbertSubspace r M →ₗ[ℝ] InitialAmplitudeEuclideanSpace n := by
  letI : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
    finiteDimensional_directTaylorH10HilbertSubspace r M
  exact @LinearMap.adjoint ℝ (InitialAmplitudeEuclideanSpace n)
    (directTaylorH10HilbertSubspace r M) _ _ _ _ _ _ _
    (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M)

/-- The Euclidean `T†T` Gram operator of the direct-Taylor smooth-core
compression. -/
noncomputable def sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] InitialAmplitudeEuclideanSpace n := by
  letI : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
    finiteDimensional_directTaylorH10HilbertSubspace r M
  exact sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint e M ∘ₗ
      (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M)

/-- The direct-Taylor smooth-core Euclidean Gram is symmetric. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram_isSymmetric
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M).IsSymmetric := by
  let _ : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
    finiteDimensional_directTaylorH10HilbertSubspace r M
  rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram]
  rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint]
  exact LinearMap.isSymmetric_adjoint_comp_self _

/-- The direct-Taylor smooth-core Euclidean Gram is positive. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram_isPositive
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M).IsPositive := by
  let _ : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
    finiteDimensional_directTaylorH10HilbertSubspace r M
  change (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint e M ∘ₗ
      sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M).IsPositive
  rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint]
  exact LinearMap.isPositive_adjoint_comp_self _

/-- The smooth-core Gram quadratic form is exactly the squared norm of the
finite direct-Taylor smooth-core compression. -/
theorem inner_sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram_self
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    inner ℝ (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M xi) xi =
      ‖sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M xi‖ ^ 2 := by
  let _ : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
    finiteDimensional_directTaylorH10HilbertSubspace r M
  change inner ℝ
    ((sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint e M ∘ₗ
      (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M)) xi) xi = _
  rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint]
  simp only [LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- The direct-Taylor smooth-core Gram and smooth-core compression have the
same kernel. -/
theorem ker_sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M).ker =
      (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M).ker := by
  let _ : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
    finiteDimensional_directTaylorH10HilbertSubspace r M
  rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram]
  rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint]
  exact LinearMap.ker_adjoint_comp_self _

/-- The direct-Taylor smooth-core Gram has the degree-count rank budget. -/
theorem finrank_range_sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M).range ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (directTaylorH10HilbertSubspace r M) :=
    finiteDimensional_directTaylorH10HilbertSubspace r M
  change Module.finrank ℝ
      (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint e M ∘ₗ
          (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M)).range ≤
    (r + 1) * (M + 1)
  calc
    Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint e M ∘ₗ
            (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M)).range =
      Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint e M).range := by
          rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint]
          rw [LinearMap.range_adjoint_comp_self]
    _ = Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M).range := by
          rw [sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompressionAdjoint]
          exact LinearMap.finrank_range_adjoint _
    _ ≤ (r + 1) * (M + 1) :=
      finrank_range_sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M

/-- The standard Euclidean-basis matrix of the direct-Taylor smooth-core
Gram.  This is an exact matrix representation; its environment measurability
is a separate Taylor-coefficient task. -/
noncomputable def sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M)

/-- The displayed smooth-core Gram matrix represents the full Euclidean Gram
operator, not merely its quadratic form on a selected family. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram_eq_matrix_toEuclideanLin
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M =
      (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M).toEuclideanLin := by
  unfold sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix
  change sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M =
    Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M))
  rw [Matrix.toLin_toMatrix]

/-- The standard-basis direct-Taylor smooth-core Gram matrix is Hermitian. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix_isHermitian
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Matrix.IsHermitian (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M) := by
  unfold sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix
  exact (LinearMap.isHermitian_toMatrix_iff
    (EuclideanSpace.basisFun (Fin n) ℝ)).mpr
    (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram_isSymmetric e M)

/-- The standard-basis direct-Taylor smooth-core Gram matrix is positive
semidefinite. -/
theorem sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix_posSemidef
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Matrix.PosSemidef (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M) := by
  unfold sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix
  exact (LinearMap.posSemidef_toMatrix_iff (EuclideanSpace.basisFun (Fin n) ℝ)).mpr
    (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram_isPositive e M)

/-- The matrix form of the smooth-core Gram retains the exact finite-rank
budget after conversion back to a Euclidean linear map. -/
theorem finrank_range_sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorH10JetEuclideanGramMatrix e M).toEuclideanLin.range ≤
      (r + 1) * (M + 1) := by
  rw [← sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram_eq_matrix_toEuclideanLin]
  exact finrank_range_sourceInitialAmplitudeDirectTaylorH10JetEuclideanGram e M

end

end MMNNTrain
