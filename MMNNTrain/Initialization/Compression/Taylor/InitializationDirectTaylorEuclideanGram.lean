import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceDirectTaylorBridge
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeEuclideanDomain
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
The finite Euclidean Gram and singular-value package for the *direct Taylor*
source compression.

This is deliberately separate from the shifted-Legendre orthogonal
compression: direct Taylor gives a concrete finite-rank approximation, but is
not itself asserted to be an orthogonal projection.  The result is the exact
finite-dimensional SVD object available before a later comparison with the
Legendre compression.  No tail estimate, projector measurability, or
identification of the two compressions is claimed here.
-/

namespace MMNNTrain

noncomputable section

/-- The source-normalized direct-Taylor compression, written on the Euclidean
amplitude domain used by the finite-dimensional singular-value API. -/
noncomputable def sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] shiftedLegendreL2HilbertSubspace r M :=
  (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

/-- On Euclidean coordinates, the direct-Taylor compression is exactly the
source-normalized raw-coordinate compression after the canonical equivalence. -/
theorem sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M ξ =
      sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M
        (EuclideanSpace.equiv (Fin n) ℝ ξ) := rfl

/-- The Euclidean direct-Taylor map viewed in the ambient source Hilbert
field. -/
noncomputable def sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] InitialAmplitudeL2HilbertField r :=
  (shiftedLegendreL2HilbertSubspace r M).subtypeL.toLinearMap.comp
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M)

/-- The ambient Euclidean direct-Taylor map is the coercion of the finite
polynomial-subspace map. -/
theorem sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient_apply
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M ξ =
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M ξ :
        InitialAmplitudeL2HilbertField r) := rfl

/-- The direct Taylor error is unchanged by moving the amplitude coordinates
to Euclidean space.  Thus its previously proved finite remainder-column
identity applies to the Euclidean map used below for spectral algebra. -/
theorem sourceInitialAmplitudeL2HilbertEuclidean_sub_directTaylorCompression_eq_sum
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e ξ -
      sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M ξ =
      ∑ q, shiftedLegendreHilbertSingleLinearMap q
        (∑ k, ((Real.sqrt (n : ℝ))⁻¹ *
          (EuclideanSpace.equiv (Fin n) ℝ ξ) k) •
          initialAmplitudeDirectTaylorRemainderL2 e q k M) := by
  exact sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_eq_sum e M
    (EuclideanSpace.equiv (Fin n) ℝ ξ)

/-- The Euclidean direct-Taylor compression has the same exact finite rank
budget as its raw-coordinate version. -/
theorem finrank_range_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M).range ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  calc
    Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M).range ≤
      Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M) :=
        Submodule.finrank_le _
    _ ≤ (r + 1) * (M + 1) := finrank_shiftedLegendreL2HilbertSubspace_le r M

/-- The Euclidean `T†T` Gram operator of the source-normalized direct Taylor
compression. -/
noncomputable def sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] InitialAmplitudeEuclideanSpace n := by
  letI : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact LinearMap.adjoint
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M) ∘ₗ
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M)

/-- The direct-Taylor Euclidean Gram operator is symmetric. -/
theorem sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).IsSymmetric := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact LinearMap.isSymmetric_adjoint_comp_self _

/-- The direct-Taylor Euclidean Gram operator is positive. -/
theorem sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isPositive
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).IsPositive := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  change (LinearMap.adjoint
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M) ∘ₗ
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M)).IsPositive
  exact LinearMap.isPositive_adjoint_comp_self _

/-- The direct-Taylor Gram quadratic form is the squared norm of its finite
compression. -/
theorem inner_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_self
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (ξ : InitialAmplitudeEuclideanSpace n) :
    inner ℝ (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M ξ) ξ =
      ‖sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M ξ‖ ^ 2 := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  change inner ℝ
    ((LinearMap.adjoint
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M) ∘ₗ
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M)) ξ) ξ = _
  simp only [LinearMap.comp_apply]
  rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- The direct-Taylor Gram and compression have exactly the same kernel. -/
theorem ker_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).ker =
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M).ker := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact LinearMap.ker_adjoint_comp_self _

/-- The direct-Taylor Gram range has the finite degree-`M` rank budget. -/
theorem finrank_range_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).range ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  calc
    Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).range =
      Module.finrank ℝ
        (LinearMap.adjoint
          (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M)).range := by
        rw [sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram,
          LinearMap.range_adjoint_comp_self]
    _ = Module.finrank ℝ
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M).range :=
      LinearMap.finrank_range_adjoint _
    _ ≤ (r + 1) * (M + 1) :=
      finrank_range_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M

/-- The ordered singular values of the Euclidean direct-Taylor compression. -/
noncomputable def sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) : ℕ →₀ ℝ := by
  letI : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M).singularValues

/-- At most the finite polynomial dimension many direct-Taylor singular
values are nonzero. -/
theorem card_support_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues e M).support.card ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  rw [sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues,
    LinearMap.card_support_singularValues]
  exact finrank_range_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M

/-- Every direct-Taylor singular value after the finite compression count
vanishes. -/
theorem sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues_eq_zero_of_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M j : ℕ)
    (hj : (r + 1) * (M + 1) ≤ j) :
    sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues e M j = 0 := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  rw [sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues,
    LinearMap.singularValues_eq_zero_iff_le_finrank_range]
  exact (finrank_range_sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompression e M).trans hj

/-- Direct-Taylor singular values are nonnegative. -/
theorem sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues_nonneg
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M j : ℕ) :
    0 ≤ sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues e M j := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact LinearMap.singularValues_nonneg _ _

/-- Mathlib orders the direct-Taylor singular values from largest to
smallest. -/
theorem sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues_antitone
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Antitone (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanSingularValues e M) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  exact LinearMap.singularValues_antitone _

end

end MMNNTrain
