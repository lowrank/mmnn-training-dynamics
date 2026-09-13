import MMNNTrain.FiniteSpectralCutoffResolvent
import MMNNTrain.InitializationDirectTaylorThresholdSubspaces

/-!
The exact finite-dimensional resolvent of the direct-Taylor Euclidean Gram
operator and its eigenbasis cutoff consequence.  This is source-side linear
algebra only: it makes no covariance comparison or probabilistic claim.
-/

namespace MMNNTrain

noncomputable section

/-- The positive ridge shift of the direct-Taylor Euclidean Gram operator. -/
def sourceDirectTaylorGramShift {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (mu : ℝ) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] InitialAmplitudeEuclideanSpace n :=
  sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M + mu • LinearMap.id

/-- A positive ridge shift of the direct-Taylor Gram is invertible. -/
theorem sourceDirectTaylorGramShift_isUnit {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (sourceDirectTaylorGramShift e M mu) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  intro x y hxy
  apply sub_eq_zero.mp
  have hzero : sourceDirectTaylorGramShift e M mu (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hinner := congrArg (fun z => inner ℝ z (x - y)) hzero
  have hsum :
      inner ℝ (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M (x - y)) (x - y) +
          mu * ‖x - y‖ ^ 2 = 0 := by
    simpa [sourceDirectTaylorGramShift, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] using hinner
  have hsq : ‖x - y‖ ^ 2 = 0 := by
    nlinarith [LinearMap.IsPositive.inner_nonneg_left
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isPositive e M) (x - y),
      sq_nonneg ‖x - y‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- The finite Gram resolvent, defined from the inverse of its positive ridge
shift. -/
noncomputable def sourceDirectTaylorGramResolvent {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (mu : ℝ) (hmu : 0 < mu) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n :=
  (sourceDirectTaylorGramShift_isUnit e M hmu).unit.inv.toContinuousLinearMap

/-- The concrete direct-Taylor Gram resolvent satisfies its exact shifted
resolvent identity. -/
theorem sourceDirectTaylorGramResolvent_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) {mu : ℝ} (hmu : 0 < mu)
    (x : InitialAmplitudeEuclideanSpace n) :
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).toContinuousLinearMap
        (sourceDirectTaylorGramResolvent e M mu hmu x) +
      mu • sourceDirectTaylorGramResolvent e M mu hmu x = x := by
  change sourceDirectTaylorGramShift e M mu
    ((sourceDirectTaylorGramShift_isUnit e M hmu).unit.inv x) = x
  exact Module.End.isUnit_apply_inv_apply_of_isUnit
    (sourceDirectTaylorGramShift_isUnit e M hmu) x

/-- The abstract finite spectral-cutoff estimate instantiated at the concrete
direct-Taylor Gram.  The scalar multiplier inequality remains explicit; a
later analytic argument must choose the multiplier and connect it to any
target-space cutoff. -/
theorem sourceDirectTaylorGram_eigenbasis_cutoff_sq_norm_le_resolvent_quadratic
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    {mu C : ℝ} (hmu : 0 < mu)
    (chi : Fin (Module.finrank ℝ (InitialAmplitudeEuclideanSpace n)) → ℝ)
    (hcut : ∀ i, chi i ^ 2 ≤ C * mu *
      (LinearMap.IsSymmetric.eigenvalues
        (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric e M) rfl i + mu)⁻¹)
    (f : InitialAmplitudeEuclideanSpace n) :
    ‖finiteSpectralCutoff
        (LinearMap.IsSymmetric.eigenvectorBasis
          (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric e M) rfl) chi f‖ ^ 2 ≤
      C * mu * inner ℝ (sourceDirectTaylorGramResolvent e M mu hmu f) f := by
  apply finiteSpectralCutoff_sq_norm_le_resolvent_quadratic
    (LinearMap.IsSymmetric.eigenvectorBasis
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric e M) rfl)
    (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram e M).toContinuousLinearMap
    (sourceDirectTaylorGramResolvent e M mu hmu) chi
    (LinearMap.IsSymmetric.eigenvalues
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric e M) rfl) f
  · intro y
    exact LinearMap.IsPositive.inner_nonneg_left
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isPositive e M) y
  · exact hmu
  · intro y
    exact sourceDirectTaylorGramResolvent_apply e M hmu y
  · intro i
    exact LinearMap.IsSymmetric.apply_eigenvectorBasis
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isSymmetric e M) rfl i
  · intro i
    apply ne_of_gt
    have hnonneg := LinearMap.IsPositive.nonneg_eigenvalues
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanGram_isPositive e M) rfl i
    linarith
  · exact hcut

end

end MMNNTrain
