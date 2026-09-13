import MMNNTrain.InitializationDirectTaylorThresholdSubspaces
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Finite orthonormal-basis formulas for selected spectral subspaces.  This is
an exact finite-dimensional representation of the existing direct-Taylor
threshold projectors; it deliberately does not identify their bases with a
selector in a chosen global eigenbasis.
-/

namespace MMNNTrain

open scoped BigOperators

noncomputable section

/-- The finite orthonormal-basis cutoff onto a subspace of a finite-dimensional
real Hilbert space. -/
def finiteSubspaceCutoff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (x : E) : E :=
  ∑ i, (inner ℝ ((stdOrthonormalBasis ℝ U i : U) : E) x) •
    ((stdOrthonormalBasis ℝ U i : U) : E)

/-- The finite subspace cutoff is exactly the orthogonal projector. -/
theorem finiteSubspaceCutoff_eq_starProjection {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (x : E) :
    finiteSubspaceCutoff U x = U.starProjection x := by
  have h := congrArg Subtype.val
    ((stdOrthonormalBasis ℝ U).orthogonalProjectionOnto_apply_eq_sum x)
  unfold finiteSubspaceCutoff
  rw [Submodule.starProjection_apply]
  calc
    ∑ i, (inner ℝ ((stdOrthonormalBasis ℝ U i : U) : E) x) •
        ((stdOrthonormalBasis ℝ U i : U) : E) =
      ↑(∑ i, (inner ℝ ((stdOrthonormalBasis ℝ U i : U) : E) x) •
        (stdOrthonormalBasis ℝ U i : U)) := by
          change ∑ i, (inner ℝ ((stdOrthonormalBasis ℝ U i : U) : E) x) •
              ((stdOrthonormalBasis ℝ U i : U) : E) =
            U.subtypeL (∑ i, (inner ℝ ((stdOrthonormalBasis ℝ U i : U) : E) x) •
              (stdOrthonormalBasis ℝ U i : U))
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul]
          rfl
    _ = ↑(U.orthogonalProjectionOnto x) := h.symm

/-- The named high direct-Taylor threshold projector is a finite orthonormal
spectral-subspace cutoff. -/
theorem sourceDirectTaylorHighSingularProjection_eq_finiteSubspaceCutoff
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    sourceDirectTaylorHighSingularProjection e M tau x =
      finiteSubspaceCutoff (sourceDirectTaylorHighSingularSubspace e M tau) x := by
  rw [finiteSubspaceCutoff_eq_starProjection]
  rfl

/-- The named small direct-Taylor threshold projector is a finite orthonormal
spectral-subspace cutoff. -/
theorem sourceDirectTaylorSmallSingularProjection_eq_finiteSubspaceCutoff
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (tau : ℝ)
    (x : InitialAmplitudeEuclideanSpace n) :
    sourceDirectTaylorSmallSingularProjection e M tau x =
      finiteSubspaceCutoff (sourceDirectTaylorSmallSingularSubspace e M tau) x := by
  rw [finiteSubspaceCutoff_eq_starProjection]
  rfl

/-- The named null direct-Taylor threshold projector is a finite orthonormal
spectral-subspace cutoff. -/
theorem sourceDirectTaylorNullSingularProjection_eq_finiteSubspaceCutoff
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ)
    (x : InitialAmplitudeEuclideanSpace n) :
    sourceDirectTaylorNullSingularProjection e M x =
      finiteSubspaceCutoff (sourceDirectTaylorNullSingularSubspace e M) x := by
  rw [finiteSubspaceCutoff_eq_starProjection]
  rfl

end

end MMNNTrain
