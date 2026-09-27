import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
The rank-plus-residual ridge trace estimate in finite spectral coordinates.

For a positive finite-rank covariance with eigenvalues `λ i`, let `p i` be the
diagonal weights of an orthogonal projection in an orthonormal eigenbasis.
Then `∑ p i ≤ m` is its rank budget, and `∑ (1 - p i) * λ i` is the
Hilbert--Schmidt residual mass of the covariance outside the projected space.
The scalar estimate below gives the trace bound used by the manuscript.  The
operator-to-spectral-coordinate identification is left to the application.
-/

namespace MMNNTrain

open Finset

/-- A positive ridge trace is bounded by the projection rank plus its
covariance residual mass divided by the ridge. -/
theorem finiteRidgeSpectrumEffectiveDimension_le_projectionRank_add_residual_div
    {N : ℕ} (eigenvalue projectionWeight : Fin N → ℝ) {rank : ℕ} {ridge : ℝ}
    (hridge : 0 < ridge)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hweight_nonneg : ∀ i, 0 ≤ projectionWeight i)
    (hweight_le_one : ∀ i, projectionWeight i ≤ 1)
    (hrank : (∑ i : Fin N, projectionWeight i) ≤ (rank : ℝ)) :
    (∑ i : Fin N, eigenvalue i / (eigenvalue i + ridge)) ≤
      (rank : ℝ) +
        (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / ridge := by
  have hscalar (i : Fin N) :
      eigenvalue i / (eigenvalue i + ridge) ≤
        projectionWeight i +
          ((1 - projectionWeight i) * eigenvalue i) / ridge := by
    have hden : 0 < eigenvalue i + ridge := add_pos_of_nonneg_of_pos
      (heigenvalue i) hridge
    have hratio_le_one : eigenvalue i / (eigenvalue i + ridge) ≤ 1 :=
      (div_le_iff₀ hden).2 (by nlinarith)
    have hratio_le_ridge :
        eigenvalue i / (eigenvalue i + ridge) ≤ eigenvalue i / ridge := by
      apply (div_le_div_iff₀ hden hridge).2
      nlinarith [sq_nonneg (eigenvalue i)]
    calc
      eigenvalue i / (eigenvalue i + ridge) =
          projectionWeight i * (eigenvalue i / (eigenvalue i + ridge)) +
            (1 - projectionWeight i) * (eigenvalue i / (eigenvalue i + ridge)) := by ring
      _ ≤ projectionWeight i * 1 +
          (1 - projectionWeight i) * (eigenvalue i / ridge) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hratio_le_one (hweight_nonneg i))
          (mul_le_mul_of_nonneg_left hratio_le_ridge
            (sub_nonneg.mpr (hweight_le_one i)))
      _ = projectionWeight i +
          ((1 - projectionWeight i) * eigenvalue i) / ridge := by
        rw [mul_one, ← mul_div_assoc]
  calc
    (∑ i : Fin N, eigenvalue i / (eigenvalue i + ridge)) ≤
        ∑ i : Fin N,
          (projectionWeight i +
            ((1 - projectionWeight i) * eigenvalue i) / ridge) :=
      Finset.sum_le_sum fun i _ ↦ hscalar i
    _ = (∑ i : Fin N, projectionWeight i) +
        (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / ridge := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
    _ ≤ (rank : ℝ) +
        (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / ridge :=
      by linarith [hrank]

/-- At half ridge, the spectral effective dimension costs twice the residual
mass divided by the original ridge, as in the manuscript's projection split. -/
theorem finiteRidgeSpectrumEffectiveDimension_half_le_projectionRank_add_two_residual_div
    {N : ℕ} (eigenvalue projectionWeight : Fin N → ℝ) {rank : ℕ} {mu : ℝ}
    (hmu : 0 < mu)
    (heigenvalue : ∀ i, 0 ≤ eigenvalue i)
    (hweight_nonneg : ∀ i, 0 ≤ projectionWeight i)
    (hweight_le_one : ∀ i, projectionWeight i ≤ 1)
    (hrank : (∑ i : Fin N, projectionWeight i) ≤ (rank : ℝ)) :
    (∑ i : Fin N, eigenvalue i / (eigenvalue i + mu / 2)) ≤
      (rank : ℝ) +
        2 * (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / mu := by
  have hhalf : 0 < mu / 2 := by positivity
  calc
    (∑ i : Fin N, eigenvalue i / (eigenvalue i + mu / 2)) ≤
        (rank : ℝ) +
          (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / (mu / 2) :=
      finiteRidgeSpectrumEffectiveDimension_le_projectionRank_add_residual_div
        eigenvalue projectionWeight hhalf heigenvalue hweight_nonneg hweight_le_one hrank
    _ = (rank : ℝ) +
        2 * (∑ i : Fin N, (1 - projectionWeight i) * eigenvalue i) / mu := by
      field_simp [ne_of_gt hmu]

end MMNNTrain
