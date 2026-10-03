import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Mul

/-!
Deterministic entrywise perturbation bounds for real `5 × 5` matrices.

The module only transfers a supplied population quadratic margin.  It has no
probabilistic or empirical-concentration assumptions.
-/

namespace MMNNTrain

noncomputable section

namespace Matrix

private theorem finFive_sum_abs_sq_le (x : Fin 5 → ℝ) :
    (∑ i, |x i|) ^ 2 ≤ 5 * ∑ i, x i ^ 2 := by
  simpa only [sq_abs, Finset.card_fin, Nat.cast_ofNat] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |x i|))

private theorem abs_dotProduct_mulVec_le_finFive
    (E : Matrix (Fin 5) (Fin 5) ℝ) (x : Fin 5 → ℝ) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hentry : ∀ i j, |E i j| ≤ epsilon) :
    |dotProduct x (Matrix.mulVec E x)| ≤ 5 * epsilon * dotProduct x x := by
  calc
    |dotProduct x (Matrix.mulVec E x)| = |∑ i, ∑ j, x i * E i j * x j| := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply congr_arg abs
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i, ∑ j, |x i * E i j * x j| := by
      calc
        |∑ i, ∑ j, x i * E i j * x j| ≤
            ∑ i, |∑ j, x i * E i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |x i * E i j * x j| := by
          exact Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, epsilon * (|x i| * |x j|) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_mul]
      calc
        |x i| * |E i j| * |x j| ≤ |x i| * epsilon * |x j| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hentry i j) (abs_nonneg _)) (abs_nonneg _)
        _ = epsilon * (|x i| * |x j|) := by ring
    _ = epsilon * (∑ i, |x i|) ^ 2 := by
      calc
        ∑ i, ∑ j, epsilon * (|x i| * |x j|) =
            ∑ i, (epsilon * |x i|) * ∑ j, |x j| := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = (∑ i, epsilon * |x i|) * ∑ j, |x j| := by rw [Finset.sum_mul]
        _ = epsilon * (∑ i, |x i|) ^ 2 := by
          rw [← Finset.mul_sum, sq]
          ring
    _ ≤ epsilon * (5 * ∑ i, x i ^ 2) := by
      gcongr
      exact finFive_sum_abs_sq_le x
    _ = 5 * epsilon * dotProduct x x := by
      simp only [dotProduct]
      ring_nf

/-- An entrywise `epsilon` perturbation in dimension five costs at most
`5 * epsilon` in a real quadratic lower margin. -/
theorem quadratic_lower_finFive_of_entrywise_abs_sub_le
    (A B : Matrix (Fin 5) (Fin 5) ℝ) {gamma epsilon : ℝ}
    (hlower : ∀ x, gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec A x))
    (hepsilon : 0 ≤ epsilon) (hentry : ∀ i j, |B i j - A i j| ≤ epsilon)
    (x : Fin 5 → ℝ) :
    (gamma - 5 * epsilon) * dotProduct x x ≤ dotProduct x (Matrix.mulVec B x) := by
  have herror : dotProduct x (Matrix.mulVec A x) - dotProduct x (Matrix.mulVec B x) ≤
      5 * epsilon * dotProduct x x := by
    calc
      dotProduct x (Matrix.mulVec A x) - dotProduct x (Matrix.mulVec B x) =
          -dotProduct x (Matrix.mulVec (B - A) x) := by
        rw [← dotProduct_sub, ← Matrix.sub_mulVec]
        rw [show A - B = -(B - A) by
          ext i j
          change A i j - B i j = -(B i j - A i j)
          ring]
        rw [Matrix.neg_mulVec, dotProduct_neg]
      _ ≤ |dotProduct x (Matrix.mulVec (B - A) x)| := neg_le_abs _
      _ ≤ 5 * epsilon * dotProduct x x := by
        apply abs_dotProduct_mulVec_le_finFive
        · exact hepsilon
        · intro i j
          exact hentry i j
  calc
    (gamma - 5 * epsilon) * dotProduct x x =
        gamma * dotProduct x x - 5 * epsilon * dotProduct x x := by ring
    _ ≤ dotProduct x (Matrix.mulVec B x) := by linarith [hlower x, herror]

/-- If the perturbed matrix is positive semidefinite, the transferred
quadratic margin lower-bounds every Hermitian eigenvalue. -/
theorem eigenvalue_lower_finFive_of_entrywise_abs_sub_le
    (A B : Matrix (Fin 5) (Fin 5) ℝ) (hB : B.PosSemidef) {gamma epsilon : ℝ}
    (hlower : ∀ x, gamma * dotProduct x x ≤ dotProduct x (Matrix.mulVec A x))
    (hepsilon : 0 ≤ epsilon) (hentry : ∀ i j, |B i j - A i j| ≤ epsilon)
    (i : Fin 5) :
    gamma - 5 * epsilon ≤ hB.isHermitian.eigenvalues i := by
  let v : Fin 5 → ℝ := hB.isHermitian.eigenvectorBasis i
  have hv : dotProduct v v = 1 := by
    change dotProduct (WithLp.ofLp (hB.isHermitian.eigenvectorBasis i))
      (WithLp.ofLp (hB.isHermitian.eigenvectorBasis i)) = 1
    rw [← star_trivial (WithLp.ofLp (hB.isHermitian.eigenvectorBasis i))]
    rw [← EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, WithLp.toLp_ofLp, inner_self_eq_norm_sq_to_K,
      hB.isHermitian.eigenvectorBasis.orthonormal.1 i]
    norm_num
  have hquadratic := quadratic_lower_finFive_of_entrywise_abs_sub_le A B hlower hepsilon hentry v
  rw [show Matrix.mulVec B v = hB.isHermitian.eigenvalues i • v by
    exact hB.isHermitian.mulVec_eigenvectorBasis i] at hquadratic
  simpa only [hv, mul_one, dotProduct_smul, smul_eq_mul] using hquadratic

end Matrix

end

end MMNNTrain
