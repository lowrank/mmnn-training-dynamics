import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveMatrixDeterminantStability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
An explicit entrywise perturbation bound for real `5 × 5` determinants.

Expanding the determinant over the `5!` permutations and telescoping each
five-factor product gives the economical constant `5! * 5 = 600`.
-/

namespace MMNNTrain

noncomputable section

private theorem abs_fivefoldSum_le (x₀ x₁ x₂ x₃ x₄ : ℝ) :
    |x₀ + x₁ + x₂ + x₃ + x₄| ≤ |x₀| + |x₁| + |x₂| + |x₃| + |x₄| := by
  calc
    |x₀ + x₁ + x₂ + x₃ + x₄| ≤ |x₀ + x₁ + x₂ + x₃| + |x₄| :=
      abs_add_le _ _
    _ ≤ (|x₀ + x₁ + x₂| + |x₃|) + |x₄| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ((|x₀ + x₁| + |x₂|) + |x₃|) + |x₄| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ (((|x₀| + |x₁|) + |x₂|) + |x₃|) + |x₄| := by
      gcongr
      exact abs_add_le _ _

private theorem abs_fivefoldProduct_sub_le
    {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ C rho : ℝ}
    (hC : 0 ≤ C) (hrho : 0 ≤ rho)
    (ha₀ : |a₀| ≤ C) (ha₁ : |a₁| ≤ C) (ha₂ : |a₂| ≤ C)
    (ha₃ : |a₃| ≤ C) (_ha₄ : |a₄| ≤ C)
    (_hb₀ : |b₀| ≤ C) (hb₁ : |b₁| ≤ C) (hb₂ : |b₂| ≤ C)
    (hb₃ : |b₃| ≤ C) (hb₄ : |b₄| ≤ C)
    (h₀ : |b₀ - a₀| ≤ rho) (h₁ : |b₁ - a₁| ≤ rho)
    (h₂ : |b₂ - a₂| ≤ rho) (h₃ : |b₃ - a₃| ≤ rho)
    (h₄ : |b₄ - a₄| ≤ rho) :
    |b₀ * b₁ * b₂ * b₃ * b₄ - a₀ * a₁ * a₂ * a₃ * a₄| ≤
      5 * rho * C ^ 4 := by
  rw [show b₀ * b₁ * b₂ * b₃ * b₄ - a₀ * a₁ * a₂ * a₃ * a₄ =
      (b₀ - a₀) * b₁ * b₂ * b₃ * b₄ +
      a₀ * (b₁ - a₁) * b₂ * b₃ * b₄ +
      a₀ * a₁ * (b₂ - a₂) * b₃ * b₄ +
      a₀ * a₁ * a₂ * (b₃ - a₃) * b₄ +
      a₀ * a₁ * a₂ * a₃ * (b₄ - a₄) by ring]
  have ht₀ : |(b₀ - a₀) * b₁ * b₂ * b₃ * b₄| ≤ rho * C ^ 4 := by
    simp only [abs_mul]
    calc
      |b₀ - a₀| * |b₁| * |b₂| * |b₃| * |b₄| ≤ rho * C * C * C * C := by
        gcongr
      _ = rho * C ^ 4 := by ring
  have ht₁ : |a₀ * (b₁ - a₁) * b₂ * b₃ * b₄| ≤ rho * C ^ 4 := by
    simp only [abs_mul]
    calc
      |a₀| * |b₁ - a₁| * |b₂| * |b₃| * |b₄| ≤ C * rho * C * C * C := by
        gcongr
      _ = rho * C ^ 4 := by ring
  have ht₂ : |a₀ * a₁ * (b₂ - a₂) * b₃ * b₄| ≤ rho * C ^ 4 := by
    simp only [abs_mul]
    calc
      |a₀| * |a₁| * |b₂ - a₂| * |b₃| * |b₄| ≤ C * C * rho * C * C := by
        gcongr
      _ = rho * C ^ 4 := by ring
  have ht₃ : |a₀ * a₁ * a₂ * (b₃ - a₃) * b₄| ≤ rho * C ^ 4 := by
    simp only [abs_mul]
    calc
      |a₀| * |a₁| * |a₂| * |b₃ - a₃| * |b₄| ≤ C * C * C * rho * C := by
        gcongr
      _ = rho * C ^ 4 := by ring
  have ht₄ : |a₀ * a₁ * a₂ * a₃ * (b₄ - a₄)| ≤ rho * C ^ 4 := by
    simp only [abs_mul]
    calc
      |a₀| * |a₁| * |a₂| * |a₃| * |b₄ - a₄| ≤ C * C * C * C * rho := by
        gcongr
      _ = rho * C ^ 4 := by ring
  calc
    |_ + _ + _ + _ + _| ≤
        |(b₀ - a₀) * b₁ * b₂ * b₃ * b₄| +
        |a₀ * (b₁ - a₁) * b₂ * b₃ * b₄| +
        |a₀ * a₁ * (b₂ - a₂) * b₃ * b₄| +
        |a₀ * a₁ * a₂ * (b₃ - a₃) * b₄| +
        |a₀ * a₁ * a₂ * a₃ * (b₄ - a₄)| :=
      abs_fivefoldSum_le _ _ _ _ _
    _ ≤ rho * C ^ 4 + rho * C ^ 4 + rho * C ^ 4 + rho * C ^ 4 + rho * C ^ 4 :=
      add_le_add (add_le_add (add_le_add (add_le_add ht₀ ht₁) ht₂) ht₃) ht₄
    _ = 5 * rho * C ^ 4 := by ring

/-- If every entry of two real `5 × 5` matrices has absolute value at most
`C`, and corresponding entries differ by at most `rho`, then their
determinants differ by at most `600 * rho * C^4`. -/
theorem abs_det_sub_det_le_of_entrywise_abs_le
    (A B : Matrix (Fin 5) (Fin 5) ℝ) {C rho : ℝ}
    (hC : 0 ≤ C) (hrho : 0 ≤ rho)
    (hA : ∀ i j, |A i j| ≤ C) (hB : ∀ i j, |B i j| ≤ C)
    (hclose : ∀ i j, |B i j - A i j| ≤ rho) :
    |B.det - A.det| ≤ 600 * rho * C ^ 4 := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  calc
    |∑ σ : Equiv.Perm (Fin 5), (
        Equiv.Perm.sign σ * (∏ i, B (σ i) i) -
          Equiv.Perm.sign σ * (∏ i, A (σ i) i))| ≤
        ∑ σ : Equiv.Perm (Fin 5),
          (|Equiv.Perm.sign σ * (∏ i, B (σ i) i) -
            Equiv.Perm.sign σ * (∏ i, A (σ i) i)|) :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 5), 5 * rho * C ^ 4 := by
      apply Finset.sum_le_sum
      intro σ _
      rw [← mul_sub, abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs]
      norm_num
      simp only [Fin.prod_univ_five]
      exact abs_fivefoldProduct_sub_le hC hrho
        (hA (σ 0) 0) (hA (σ 1) 1) (hA (σ 2) 2) (hA (σ 3) 3) (hA (σ 4) 4)
        (hB (σ 0) 0) (hB (σ 1) 1) (hB (σ 2) 2) (hB (σ 3) 3) (hB (σ 4) 4)
        (hclose (σ 0) 0) (hclose (σ 1) 1) (hclose (σ 2) 2)
        (hclose (σ 3) 3) (hclose (σ 4) 4)
    _ = 600 * rho * C ^ 4 := by
      norm_num [Fintype.card_perm, Nat.factorial]
      ring

/-- The explicit perturbation estimate transfers a reference determinant
floor `d` with loss at most `600 * rho * C^4`. -/
theorem det_lower_of_entrywise_abs_le
    (A B : Matrix (Fin 5) (Fin 5) ℝ) {C rho d : ℝ}
    (hC : 0 ≤ C) (hrho : 0 ≤ rho)
    (hA : ∀ i j, |A i j| ≤ C) (hB : ∀ i j, |B i j| ≤ C)
    (hclose : ∀ i j, |B i j - A i j| ≤ rho) (hdet : d ≤ A.det) :
    d - 600 * rho * C ^ 4 ≤ B.det := by
  have hdiff := abs_det_sub_det_le_of_entrywise_abs_le A B hC hrho hA hB hclose
  rw [abs_le] at hdiff
  linarith

end

end MMNNTrain
