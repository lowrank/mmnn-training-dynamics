import MMNNTrain.Dynamics.Descent.FirstStepKernel

/-!
Elementary finite-feature facts for the inner sine kernel.  These are exact
algebraic and boundedness inputs for the later concentration argument; no
probabilistic or asymptotic estimate appears here.
-/

namespace MMNNTrain

noncomputable section

/-- Each inner sine feature has absolute value at most one. -/
theorem abs_innerFeature_le_one {n r : ℕ} (fixed : FixedParameters n r)
    (j : Fin n) (x : ℝ) : |innerFeature fixed j x| ≤ 1 := by
  unfold innerFeature
  exact Real.abs_sin_le_one _

/-- The finite inner-feature kernel numerator is symmetric. -/
theorem innerKernelNumerator_symm {n r : ℕ} (fixed : FixedParameters n r)
    (x y : ℝ) :
    innerKernelNumerator fixed x y = innerKernelNumerator fixed y x := by
  apply congrArg (fun z => 1 + z)
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The normalized finite inner kernel is symmetric. -/
theorem innerKernel_symm {n r : ℕ} (fixed : FixedParameters n r) (x y : ℝ) :
    innerKernel fixed x y = innerKernel fixed y x := by
  unfold innerKernel
  rw [innerKernelNumerator_symm]

/-- On the diagonal, the unnormalized kernel is one plus a finite sum of
squared inner features. -/
theorem innerKernelNumerator_diagonal {n r : ℕ} (fixed : FixedParameters n r)
    (x : ℝ) :
    innerKernelNumerator fixed x x =
      1 + ∑ j, innerFeature fixed j x ^ 2 := by
  unfold innerKernelNumerator
  apply congrArg (fun z => 1 + z)
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The unnormalized kernel is nonnegative on the diagonal. -/
theorem innerKernelNumerator_diagonal_nonneg {n r : ℕ}
    (fixed : FixedParameters n r) (x : ℝ) :
    0 ≤ innerKernelNumerator fixed x x := by
  rw [innerKernelNumerator_diagonal]
  positivity

/-- The normalized kernel is nonnegative on the diagonal. -/
theorem innerKernel_diagonal_nonneg {n r : ℕ} (fixed : FixedParameters n r)
    (x : ℝ) : 0 ≤ innerKernel fixed x x := by
  unfold innerKernel
  exact mul_nonneg (one_div_nonneg.mpr (by positivity))
    (innerKernelNumerator_diagonal_nonneg fixed x)

/-- A finite double sum of scalar weights factors as one square. -/
private theorem doubleSum_eq_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, f a * f b) = (∑ a ∈ s, f a) ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

/-- The numerator is a finite Gram kernel: its weighted quadratic form is a
sum of squares of the constant and sine-feature coordinates. -/
theorem innerKernelNumerator_gram {n r : ℕ} {α : Type*}
    (fixed : FixedParameters n r) (s : Finset α)
    (points : α → ℝ) (coefficients : α → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, coefficients a * coefficients b *
      innerKernelNumerator fixed (points a) (points b)) =
      (∑ a ∈ s, coefficients a) ^ 2 +
        ∑ j, (∑ a ∈ s,
          coefficients a * innerFeature fixed j (points a)) ^ 2 := by
  have hFeature (j : Fin n) :
      (∑ a ∈ s, ∑ b ∈ s, coefficients a * coefficients b *
        (innerFeature fixed j (points a) * innerFeature fixed j (points b))) =
        (∑ a ∈ s, coefficients a * innerFeature fixed j (points a)) ^ 2 := by
    calc
      (∑ a ∈ s, ∑ b ∈ s, coefficients a * coefficients b *
        (innerFeature fixed j (points a) * innerFeature fixed j (points b))) =
        ∑ a ∈ s, ∑ b ∈ s,
          (coefficients a * innerFeature fixed j (points a)) *
            (coefficients b * innerFeature fixed j (points b)) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ring
      _ = _ := doubleSum_eq_sq s fun a =>
        coefficients a * innerFeature fixed j (points a)
  have hTriple :
      (∑ a ∈ s, ∑ b ∈ s, ∑ j, coefficients a * coefficients b *
        (innerFeature fixed j (points a) * innerFeature fixed j (points b))) =
        ∑ j, ∑ a ∈ s, ∑ b ∈ s, coefficients a * coefficients b *
          (innerFeature fixed j (points a) * innerFeature fixed j (points b)) := by
    calc
      (∑ a ∈ s, ∑ b ∈ s, ∑ j, coefficients a * coefficients b *
        (innerFeature fixed j (points a) * innerFeature fixed j (points b))) =
        ∑ a ∈ s, ∑ j, ∑ b ∈ s, coefficients a * coefficients b *
          (innerFeature fixed j (points a) * innerFeature fixed j (points b)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  have hExpansion :
      (∑ a ∈ s, ∑ b ∈ s, coefficients a * coefficients b *
        innerKernelNumerator fixed (points a) (points b)) =
        (∑ a ∈ s, ∑ b ∈ s, coefficients a * coefficients b) +
        ∑ j, ∑ a ∈ s, ∑ b ∈ s, coefficients a * coefficients b *
          (innerFeature fixed j (points a) * innerFeature fixed j (points b)) := by
    simp only [innerKernelNumerator, mul_add, mul_one, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [hTriple]
  rw [hExpansion, doubleSum_eq_sq]
  apply congrArg (fun z => (∑ a ∈ s, coefficients a) ^ 2 + z)
  apply Finset.sum_congr rfl
  intro j _
  exact hFeature j

/-- The unnormalized finite kernel is positive semidefinite. -/
theorem innerKernelNumerator_gram_nonneg {n r : ℕ} {α : Type*}
    (fixed : FixedParameters n r) (s : Finset α)
    (points : α → ℝ) (coefficients : α → ℝ) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, coefficients a * coefficients b *
      innerKernelNumerator fixed (points a) (points b) := by
  rw [innerKernelNumerator_gram]
  positivity

/-- The normalized finite kernel is positive semidefinite. -/
theorem innerKernel_gram_nonneg {n r : ℕ} {α : Type*}
    (fixed : FixedParameters n r) (s : Finset α)
    (points : α → ℝ) (coefficients : α → ℝ) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, coefficients a * coefficients b *
      innerKernel fixed (points a) (points b) := by
  have hscale :
      (∑ a ∈ s, ∑ b ∈ s, coefficients a * coefficients b *
        innerKernel fixed (points a) (points b)) =
        (1 / (n : ℝ)) *
          (∑ a ∈ s, ∑ b ∈ s, coefficients a * coefficients b *
            innerKernelNumerator fixed (points a) (points b)) := by
    unfold innerKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hscale]
  exact mul_nonneg (one_div_nonneg.mpr (by positivity))
    (innerKernelNumerator_gram_nonneg fixed s points coefficients)

/-- The unnormalized kernel numerator has the uniform finite-feature bound
following solely from `|sin| ≤ 1`. -/
theorem abs_innerKernelNumerator_le {n r : ℕ} (fixed : FixedParameters n r)
    (x y : ℝ) : |innerKernelNumerator fixed x y| ≤ (n : ℝ) + 1 := by
  have hterm (j : Fin n) :
      |innerFeature fixed j x * innerFeature fixed j y| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_innerFeature_le_one fixed j x)
      (abs_nonneg _) (abs_innerFeature_le_one fixed j y)
  calc
    |innerKernelNumerator fixed x y| =
        |1 + ∑ j, innerFeature fixed j x * innerFeature fixed j y| := by
          rfl
    _ ≤ |1| + |∑ j, innerFeature fixed j x * innerFeature fixed j y| :=
      abs_add_le _ _
    _ ≤ 1 + ∑ j, |innerFeature fixed j x * innerFeature fixed j y| := by
      simpa only [abs_one, add_comm] using
        add_le_add_left (Finset.abs_sum_le_sum_abs
          (fun j => innerFeature fixed j x * innerFeature fixed j y) Finset.univ) 1
    _ ≤ 1 + ∑ _j : Fin n, (1 : ℝ) := by
      simpa only [add_comm] using add_le_add_left
        (Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j) 1
    _ = (n : ℝ) + 1 := by
      simp [add_comm]

/-- The normalized kernel inherits the corresponding width-scaled uniform
bound without any nonzero-width hypothesis. -/
theorem abs_innerKernel_le_widthScaled {n r : ℕ} (fixed : FixedParameters n r)
    (x y : ℝ) :
    |innerKernel fixed x y| ≤ |1 / (n : ℝ)| * ((n : ℝ) + 1) := by
  unfold innerKernel
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_innerKernelNumerator_le fixed x y)
    (abs_nonneg _)

/-- At positive width, normalization gives the dimension-free bound two. -/
theorem abs_innerKernel_le_two {n r : ℕ} (fixed : FixedParameters n r)
    (hn : 0 < n) (x y : ℝ) : |innerKernel fixed x y| ≤ 2 := by
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnOne : (1 : ℝ) ≤ n := by
    exact_mod_cast Nat.succ_le_iff.mpr hn
  calc
    |innerKernel fixed x y| ≤ |1 / (n : ℝ)| * ((n : ℝ) + 1) :=
      abs_innerKernel_le_widthScaled fixed x y
    _ = ((n : ℝ) + 1) / (n : ℝ) := by
      rw [abs_of_pos (one_div_pos.mpr hnReal)]
      field_simp
    _ ≤ 2 := by
      apply (div_le_iff₀ hnReal).2
      linarith [hnOne]

end

end MMNNTrain
