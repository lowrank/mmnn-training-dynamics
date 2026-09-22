import Mathlib.Tactic

/-!
Deterministic bounded-difference input for a degree-three empirical
five-matrix entry.

Mathlib currently provides Azuma--Hoeffding for already constructed
sub-Gaussian martingale differences, but no direct McDiarmid theorem for a
function on a finite product.  This file records the replacement-coordinate
sensitivity needed to build that probabilistic layer later.
-/

namespace MMNNTrain

noncomputable section

/-- A finite sum changes by at most `D` when only one summand changes by at
most `D`. -/
private theorem abs_sum_sub_sum_le_of_eq_off
    {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) (f g : ι → ℝ) {D : ℝ}
    (heq : ∀ a, a ≠ k → f a = g a) (hk : |f k - g k| ≤ D) :
    |∑ a, f a - ∑ a, g a| ≤ D := by
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single k]
  · exact hk
  · intro a _ hak
    exact sub_eq_zero.mpr (heq a hak)
  · simp

/-- Uniform termwise changes sum to at most cardinality times the common
bound. -/
private theorem abs_sum_sub_sum_le_card_mul
    {ι : Type*} [Fintype ι] (f g : ι → ℝ) {D : ℝ}
    (hD : ∀ a, |f a - g a| ≤ D) :
    |∑ a, f a - ∑ a, g a| ≤ (Fintype.card ι : ℝ) * D := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ a, (f a - g a)| ≤ ∑ a, |f a - g a| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ _a : ι, D := Finset.sum_le_sum fun a _ ↦ hD a
    _ = (Fintype.card ι : ℝ) * D := by simp

/-- The corresponding bound for a double sum. -/
private theorem abs_double_sum_sub_double_sum_le_card_sq
    {ι : Type*} [Fintype ι] (f g : ι → ι → ℝ) {D : ℝ}
    (hD : ∀ a b, |f a b - g a b| ≤ D) :
    |(∑ a, ∑ b, f a b) - ∑ a, ∑ b, g a b| ≤
      (Fintype.card ι : ℝ) ^ 2 * D := by
  have hinner (a : ι) :
      |(∑ b, f a b) - ∑ b, g a b| ≤ (Fintype.card ι : ℝ) * D :=
    abs_sum_sub_sum_le_card_mul (f a) (g a) (hD a)
  calc
    |(∑ a, ∑ b, f a b) - ∑ a, ∑ b, g a b| ≤
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * D) :=
      abs_sum_sub_sum_le_card_mul (fun a ↦ ∑ b, f a b) (fun a ↦ ∑ b, g a b) hinner
    _ = (Fintype.card ι : ℝ) ^ 2 * D := by ring

/-- A normalized ordered-triple empirical statistic representing one entry
of a five-by-five matrix. -/
def boundedDegreeThreeFiveMatrixEntryStatistic {α : Type*} (m : ℕ)
    (summand : Fin 5 → Fin 5 → α → α → α → ℝ) (i j : Fin 5)
    (sample : Fin m → α) : ℝ :=
  ((m : ℝ) ^ 3)⁻¹ *
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
      summand i j (sample a) (sample b) (sample c)

/-- Replacing one sampled row changes a bounded degree-three empirical entry
by at most `6 C / m`.  Ordered triples with repeated indices are allowed; the
three telescoping slots safely overcount them. -/
theorem abs_boundedDegreeThreeFiveMatrixEntryStatistic_sub_le_of_replace_one
    {α : Type*} {m : ℕ} (hm : 0 < m)
    (summand : Fin 5 → Fin 5 → α → α → α → ℝ) (i j : Fin 5)
    (sample sample' : Fin m → α) (k : Fin m) {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ a b c, |summand i j a b c| ≤ C)
    (hreplace : ∀ q, q ≠ k → sample q = sample' q) :
    |boundedDegreeThreeFiveMatrixEntryStatistic m summand i j sample -
      boundedDegreeThreeFiveMatrixEntryStatistic m summand i j sample'| ≤
        6 * C / (m : ℝ) := by
  let S₀ := ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
    summand i j (sample a) (sample b) (sample c)
  let S₁ := ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
    summand i j (sample' a) (sample b) (sample c)
  let S₂ := ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
    summand i j (sample' a) (sample' b) (sample c)
  let S₃ := ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
    summand i j (sample' a) (sample' b) (sample' c)
  have hterm (a b c a' b' c' : α) :
      |summand i j a b c - summand i j a' b' c'| ≤ 2 * C := by
    calc
      |summand i j a b c - summand i j a' b' c'| ≤
          |summand i j a b c| + |summand i j a' b' c'| := abs_sub _ _
      _ ≤ C + C := add_le_add (hbound a b c) (hbound a' b' c')
      _ = 2 * C := by ring
  have h01 : |S₀ - S₁| ≤ 2 * (m : ℝ) ^ 2 * C := by
    have houter := abs_sum_sub_sum_le_of_eq_off k
      (fun a ↦ ∑ b : Fin m, ∑ c : Fin m,
        summand i j (sample a) (sample b) (sample c))
      (fun a ↦ ∑ b : Fin m, ∑ c : Fin m,
        summand i j (sample' a) (sample b) (sample c)) (D := (m : ℝ) ^ 2 * (2 * C))
      (by
        intro a hak
        rw [hreplace a hak])
      (by
        have hdouble := abs_double_sum_sub_double_sum_le_card_sq (ι := Fin m)
          (fun b c : Fin m ↦ summand i j (sample k) (sample b) (sample c))
          (fun b c : Fin m ↦ summand i j (sample' k) (sample b) (sample c))
          (fun b c ↦ hterm _ _ _ _ _ _)
        simpa using hdouble)
    simpa only [S₀, S₁] using (houter.trans_eq (by ring))
  have h12 : |S₁ - S₂| ≤ 2 * (m : ℝ) ^ 2 * C := by
    have hmiddle (a : Fin m) :
        |(∑ b : Fin m, ∑ c : Fin m,
            summand i j (sample' a) (sample b) (sample c)) -
          ∑ b : Fin m, ∑ c : Fin m,
            summand i j (sample' a) (sample' b) (sample c)| ≤
            (m : ℝ) * (2 * C) := by
      apply abs_sum_sub_sum_le_of_eq_off k
      · intro b hbk
        rw [hreplace b hbk]
      · have hc := abs_sum_sub_sum_le_card_mul
          (fun c : Fin m ↦ summand i j (sample' a) (sample k) (sample c))
          (fun c : Fin m ↦ summand i j (sample' a) (sample' k) (sample c))
          (fun c ↦ hterm _ _ _ _ _ _)
        simpa using hc
    have hout := abs_sum_sub_sum_le_card_mul
      (fun a : Fin m ↦ ∑ b : Fin m, ∑ c : Fin m,
        summand i j (sample' a) (sample b) (sample c))
      (fun a : Fin m ↦ ∑ b : Fin m, ∑ c : Fin m,
        summand i j (sample' a) (sample' b) (sample c)) hmiddle
    change |S₁ - S₂| ≤ _ at hout
    calc
      |S₁ - S₂| ≤ (m : ℝ) * ((m : ℝ) * (2 * C)) := by simpa using hout
      _ = 2 * (m : ℝ) ^ 2 * C := by ring
  have h23 : |S₂ - S₃| ≤ 2 * (m : ℝ) ^ 2 * C := by
    have hinner (a b : Fin m) :
        |(∑ c : Fin m, summand i j (sample' a) (sample' b) (sample c)) -
          ∑ c : Fin m, summand i j (sample' a) (sample' b) (sample' c)| ≤ 2 * C := by
      apply abs_sum_sub_sum_le_of_eq_off k
      · intro c hck
        rw [hreplace c hck]
      · exact hterm _ _ _ _ _ _
    have hdouble := abs_double_sum_sub_double_sum_le_card_sq
      (fun a b : Fin m ↦ ∑ c : Fin m,
        summand i j (sample' a) (sample' b) (sample c))
      (fun a b : Fin m ↦ ∑ c : Fin m,
        summand i j (sample' a) (sample' b) (sample' c)) hinner
    change |S₂ - S₃| ≤ _ at hdouble
    calc
      |S₂ - S₃| ≤ (m : ℝ) ^ 2 * (2 * C) := by simpa using hdouble
      _ = 2 * (m : ℝ) ^ 2 * C := by ring
  have hraw : |S₀ - S₃| ≤ 6 * (m : ℝ) ^ 2 * C := by
    calc
      |S₀ - S₃| = |(S₀ - S₁) + (S₁ - S₂) + (S₂ - S₃)| := by ring_nf
      _ ≤ |S₀ - S₁| + |S₁ - S₂| + |S₂ - S₃| := by
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
      _ ≤ (2 * (m : ℝ) ^ 2 * C) + (2 * (m : ℝ) ^ 2 * C) +
          (2 * (m : ℝ) ^ 2 * C) := add_le_add (add_le_add h01 h12) h23
      _ = 6 * (m : ℝ) ^ 2 * C := by ring
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  change |((m : ℝ) ^ 3)⁻¹ * S₀ - ((m : ℝ) ^ 3)⁻¹ * S₃| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  calc
    ((m : ℝ) ^ 3)⁻¹ * |S₀ - S₃| ≤
        ((m : ℝ) ^ 3)⁻¹ * (6 * (m : ℝ) ^ 2 * C) := by
      exact mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr (by positivity))
    _ = 6 * C / (m : ℝ) := by field_simp

end

end MMNNTrain
