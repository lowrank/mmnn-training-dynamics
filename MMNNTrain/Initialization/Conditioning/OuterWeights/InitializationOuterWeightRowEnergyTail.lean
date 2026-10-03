import MMNNTrain.Initialization.ProbabilityBounds.InitializationMaxTails

/-!
Finite-union control of the squared Euclidean energy of initialized
outer-weight rows.

This deliberately reuses the scalar Gaussian tail rather than introducing a
chi-square library.  The resulting exponential bound has a finite row-width
prefactor, but its threshold scale is the useful row-energy scale.  It is
independent of any hidden-field or training assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The event that initialized outer row `k` has squared Euclidean energy at
least `τ`. -/
def outerWeightRowEnergyTailEvent (n r : ℕ) (k : Fin n) (τ : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | τ ≤ ∑ i, z (.outerWeight k i : InitializationCoordinate n r) ^ 2}

/-- The event that some initialized outer row has squared Euclidean energy at
least `τ`. -/
def allOuterWeightRowEnergyTailEvent (n r : ℕ) (τ : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  ⋃ k, outerWeightRowEnergyTailEvent n r k τ

/-- A row-energy exceedance forces one coordinate to exceed the square-root
average threshold.  This is the economical finite-dimensional replacement
for a chi-square tail calculation. -/
theorem outerWeightRowEnergyTailEvent_subset_iUnion_outerWeightAbsTailEvent
    (n r : ℕ) (hr : r ≠ 0) (k : Fin n) {τ : ℝ} (hτ : 0 ≤ τ) :
    outerWeightRowEnergyTailEvent n r k τ ⊆
      ⋃ i : Fin r, outerWeightAbsTailEvent n r k i
        (Real.sqrt (τ / (r : ℝ))) := by
  intro z hz
  change τ ≤ ∑ i, z (.outerWeight k i : InitializationCoordinate n r) ^ 2 at hz
  by_contra hcover
  simp only [Set.mem_iUnion, outerWeightAbsTailEvent, Set.mem_ofPred_eq] at hcover
  push Not at hcover
  have hrPos : 0 < r := Nat.pos_of_ne_zero hr
  let i0 : Fin r := ⟨0, hrPos⟩
  have huniv : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨i0, Finset.mem_univ _⟩
  have hdiv_nonneg : 0 ≤ τ / (r : ℝ) :=
    div_nonneg hτ (Nat.cast_nonneg r)
  have hcoordinate_lt : ∀ i : Fin r,
      |z (.outerWeight k i : InitializationCoordinate n r)| <
        Real.sqrt (τ / (r : ℝ)) := by
    intro i
    exact hcover i
  have hsquare_lt : ∀ i : Fin r,
      z (.outerWeight k i : InitializationCoordinate n r) ^ 2 < τ / (r : ℝ) := by
    intro i
    calc
      z (.outerWeight k i : InitializationCoordinate n r) ^ 2 =
          |z (.outerWeight k i : InitializationCoordinate n r)| ^ 2 := by
            symm
            exact sq_abs _
      _ < Real.sqrt (τ / (r : ℝ)) ^ 2 :=
        (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr (hcoordinate_lt i)
      _ = τ / (r : ℝ) := Real.sq_sqrt hdiv_nonneg
  have hsum_lt :
      (∑ i, z (.outerWeight k i : InitializationCoordinate n r) ^ 2) <
        ∑ _i : Fin r, τ / (r : ℝ) :=
    Finset.sum_lt_sum_of_nonempty huniv fun i _ => hsquare_lt i
  have hsum_const : (∑ _i : Fin r, τ / (r : ℝ)) = τ := by
    have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  exact (not_lt_of_ge hz) (by simpa only [hsum_const] using hsum_lt)

/-- A finite-coordinate Gaussian union bound for one outer-row squared
energy. -/
theorem initialization_outerWeight_row_energy_tail_measureReal_le_coordinate_union
    (n r : ℕ) (hr : r ≠ 0) (k : Fin n) {τ : ℝ} (hτ : 0 ≤ τ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (outerWeightRowEnergyTailEvent n r k τ) ≤
      ∑ _i : Fin r, 2 * Real.exp
        (-Real.sqrt (τ / (r : ℝ)) ^ 2 /
          (2 * (outerWeightVariance r : ℝ))) := by
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (outerWeightRowEnergyTailEvent n r k τ) ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (⋃ i : Fin r, outerWeightAbsTailEvent n r k i
            (Real.sqrt (τ / (r : ℝ)))) :=
      measureReal_mono
        (outerWeightRowEnergyTailEvent_subset_iUnion_outerWeightAbsTailEvent
          n r hr k hτ)
    _ ≤ ∑ i : Fin r, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (outerWeightAbsTailEvent n r k i (Real.sqrt (τ / (r : ℝ)))) :=
      measureReal_iUnion_fintype_le (fun i : Fin r =>
        outerWeightAbsTailEvent n r k i (Real.sqrt (τ / (r : ℝ))))
    _ ≤ ∑ _i : Fin r, 2 * Real.exp
        (-Real.sqrt (τ / (r : ℝ)) ^ 2 /
          (2 * (outerWeightVariance r : ℝ))) := by
      apply Finset.sum_le_sum
      intro i _
      exact initialization_outerWeight_absTail_measure_le n r k i (Real.sqrt_nonneg _)

/-- With the initialization variance `(3r)⁻¹`, one outer-row energy has the
explicit finite-union tail `2 r exp (-3 τ / 2)`. -/
theorem initialization_outerWeight_row_energy_tail_measureReal_le_two_mul_r_mul_exp
    (n r : ℕ) (hr : r ≠ 0) (k : Fin n) {τ : ℝ} (hτ : 0 ≤ τ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (outerWeightRowEnergyTailEvent n r k τ) ≤
      2 * (r : ℝ) * Real.exp (-(3 * τ / 2)) := by
  have hrReal : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hdiv_nonneg : 0 ≤ τ / (r : ℝ) :=
    div_nonneg hτ (Nat.cast_nonneg r)
  have hexponent :
      -Real.sqrt (τ / (r : ℝ)) ^ 2 /
          (2 * (outerWeightVariance r : ℝ)) = -(3 * τ / 2) := by
    rw [Real.sq_sqrt hdiv_nonneg, outerWeightVariance_coe]
    field_simp
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (outerWeightRowEnergyTailEvent n r k τ) ≤
        ∑ _i : Fin r, 2 * Real.exp
          (-Real.sqrt (τ / (r : ℝ)) ^ 2 /
            (2 * (outerWeightVariance r : ℝ))) :=
      initialization_outerWeight_row_energy_tail_measureReal_le_coordinate_union
        n r hr k hτ
    _ = ∑ _i : Fin r, 2 * Real.exp (-(3 * τ / 2)) := by
      simp only [hexponent]
    _ = 2 * (r : ℝ) * Real.exp (-(3 * τ / 2)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring

/-- Finite union over the output rows preserves the row-energy tail. -/
theorem initialization_allOuterWeight_row_energy_tail_measureReal_le_two_mul_n_mul_r_mul_exp
    (n r : ℕ) (hr : r ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (allOuterWeightRowEnergyTailEvent n r τ) ≤
      2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * τ / 2)) := by
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (allOuterWeightRowEnergyTailEvent n r τ) =
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (⋃ k : Fin n, outerWeightRowEnergyTailEvent n r k τ) := rfl
    _ ≤ ∑ k : Fin n, (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (outerWeightRowEnergyTailEvent n r k τ) :=
      measureReal_iUnion_fintype_le (fun k : Fin n =>
        outerWeightRowEnergyTailEvent n r k τ)
    _ ≤ ∑ _k : Fin n, 2 * (r : ℝ) * Real.exp (-(3 * τ / 2)) := by
      apply Finset.sum_le_sum
      intro k _
      exact initialization_outerWeight_row_energy_tail_measureReal_le_two_mul_r_mul_exp
        n r hr k hτ
    _ = 2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * τ / 2)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring

end

end MMNNTrain
