import MMNNTrain.Dynamics.Descent.CandidateRadiusBudget

/-!
# The manuscript's normalized stopped-ball displacement

The kernel perturbation uses `2 sqrt (n/r) rho`, rather than the unnormalized
coordinatewise radius.  At the paper radius, its square cancels the ambient
width `n` against the PL scale `n * mu`.
-/

namespace MMNNTrain

noncomputable section

/-- Hidden-curve displacement in the manuscript's normalized kernel scale. -/
def paperNormalizedStoppedDisplacement (n r : ℕ) (rho : ℝ) : ℝ :=
  2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * rho

theorem paperNormalizedStoppedDisplacement_nonneg (n r : ℕ) {rho : ℝ}
    (hrho : 0 ≤ rho) : 0 ≤ paperNormalizedStoppedDisplacement n r rho := by
  unfold paperNormalizedStoppedDisplacement
  positivity

/-- The exact squared scale makes the crucial width cancellation explicit. -/
theorem paperNormalizedStoppedDisplacement_paperRadius_sq
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {E epsilon mu : ℝ} (hE : 0 ≤ E) (hmu : 0 < mu)
    (hlog : 0 ≤ Real.log (2 * E / epsilon)) :
    paperNormalizedStoppedDisplacement n r
        (paperStoppedRadius E epsilon ((n : ℝ) * mu)) ^ 2 =
      128 * E / ((r : ℝ) * mu) * Real.log (2 * E / epsilon) := by
  have hnreal : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrreal : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hratio : 0 ≤ (n : ℝ) / (r : ℝ) := by positivity
  rw [paperNormalizedStoppedDisplacement, mul_pow, mul_pow,
    Real.sq_sqrt hratio, paperStoppedRadius_sq hE (mul_pos hnreal hmu) hlog]
  field_simp
  ring

/-- The normalized output-feature displacement `u_rho`. -/
def paperNormalizedOutputDisplacement (L d : ℝ) : ℝ := (L + 1) * d

/-- The manuscript's full normalized covariance-kernel perturbation `delta_rho`. -/
def paperNormalizedKernelPerturbation (L d : ℝ) : ℝ :=
  8 * d + 4 * paperNormalizedOutputDisplacement L d *
    (2 * L + paperNormalizedOutputDisplacement L d)

/-- On the stipulated small ball, the kernel error is linear in the normalized
displacement, with no factor of the ambient width. -/
theorem paperNormalizedKernelPerturbation_le_linear
    {L d : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d) (hdone : d ≤ 1) :
    paperNormalizedKernelPerturbation L d ≤
      (8 + 4 * (L + 1) * (3 * L + 1)) * d := by
  have hfactor : 0 ≤ (L + 1) * d := mul_nonneg (by linarith) hd
  have hinner : 2 * L + (L + 1) * d ≤ 3 * L + 1 := by
    nlinarith [mul_nonneg (show 0 ≤ L + 1 by linarith) (show 0 ≤ 1 - d by linarith)]
  have hmul := mul_le_mul_of_nonneg_left hinner
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hfactor)
  unfold paperNormalizedKernelPerturbation paperNormalizedOutputDisplacement
  nlinarith [hmul]

/-- A width-free scalar energy budget implies the manuscript's small-radius
test.  This isolates the budget a later probabilistic schedule must supply. -/
theorem paperNormalizedStoppedDisplacement_paperRadius_le_one
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {E epsilon mu : ℝ} (hE : 0 ≤ E) (hmu : 0 < mu)
    (hlog : 0 ≤ Real.log (2 * E / epsilon))
    (hbudget :
      128 * E / ((r : ℝ) * mu) * Real.log (2 * E / epsilon) ≤ 1) :
    paperNormalizedStoppedDisplacement n r
      (paperStoppedRadius E epsilon ((n : ℝ) * mu)) ≤ 1 := by
  have hdnonneg := paperNormalizedStoppedDisplacement_nonneg n r
    (paperStoppedRadius_nonneg E epsilon ((n : ℝ) * mu))
  have hsq := paperNormalizedStoppedDisplacement_paperRadius_sq
    hn hr hE hmu hlog
  nlinarith

/-- The manuscript's first terminal kernel test follows from a purely scalar,
width-free squared budget. -/
theorem paperNormalizedKernelPerturbation_paperRadius_le_eighthRidge
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {E epsilon mu L : ℝ} (hE : 0 ≤ E) (hmu : 0 < mu)
    (hL : 0 ≤ L) (hlog : 0 ≤ Real.log (2 * E / epsilon))
    (hsmall :
      128 * E / ((r : ℝ) * mu) * Real.log (2 * E / epsilon) ≤ 1)
    (hbudget :
      (8 + 4 * (L + 1) * (3 * L + 1)) ^ 2 *
        (128 * E / ((r : ℝ) * mu) * Real.log (2 * E / epsilon)) ≤
          (mu / 8) ^ 2) :
    paperNormalizedKernelPerturbation L
        (paperNormalizedStoppedDisplacement n r
          (paperStoppedRadius E epsilon ((n : ℝ) * mu))) ≤ mu / 8 := by
  let d := paperNormalizedStoppedDisplacement n r
    (paperStoppedRadius E epsilon ((n : ℝ) * mu))
  let C := 8 + 4 * (L + 1) * (3 * L + 1)
  have hdnonneg : 0 ≤ d := paperNormalizedStoppedDisplacement_nonneg n r
    (paperStoppedRadius_nonneg E epsilon ((n : ℝ) * mu))
  have hdone : d ≤ 1 := paperNormalizedStoppedDisplacement_paperRadius_le_one
    hn hr hE hmu hlog hsmall
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsq : d ^ 2 =
      128 * E / ((r : ℝ) * mu) * Real.log (2 * E / epsilon) :=
    paperNormalizedStoppedDisplacement_paperRadius_sq hn hr hE hmu hlog
  have hCd : C * d ≤ mu / 8 := by
    have hsqBudget : (C * d) ^ 2 ≤ (mu / 8) ^ 2 := by
      rw [mul_pow, hsq]
      exact hbudget
    nlinarith [mul_nonneg hC hdnonneg]
  exact (paperNormalizedKernelPerturbation_le_linear hL hdnonneg hdone).trans hCd

#print axioms paperNormalizedStoppedDisplacement_paperRadius_sq
#print axioms paperNormalizedKernelPerturbation_le_linear
#print axioms paperNormalizedStoppedDisplacement_paperRadius_le_one
#print axioms paperNormalizedKernelPerturbation_paperRadius_le_eighthRidge

end

end MMNNTrain
