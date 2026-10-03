import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickResponseMatrixPrimitive

/-!
# Directional row-fourth moments control adaptive matrix perturbations

The estimate is deterministic and uniform in the phase. It is the sharp
transfer needed for the adaptive output-amplitude part of the matrix field;
the Gaussian row-fourth probability event is a separate input.
-/

namespace MMNNTrain

noncomputable section

/-- Cauchy--Schwarz bounds the sine-weighted matrix quadratic by the
amplitude energy times the directional fourth moment, independently of the
hidden value and outer phases. -/
theorem postKickAnchoredMatrixFieldQuadratic_sq_le_amplitudeEnergy_mul_rowFourth
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) (A : Fin n → ℝ) :
    postKickAnchoredMatrixFieldQuadratic W B z u A ^ 2 ≤
      (∑ k, A k ^ 2) * (∑ k, (∑ i, u i * W k i) ^ 4) := by
  let q : Fin n → ℝ := fun k ↦ ∑ i, u i * W k i
  let s : Fin n → ℝ := fun k ↦ Real.sin (B k + ∑ i, W k i * z i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    A (fun k ↦ q k ^ 2 * s k)
  have hs (k : Fin n) : s k ^ 2 ≤ 1 := by
    dsimp [s]
    have habs := Real.abs_sin_le_one (B k + ∑ i, W k i * z i)
    have hmul : 0 ≤
        (1 - |Real.sin (B k + ∑ i, W k i * z i)|) *
          (|Real.sin (B k + ∑ i, W k i * z i)| + 1) :=
      mul_nonneg (sub_nonneg.mpr habs)
        (add_nonneg (abs_nonneg _) zero_le_one)
    nlinarith [sq_abs (Real.sin (B k + ∑ i, W k i * z i)),
      hmul]
  have hterm (k : Fin n) : (q k ^ 2 * s k) ^ 2 ≤ (q k) ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg (q k ^ 2)) (sub_nonneg.mpr (hs k))]
  have hsum : (∑ k, (q k ^ 2 * s k) ^ 2) ≤ ∑ k, (q k) ^ 4 :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  have ha : 0 ≤ (∑ k, A k ^ 2) := Finset.sum_nonneg fun k _ ↦ sq_nonneg (A k)
  have hmul := mul_le_mul_of_nonneg_left hsum ha
  have hrep : postKickAnchoredMatrixFieldQuadratic W B z u A =
      ∑ k, A k * (q k ^ 2 * s k) := by
    unfold postKickAnchoredMatrixFieldQuadratic
    apply Finset.sum_congr rfl
    intro k _
    dsimp [q, s]
    ring
  rw [hrep]
  exact hcs.trans hmul

/-- A homogeneous directional fourth-moment event gives a phase-uniform
matrix cap for any (possibly adaptive) amplitude perturbation. -/
theorem postKickAnchoredMatrixFieldQuadratic_abs_le_of_rowFourth_amplitudeEnergy
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (A : Fin n → ℝ) (F M : ℝ) (hM : 0 ≤ M)
    (hfourth : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * W k i) ^ 4) ≤ F * (∑ i, u i ^ 2) ^ 2)
    (henergy : F * (∑ k, A k ^ 2) ≤ M ^ 2)
    (z u : Fin r → ℝ) :
    |postKickAnchoredMatrixFieldQuadratic W B z u A| ≤
      M * ∑ i, u i ^ 2 := by
  have hsq := postKickAnchoredMatrixFieldQuadratic_sq_le_amplitudeEnergy_mul_rowFourth
    W B z u A
  have ha : 0 ≤ (∑ k, A k ^ 2) := Finset.sum_nonneg fun k _ ↦ sq_nonneg (A k)
  have hu : 0 ≤ (∑ i, u i ^ 2) := Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)
  have hfourth' := mul_le_mul_of_nonneg_left (hfourth u) ha
  have henergy' := mul_le_mul_of_nonneg_right henergy (sq_nonneg (∑ i, u i ^ 2))
  have hbound : postKickAnchoredMatrixFieldQuadratic W B z u A ^ 2 ≤
      (M * ∑ i, u i ^ 2) ^ 2 := by
    calc
      _ ≤ (∑ k, A k ^ 2) * (∑ k, (∑ i, u i * W k i) ^ 4) := hsq
      _ ≤ (∑ k, A k ^ 2) * (F * (∑ i, u i ^ 2) ^ 2) := hfourth'
      _ = (F * (∑ k, A k ^ 2)) * (∑ i, u i ^ 2) ^ 2 := by ring
      _ ≤ M ^ 2 * (∑ i, u i ^ 2) ^ 2 := henergy'
      _ = (M * ∑ i, u i ^ 2) ^ 2 := by ring
  nlinarith [sq_abs (postKickAnchoredMatrixFieldQuadratic W B z u A),
    mul_nonneg hM hu, abs_nonneg (postKickAnchoredMatrixFieldQuadratic W B z u A)]

#print axioms postKickAnchoredMatrixFieldQuadratic_abs_le_of_rowFourth_amplitudeEnergy

end

end MMNNTrain
