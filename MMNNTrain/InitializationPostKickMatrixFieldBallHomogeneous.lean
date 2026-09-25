import MMNNTrain.InitializationPostKickCombinedFieldGoodEvent

/-!
# Homogeneous use of the initialized matrix-field ball event

The Gaussian event is stated on unit directions. Hidden-response transport
and matrix polarization require the same bound on arbitrary directions.
This deterministic normalization also permits the hidden site to depend on
the initialization sample.
-/

namespace MMNNTrain

noncomputable section

/-- A bound on unit quadratic projections of the signed initialized field
extends homogeneously to every hidden direction. -/
theorem postKickAnchoredMatrixFieldQuadratic_abs_le_of_unit_bound
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B A : Fin n → ℝ)
    (z : Fin r → ℝ) (C : ℝ)
    (hunit : ∀ u : Fin r → ℝ, (∑ i, u i ^ 2) = 1 →
      |postKickAnchoredMatrixFieldQuadratic W B z u A| ≤ C)
    (u : Fin r → ℝ) :
    |postKickAnchoredMatrixFieldQuadratic W B z u A| ≤
      C * ∑ i, u i ^ 2 := by
  let S : ℝ := ∑ i, u i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hzero : S = 0
  · have hu0 (i : Fin r) : u i = 0 := by
      have hi : u i ^ 2 ≤ S :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
      nlinarith [sq_nonneg (u i)]
    simp [postKickAnchoredMatrixFieldQuadratic, hu0, S]
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    let s := Real.sqrt S
    have hs : 0 < s := Real.sqrt_pos.2 hSpos
    let v : Fin r → ℝ := fun i ↦ u i / s
    have hvunit : (∑ i, v i ^ 2) = 1 := by
      dsimp [v]
      calc
        (∑ i, (u i / s) ^ 2) = S / s ^ 2 := by
          simp only [div_pow, ← Finset.sum_div]
          rfl
        _ = 1 := by rw [Real.sq_sqrt hSpos.le]; exact div_self (ne_of_gt hSpos)
    have hproj (k : Fin n) :
        (∑ i, u i * W k i) = s * (∑ i, v i * W k i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [v]
      field_simp [ne_of_gt hs]
    have hscale : postKickAnchoredMatrixFieldQuadratic W B z u A =
        S * postKickAnchoredMatrixFieldQuadratic W B z v A := by
      unfold postKickAnchoredMatrixFieldQuadratic
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hproj, ← Real.sq_sqrt hSpos.le]
      ring
    rw [hscale, abs_mul, abs_of_nonneg hS]
    change S * |postKickAnchoredMatrixFieldQuadratic W B z v A| ≤ C * S
    calc
      S * |postKickAnchoredMatrixFieldQuadratic W B z v A| ≤ S * C :=
        mul_le_mul_of_nonneg_left (hunit v hvunit) hS
      _ = C * S := by ring

/-- Outside the concrete matrix-field failure event, every direction has
the homogeneous bound at every site of the declared hidden ball. -/
theorem postKickInitializedMatrixField_ball_abs_le_homogeneous
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    {radius T H : ℝ}
    (hgood : sample ∉ initializationPostKickMatrixFieldBallBadEvent
      n r radius T H)
    (z u : Fin r → ℝ) (hz : ∑ i, z i ^ 2 ≤ radius ^ 2) :
    |postKickAnchoredMatrixFieldQuadratic
      (decodeInitialization sample).1.outerWeight
      (decodeInitialization sample).1.outerBias z u
      (initializationOutputAmplitudeVector n r sample)| ≤
        (T + H) * ∑ i, u i ^ 2 := by
  apply postKickAnchoredMatrixFieldQuadratic_abs_le_of_unit_bound _ _ _ _ _ _ u
  intro v hv
  exact le_of_not_gt fun hbad ↦ hgood ⟨z, v, hz, hv, hbad⟩

#print axioms postKickAnchoredMatrixFieldQuadratic_abs_le_of_unit_bound
#print axioms postKickInitializedMatrixField_ball_abs_le_homogeneous

end

end MMNNTrain
