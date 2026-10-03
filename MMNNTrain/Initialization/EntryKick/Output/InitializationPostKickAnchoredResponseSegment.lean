import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickAnchoredResponseMatrixBridge
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Response transport along a hidden-curve segment

The response has derivative equal to the sine-weighted matrix field applied
bilinearly to the test direction and the curve displacement.  The mean-value
estimate below is the deterministic segment step in the manuscript.  It
keeps the required uniform matrix-field bound explicit.
-/

namespace MMNNTrain

noncomputable section

private theorem hasDerivAt_finite_cosine_response
    {n : ℕ} (a b c : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ k, a k * Real.cos (b k + s * c k))
      (-(∑ k, a k * c k * Real.sin (b k + t * c k))) t := by
  have hterm (k : Fin n) :
      HasDerivAt (fun s : ℝ ↦ a k * Real.cos (b k + s * c k))
        (-(a k * c k * Real.sin (b k + t * c k))) t := by
    have hphase : HasDerivAt (fun s : ℝ ↦ b k + s * c k) (c k) t := by
      have hconst : HasDerivAt (fun _ : ℝ ↦ b k) 0 t := hasDerivAt_const t _
      have hlin : HasDerivAt (fun s : ℝ ↦ s * c k) (c k) t := by
        simpa using (hasDerivAt_id t).mul_const (c k)
      have h' : HasDerivAt (fun s : ℝ ↦ b k + s * c k) (0 + c k) t := by
        apply HasDerivAt.congr_of_eventuallyEq (hconst.add hlin)
        exact Filter.Eventually.of_forall (fun s ↦ rfl)
      simpa only [zero_add] using h'
    have h := (hphase.cos.const_mul (a k))
    have h' : HasDerivAt (fun s : ℝ ↦ a k * Real.cos (b k + s * c k))
        (a k * (-Real.sin (b k + t * c k) * c k)) t := by
      apply HasDerivAt.congr_of_eventuallyEq h
      exact Filter.Eventually.of_forall (fun s ↦ rfl)
    convert h' using 1
    ring
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (A := fun k (s : ℝ) ↦ a k * Real.cos (b k + s * c k))
    (A' := fun k ↦ -(a k * c k * Real.sin (b k + t * c k)))
    (fun k _ ↦ hterm k)
  have hsum' : HasDerivAt (fun s ↦ ∑ k, a k * Real.cos (b k + s * c k))
      (∑ k, -(a k * c k * Real.sin (b k + t * c k))) t := by
    apply HasDerivAt.congr_of_eventuallyEq hsum
    exact Filter.Eventually.of_forall (fun s ↦ by rw [Finset.sum_apply])
  simpa only [Finset.sum_neg_distrib] using hsum'

/-- An anchored cosine-response path changes by at most `C` if every
intermediate sine-weighted bilinear matrix field has absolute value at most
`C`. -/
theorem abs_finite_cosine_response_segment_sub_le
    {n : ℕ} (a b c : Fin n → ℝ) (C : ℝ)
    (hfield : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∑ k, a k * c k * Real.sin (b k + t * c k)| ≤ C) :
    |(∑ k, a k * Real.cos (b k + c k)) -
      ∑ k, a k * Real.cos (b k)| ≤ C := by
  let f : ℝ → ℝ := fun t ↦ ∑ k, a k * Real.cos (b k + t * c k)
  let f' : ℝ → ℝ := fun t ↦ -(∑ k, a k * c k * Real.sin (b k + t * c k))
  have hderiv (t : ℝ) : HasDerivAt f (f' t) t :=
    hasDerivAt_finite_cosine_response a b c t
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖f' t‖ ≤ C := by
    simpa only [f', Real.norm_eq_abs, abs_neg] using hfield t (Set.Ico_subset_Icc_self ht)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht ↦ (hderiv t).hasDerivWithinAt) hbound
  simpa only [f, Real.norm_eq_abs, one_mul, zero_mul, add_zero] using h

/-- The anchored response is Lipschitz along a prescribed hidden segment
under a uniform bound on the actual sine-weighted bilinear matrix field.
This is the exact deterministic place for the manuscript's anchored event. -/
theorem abs_postKickAnchoredResponseProjection_hidden_segment_sub_le
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z v u : Fin r → ℝ) (A : Fin n → ℝ) (C : ℝ)
    (hfield : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∑ k, ((∑ i, u i * W k i) * A k) *
        (∑ i, v i * W k i) *
        Real.sin (B k + ∑ i, W k i * (z i + t * v i))| ≤ C) :
    |postKickAnchoredResponseProjection W B (fun i ↦ z i + v i) u A -
      postKickAnchoredResponseProjection W B z u A| ≤ C := by
  let a : Fin n → ℝ := fun k ↦ (∑ i, u i * W k i) * A k
  let b : Fin n → ℝ := fun k ↦ B k + ∑ i, W k i * z i
  let c : Fin n → ℝ := fun k ↦ ∑ i, v i * W k i
  have hphase (k : Fin n) (t : ℝ) :
      B k + ∑ i, W k i * (z i + t * v i) = b k + t * c k := by
    dsimp [b, c]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hsum : (∑ i, W k i * (t * v i)) = ∑ i, t * (v i * W k i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum]
    ring
  have hfield' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∑ k, a k * c k * Real.sin (b k + t * c k)| ≤ C := by
    intro t ht
    simpa only [a, c, ← hphase] using hfield t ht
  have h := abs_finite_cosine_response_segment_sub_le a b c C hfield'
  have h1 : postKickAnchoredResponseProjection W B (fun i ↦ z i + v i) u A =
      ∑ k, a k * Real.cos (b k + c k) := by
    unfold postKickAnchoredResponseProjection
    apply Finset.sum_congr rfl
    intro k _
    have hp := hphase k 1
    simp only [one_mul] at hp
    rw [← hp]
    dsimp [a]
    ring
  have h0 : postKickAnchoredResponseProjection W B z u A =
      ∑ k, a k * Real.cos (b k) := by
    unfold postKickAnchoredResponseProjection
    apply Finset.sum_congr rfl
    intro k _
    dsimp [a, b]
    ring
  rw [h1, h0]
  exact h

/-- At two actual MMNN hidden curves, the frozen-center-amplitude response
obeys the same segment bound.  The hypothesis is precisely the anchored
sine-weighted matrix field evaluated at intermediate hidden curves. -/
theorem abs_centerAmplitudeResponse_hiddenCurve_sub_le_of_matrixFieldSegment
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (x : ℝ)
    (u : Fin r → ℝ) (C : ℝ)
    (hfield : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∑ k, ((∑ i, u i * fixed.outerWeight k i) * center.outputAmplitude k) *
        (∑ i, (hiddenCoordinate fixed parameters i x -
          hiddenCoordinate fixed center i x) * fixed.outerWeight k i) *
        Real.sin (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i *
            (hiddenCoordinate fixed center i x + t *
              (hiddenCoordinate fixed parameters i x -
                hiddenCoordinate fixed center i x)))| ≤ C) :
    |postKickAnchoredResponseProjection fixed.outerWeight fixed.outerBias
        (hiddenCurve fixed parameters x) u center.outputAmplitude -
      postKickAnchoredResponseProjection fixed.outerWeight fixed.outerBias
        (hiddenCurve fixed center x) u center.outputAmplitude| ≤ C := by
  let z : Fin r → ℝ := hiddenCurve fixed center x
  let v : Fin r → ℝ := fun i ↦ hiddenCoordinate fixed parameters i x -
    hiddenCoordinate fixed center i x
  have hzv : (fun i ↦ z i + v i) = hiddenCurve fixed parameters x := by
    funext i
    dsimp [z, v, hiddenCurve]
    ring
  have hfield' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∑ k, ((∑ i, u i * fixed.outerWeight k i) * center.outputAmplitude k) *
        (∑ i, v i * fixed.outerWeight k i) *
        Real.sin (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i * (z i + t * v i))| ≤ C := by
    intro t ht
    simpa only [z, v, hiddenCurve] using hfield t ht
  have h := abs_postKickAnchoredResponseProjection_hidden_segment_sub_le
    fixed.outerWeight fixed.outerBias z v u center.outputAmplitude C hfield'
  simpa only [hzv, z] using h

/-- Finite Hilbert duality: a bound on all scalar projections controls the
entire response vector without a coordinate-count loss. -/
theorem sqrt_sum_sq_le_of_all_dot_projection_le
    {r : ℕ} (v : Fin r → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hproj : ∀ u : Fin r → ℝ,
      |∑ i, u i * v i| ≤ C * Real.sqrt (∑ i, u i ^ 2)) :
    Real.sqrt (∑ i, v i ^ 2) ≤ C := by
  let S : ℝ := ∑ i, v i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
  have hdot : S ≤ C * Real.sqrt S := by
    have h := hproj v
    simpa only [S, ← pow_two, abs_of_nonneg hS] using h
  have hsqrt : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
  have hsqrt0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  change Real.sqrt S ≤ C
  by_cases hz : Real.sqrt S = 0
  · simpa only [hz] using hC
  · have hpos : 0 < Real.sqrt S := lt_of_le_of_ne hsqrt0 (Ne.symm hz)
    nlinarith

/-- A uniform bilinear matrix-field cap along the actual hidden segment
controls the full frozen-center-amplitude hidden-response vector, with no
factor of the hidden dimension. -/
theorem sqrt_sum_sq_frozenCenterAmplitudeHiddenResponse_sub_le_of_matrixFieldSegment
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (x C : ℝ) (hC : 0 ≤ C)
    (hfield : ∀ (u : Fin r → ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      |∑ k, ((∑ i, u i * fixed.outerWeight k i) * center.outputAmplitude k) *
        (∑ i, (hiddenCoordinate fixed parameters i x -
          hiddenCoordinate fixed center i x) * fixed.outerWeight k i) *
        Real.sin (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i *
            (hiddenCoordinate fixed center i x + t *
              (hiddenCoordinate fixed parameters i x -
                hiddenCoordinate fixed center i x)))| ≤
        C * Real.sqrt (∑ i, u i ^ 2)) :
    Real.sqrt (∑ i, (hiddenTangentCoefficient fixed
      { parameters with outputAmplitude := center.outputAmplitude } i x -
        hiddenTangentCoefficient fixed center i x) ^ 2) ≤ C := by
  let frozen : TrainableParameters n r :=
    { parameters with outputAmplitude := center.outputAmplitude }
  let v : Fin r → ℝ := fun i ↦
    hiddenTangentCoefficient fixed frozen i x - hiddenTangentCoefficient fixed center i x
  apply sqrt_sum_sq_le_of_all_dot_projection_le v C hC
  intro u
  have hbound := abs_centerAmplitudeResponse_hiddenCurve_sub_le_of_matrixFieldSegment
    fixed center parameters x u (C * Real.sqrt (∑ i, u i ^ 2)) (hfield u)
  have hfrozen := postKickAnchoredResponseProjection_hiddenCurve_eq_hiddenTangentCoefficient_sum
    fixed frozen u x
  have hcenter := postKickAnchoredResponseProjection_hiddenCurve_eq_hiddenTangentCoefficient_sum
    fixed center u x
  have hcurve : hiddenCurve fixed frozen x = hiddenCurve fixed parameters x := rfl
  have hA : frozen.outputAmplitude = center.outputAmplitude := rfl
  rw [hcurve, hA] at hfrozen
  calc
    |∑ i, u i * v i| =
        |(∑ i, u i * hiddenTangentCoefficient fixed frozen i x) -
          ∑ i, u i * hiddenTangentCoefficient fixed center i x| := by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [v]
      ring
    _ = |postKickAnchoredResponseProjection fixed.outerWeight fixed.outerBias
          (hiddenCurve fixed parameters x) u center.outputAmplitude -
        postKickAnchoredResponseProjection fixed.outerWeight fixed.outerBias
          (hiddenCurve fixed center x) u center.outputAmplitude| := by
      rw [hfrozen, hcenter]
    _ ≤ C * Real.sqrt (∑ i, u i ^ 2) := hbound

/-- The moving-amplitude part of the hidden response costs the projected-row
operator norm, not a sum of coordinatewise row caps. -/
theorem sqrt_sum_sq_amplitudeResponse_le_of_projectedRowEnergy
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (a cosine : Fin n → ℝ)
    (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * W k i) ^ 2) ≤ R * ∑ i, u i ^ 2)
    (hcos : ∀ k, |cosine k| ≤ 1) :
    Real.sqrt (∑ i, (∑ k, a k * cosine k * W k i) ^ 2) ≤
      Real.sqrt R * Real.sqrt (∑ k, a k ^ 2) := by
  let v : Fin r → ℝ := fun i ↦ ∑ k, a k * cosine k * W k i
  have hA (k : Fin n) : (a k * cosine k) ^ 2 ≤ a k ^ 2 := by
    rw [mul_pow]
    have hc : cosine k ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using
        (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hcos k)
    nlinarith [sq_nonneg (a k), mul_nonneg (sq_nonneg (a k)) (sub_nonneg.mpr hc)]
  have hAsum : (∑ k, (a k * cosine k) ^ 2) ≤ ∑ k, a k ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ hA k
  have hproj (u : Fin r → ℝ) :
      |∑ i, u i * v i| ≤
        (Real.sqrt R * Real.sqrt (∑ k, a k ^ 2)) *
          Real.sqrt (∑ i, u i ^ 2) := by
    have hdot : (∑ i, u i * v i) =
        ∑ k, (a k * cosine k) * (∑ i, u i * W k i) := by
      dsimp [v]
      calc
        (∑ i, u i * ∑ k, a k * cosine k * W k i) =
            ∑ i, ∑ k, u i * (a k * cosine k * W k i) := by
          simp only [Finset.mul_sum]
        _ = ∑ k, ∑ i, u i * (a k * cosine k * W k i) := Finset.sum_comm
        _ = ∑ k, (a k * cosine k) * (∑ i, u i * W k i) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    rw [hdot]
    have hcauchy := postKick_abs_fin_dot_le_sqrt_energy_mul_sqrt_energy
      (fun k ↦ a k * cosine k) (fun k ↦ ∑ i, u i * W k i)
    calc
      |∑ k, (a k * cosine k) * (∑ i, u i * W k i)| ≤
          Real.sqrt (∑ k, (a k * cosine k) ^ 2) *
            Real.sqrt (∑ k, (∑ i, u i * W k i) ^ 2) := hcauchy
      _ ≤ Real.sqrt (∑ k, a k ^ 2) *
            Real.sqrt (∑ k, (∑ i, u i * W k i) ^ 2) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hAsum) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (∑ k, a k ^ 2) *
            Real.sqrt (R * ∑ i, u i ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hrow u)) (Real.sqrt_nonneg _)
      _ = (Real.sqrt R * Real.sqrt (∑ k, a k ^ 2)) *
            Real.sqrt (∑ i, u i ^ 2) := by
          rw [Real.sqrt_mul hR]
          ring
  have hC : 0 ≤ Real.sqrt R * Real.sqrt (∑ k, a k ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact sqrt_sum_sq_le_of_all_dot_projection_le v _ hC hproj

/-- The literal hidden-response vector obeys the sharp two-source transport
bound: projected outer-row energy charges amplitude motion, while the
anchored matrix field charges hidden-curve motion. -/
theorem sqrt_sum_sq_hiddenTangentCoefficient_sub_le_of_projectedRow_and_matrixSegment
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (x R C : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 2) ≤ R * ∑ i, u i ^ 2)
    (hfield : ∀ (u : Fin r → ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      |∑ k, ((∑ i, u i * fixed.outerWeight k i) * center.outputAmplitude k) *
        (∑ i, (hiddenCoordinate fixed parameters i x -
          hiddenCoordinate fixed center i x) * fixed.outerWeight k i) *
        Real.sin (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i *
            (hiddenCoordinate fixed center i x + t *
              (hiddenCoordinate fixed parameters i x -
                hiddenCoordinate fixed center i x)))| ≤
        C * Real.sqrt (∑ i, u i ^ 2)) :
    Real.sqrt (∑ i, (hiddenTangentCoefficient fixed parameters i x -
      hiddenTangentCoefficient fixed center i x) ^ 2) ≤
      Real.sqrt R * Real.sqrt (∑ k,
        (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) + C := by
  let a : Fin n → ℝ := fun k ↦
    parameters.outputAmplitude k - center.outputAmplitude k
  let cosine : Fin n → ℝ := fun k ↦ Real.cos (outerPhase fixed parameters k x)
  let amp : Fin r → ℝ := fun i ↦
    ∑ k, a k * cosine k * fixed.outerWeight k i
  let frozen : TrainableParameters n r :=
    { parameters with outputAmplitude := center.outputAmplitude }
  let phase : Fin r → ℝ := fun i ↦
    hiddenTangentCoefficient fixed frozen i x - hiddenTangentCoefficient fixed center i x
  let total : Fin r → ℝ := fun i ↦
    hiddenTangentCoefficient fixed parameters i x - hiddenTangentCoefficient fixed center i x
  let A : ℝ := Real.sqrt R * Real.sqrt (∑ k, a k ^ 2)
  have hcos (k : Fin n) : |cosine k| ≤ 1 := Real.abs_cos_le_one _
  have hamp : Real.sqrt (∑ i, amp i ^ 2) ≤ A :=
    sqrt_sum_sq_amplitudeResponse_le_of_projectedRowEnergy
      fixed.outerWeight a cosine R hR hrow hcos
  have hphase : Real.sqrt (∑ i, phase i ^ 2) ≤ C :=
    sqrt_sum_sq_frozenCenterAmplitudeHiddenResponse_sub_le_of_matrixFieldSegment
      fixed center parameters x C hC hfield
  have hsplit (i : Fin r) : total i = amp i + phase i := by
    have hcurve (k : Fin n) :
        outerPhase fixed frozen k x = outerPhase fixed parameters k x := rfl
    have houtput (k : Fin n) :
        frozen.outputAmplitude k = center.outputAmplitude k := rfl
    dsimp [total, amp, phase, a, cosine]
    simp only [hiddenTangentCoefficient, hcurve, houtput]
    calc
      (∑ k, parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
          fixed.outerWeight k i) -
          ∑ k, center.outputAmplitude k * Real.cos (outerPhase fixed center k x) *
            fixed.outerWeight k i =
        ∑ k, (parameters.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
          fixed.outerWeight k i -
          center.outputAmplitude k * Real.cos (outerPhase fixed center k x) *
            fixed.outerWeight k i) := by rw [Finset.sum_sub_distrib]
      _ = ∑ k, ((parameters.outputAmplitude k - center.outputAmplitude k) *
          Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i +
          (center.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
            fixed.outerWeight k i -
            center.outputAmplitude k * Real.cos (outerPhase fixed center k x) *
              fixed.outerWeight k i)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = (∑ k, (parameters.outputAmplitude k - center.outputAmplitude k) *
          Real.cos (outerPhase fixed parameters k x) * fixed.outerWeight k i) +
          ((∑ k, center.outputAmplitude k * Real.cos (outerPhase fixed parameters k x) *
            fixed.outerWeight k i) -
            ∑ k, center.outputAmplitude k * Real.cos (outerPhase fixed center k x) *
              fixed.outerWeight k i) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hproj (u : Fin r → ℝ) :
      |∑ i, u i * total i| ≤ (A + C) * Real.sqrt (∑ i, u i ^ 2) := by
    have hdot : (∑ i, u i * total i) =
        (∑ i, u i * amp i) + ∑ i, u i * phase i := by
      simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    rw [hdot]
    have ha := postKick_abs_fin_dot_le_sqrt_energy_mul_sqrt_energy u amp
    have hp := postKick_abs_fin_dot_le_sqrt_energy_mul_sqrt_energy u phase
    have hU : 0 ≤ Real.sqrt (∑ i, u i ^ 2) := Real.sqrt_nonneg _
    calc
      |(∑ i, u i * amp i) + ∑ i, u i * phase i| ≤
          |∑ i, u i * amp i| + |∑ i, u i * phase i| := abs_add_le _ _
      _ ≤ Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, amp i ^ 2) +
          Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, phase i ^ 2) :=
        add_le_add ha hp
      _ ≤ Real.sqrt (∑ i, u i ^ 2) * A +
          Real.sqrt (∑ i, u i ^ 2) * C :=
        add_le_add (mul_le_mul_of_nonneg_left hamp hU)
          (mul_le_mul_of_nonneg_left hphase hU)
      _ = (A + C) * Real.sqrt (∑ i, u i ^ 2) := by ring
  have h := sqrt_sum_sq_le_of_all_dot_projection_le total (A + C)
    (add_nonneg hA hC) hproj
  simpa only [total, A, a] using h

#print axioms abs_finite_cosine_response_segment_sub_le
#print axioms abs_postKickAnchoredResponseProjection_hidden_segment_sub_le
#print axioms abs_centerAmplitudeResponse_hiddenCurve_sub_le_of_matrixFieldSegment
#print axioms sqrt_sum_sq_le_of_all_dot_projection_le
#print axioms sqrt_sum_sq_frozenCenterAmplitudeHiddenResponse_sub_le_of_matrixFieldSegment
#print axioms sqrt_sum_sq_amplitudeResponse_le_of_projectedRowEnergy
#print axioms sqrt_sum_sq_hiddenTangentCoefficient_sub_le_of_projectedRow_and_matrixSegment

end

end MMNNTrain
