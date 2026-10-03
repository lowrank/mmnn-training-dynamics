import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianTangentProfile
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianParametrixCandidate
import MMNNTrain.Model.Target.TargetChordBounds
import MMNNTrain.Initialization.ProbabilityBounds.InitializationLossBounds

/-!
# Variation of the population Gaussian parametrix profile

The reciprocal tangent mass is a positive fixed multiple of the tangent
norm.  This gives a direct product-rule estimate for the profile, with one
term from variation of the target profile and one from variation of the
tangent vector.
-/

namespace MMNNTrain

noncomputable section

/-- Product-rule variation bound for the reciprocal-mass parametrix profile.
The prefactor is the exact reciprocal tangent-mass constant. -/
theorem abs_postKickPopulationGaussianParametrixProfile_sub_le
    {r : ℕ} (hr : r ≠ 0) {scale : ℝ} (hscale : scale ≠ 0)
    (tangent : ℝ → EuclideanSpace ℝ (Fin r)) (v : ℝ → ℝ)
    (x y T Lθ Lv V : ℝ)
    (htangentX : tangent x ≠ 0) (htangentY : tangent y ≠ 0)
    (hT : 0 ≤ T) (hLθ : 0 ≤ Lθ) (_hLv : 0 ≤ Lv) (_hV : 0 ≤ V)
    (_htangentXNorm : ‖tangent x‖ ≤ T) (htangentYNorm : ‖tangent y‖ ≤ T)
    (htangentChord : ‖tangent y - tangent x‖ ≤ Lθ * |y - x|)
    (hvChord : |v y - v x| ≤ Lv * |y - x|)
    (hvX : |v x| ≤ V) :
    |postKickPopulationGaussianParametrixProfile scale tangent v y -
        postKickPopulationGaussianParametrixProfile scale tangent v x| ≤
      (4 / (Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale|)) *
        (T * Lv + V * Lθ) * |y - x| := by
  let C : ℝ := 4 / (Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale|)
  have hrPos : 0 < (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  have hdenPos : 0 < Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale| :=
    mul_pos (Real.sqrt_pos.2 (by positivity)) (abs_pos.mpr hscale)
  have hC : 0 ≤ C := div_nonneg (by norm_num) hdenPos.le
  have hinvY :
      |(postKickPopulationTangentGaussianLocalMass scale (tangent y))⁻¹| ≤ C * T := by
    rw [postKickPopulationTangentGaussianLocalMass_inv_eq hr hscale htangentY]
    have heq :
        4 * ‖tangent y‖ /
            (Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale|) = C * ‖tangent y‖ := by
      dsimp only [C]
      ring
    rw [heq, abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left htangentYNorm hC
  have hinvChord :
      |(postKickPopulationTangentGaussianLocalMass scale (tangent y))⁻¹ -
          (postKickPopulationTangentGaussianLocalMass scale (tangent x))⁻¹| ≤
        C * (Lθ * |y - x|) := by
    refine (abs_postKickPopulationTangentGaussianLocalMass_inv_sub_le
      hr hscale htangentY htangentX).trans ?_
    exact mul_le_mul_of_nonneg_left htangentChord hC
  unfold postKickPopulationGaussianParametrixProfile
  calc
    |(postKickPopulationTangentGaussianLocalMass scale (tangent y))⁻¹ * v y -
        (postKickPopulationTangentGaussianLocalMass scale (tangent x))⁻¹ * v x| =
        |(postKickPopulationTangentGaussianLocalMass scale (tangent y))⁻¹ *
            (v y - v x) +
          ((postKickPopulationTangentGaussianLocalMass scale (tangent y))⁻¹ -
            (postKickPopulationTangentGaussianLocalMass scale (tangent x))⁻¹) *
              v x| := by
          congr 1
          ring
    _ ≤ |(postKickPopulationTangentGaussianLocalMass scale (tangent y))⁻¹| *
          |v y - v x| +
        |(postKickPopulationTangentGaussianLocalMass scale (tangent y))⁻¹ -
          (postKickPopulationTangentGaussianLocalMass scale (tangent x))⁻¹| *
            |v x| := by
      simpa only [abs_mul] using abs_add_le
        ((postKickPopulationTangentGaussianLocalMass scale (tangent y))⁻¹ * (v y - v x))
        (((postKickPopulationTangentGaussianLocalMass scale (tangent y))⁻¹ -
          (postKickPopulationTangentGaussianLocalMass scale (tangent x))⁻¹) * v x)
    _ ≤ (C * T) * (Lv * |y - x|) + (C * (Lθ * |y - x|)) * V := by
      gcongr
    _ = (4 / (Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale|)) *
        (T * Lv + V * Lθ) * |y - x| := by
      dsimp only [C]
      ring

/-- Specialization to an affine finite-trigonometric target profile.  Both
the pointwise and chord envelopes are the standard coefficient envelopes. -/
theorem abs_postKickPopulationGaussianParametrixProfile_affineTarget_sub_le
    {r : ℕ} (hr : r ≠ 0) {scale : ℝ} (hscale : scale ≠ 0)
    (tangent : ℝ → EuclideanSpace ℝ (Fin r))
    (target : RealTrigPolynomial) (a b x y T Lθ : ℝ)
    (htangentX : tangent x ≠ 0) (htangentY : tangent y ≠ 0)
    (hT : 0 ≤ T) (hLθ : 0 ≤ Lθ)
    (htangentXNorm : ‖tangent x‖ ≤ T) (htangentYNorm : ‖tangent y‖ ≤ T)
    (htangentChord : ‖tangent y - tangent x‖ ≤ Lθ * |y - x|) :
    |postKickPopulationGaussianParametrixProfile scale tangent
          (fun z ↦ a + b * target.eval z) y -
        postKickPopulationGaussianParametrixProfile scale tangent
          (fun z ↦ a + b * target.eval z) x| ≤
      (4 / (Real.sqrt (6 * Real.pi * (r : ℝ)) * |scale|)) *
        (T * (|b| * target.lipschitzEnvelope) +
          (|a| + |b| * target.coefficientSum) * Lθ) * |y - x| := by
  have hlip : 0 ≤ target.lipschitzEnvelope := by
    unfold RealTrigPolynomial.lipschitzEnvelope
    positivity
  have hvChord :
      |(a + b * target.eval y) - (a + b * target.eval x)| ≤
        (|b| * target.lipschitzEnvelope) * |y - x| := by
    calc
      |(a + b * target.eval y) - (a + b * target.eval x)| =
          |b| * |target.eval y - target.eval x| := by
        rw [show (a + b * target.eval y) - (a + b * target.eval x) =
          b * (target.eval y - target.eval x) by ring, abs_mul]
      _ ≤ |b| * (target.lipschitzEnvelope * |y - x|) :=
        mul_le_mul_of_nonneg_left
          (target.abs_eval_sub_le_lipschitzEnvelope y x) (abs_nonneg b)
      _ = (|b| * target.lipschitzEnvelope) * |y - x| := by ring
  have hvX :
      |a + b * target.eval x| ≤ |a| + |b| * target.coefficientSum := by
    calc
      |a + b * target.eval x| ≤ |a| + |b * target.eval x| := abs_add_le _ _
      _ = |a| + |b| * |target.eval x| := by rw [abs_mul]
      _ ≤ |a| + |b| * target.coefficientSum := by
        gcongr
        simpa only [Real.norm_eq_abs, RealTrigPolynomial.coefficientSum] using
          target.norm_eval_le_coefficient_sum x
  exact abs_postKickPopulationGaussianParametrixProfile_sub_le
    hr hscale tangent (fun z ↦ a + b * target.eval z) x y T Lθ
      (|b| * target.lipschitzEnvelope) (|a| + |b| * target.coefficientSum)
      htangentX htangentY hT hLθ
      (mul_nonneg (abs_nonneg b) hlip)
      (add_nonneg (abs_nonneg a)
        (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg))
      htangentXNorm htangentYNorm htangentChord hvChord hvX

end

end MMNNTrain
