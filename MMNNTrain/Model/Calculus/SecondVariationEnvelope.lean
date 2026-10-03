import MMNNTrain.Model.Calculus.NetworkBounds
import MMNNTrain.Model.Calculus.PopulationLossLineCalculus

/-!
Finite deterministic envelopes for the literal MMNN second variation.

The estimates use only finite triangle inequalities and `|sin|, |cos| ≤ 1`.
They make no assertion about the random initialization event or a uniform
stopped-trajectory Hessian constant.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- An `ℓ¹` envelope for one hidden-coordinate directional variation. -/
def hiddenDirectionalEnvelope {n r : ℕ} (direction : TrainableParameters n r) (i : Fin r) : ℝ :=
  |direction.hiddenBias i| + ∑ j, |direction.hiddenWeight i j|

/-- The resulting fixed-outer-weight envelope for one directional outer phase. -/
def outerPhaseDirectionalEnvelope {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (k : Fin n) : ℝ :=
  ∑ i, |fixed.outerWeight k i| * hiddenDirectionalEnvelope direction i

/-- A finite envelope for the first variation at a time on an affine parameter line. -/
def networkFirstVariationAlongEnvelope {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (t : ℝ) : ℝ :=
  |direction.outputBias| + ∑ k, (|direction.outputAmplitude k| +
    |(parameterPerturb parameters direction t).outputAmplitude k| *
      outerPhaseDirectionalEnvelope fixed direction k)

/-- A finite envelope for the literal second variation at a time on an affine parameter line. -/
def networkSecondVariationAlongEnvelope {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (t : ℝ) : ℝ :=
  ∑ k, (2 * |direction.outputAmplitude k| * outerPhaseDirectionalEnvelope fixed direction k +
    |(parameterPerturb parameters direction t).outputAmplitude k| *
      outerPhaseDirectionalEnvelope fixed direction k ^ 2)

/-- The hidden-coordinate directional envelope is nonnegative. -/
theorem hiddenDirectionalEnvelope_nonneg {n r : ℕ} (direction : TrainableParameters n r)
    (i : Fin r) :
    0 ≤ hiddenDirectionalEnvelope direction i := by
  unfold hiddenDirectionalEnvelope
  positivity

/-- The fixed-outer-weight directional envelope is nonnegative. -/
theorem outerPhaseDirectionalEnvelope_nonneg {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (k : Fin n) :
    0 ≤ outerPhaseDirectionalEnvelope fixed direction k := by
  unfold outerPhaseDirectionalEnvelope
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (hiddenDirectionalEnvelope_nonneg direction i)

/-- The first-variation envelope is nonnegative. -/
theorem networkFirstVariationAlongEnvelope_nonneg {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (t : ℝ) :
    0 ≤ networkFirstVariationAlongEnvelope fixed parameters direction t := by
  unfold networkFirstVariationAlongEnvelope
  exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ =>
    add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _)
      (outerPhaseDirectionalEnvelope_nonneg fixed direction k)))

/-- The second-variation envelope is nonnegative. -/
theorem networkSecondVariationAlongEnvelope_nonneg {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (t : ℝ) :
    0 ≤ networkSecondVariationAlongEnvelope fixed parameters direction t := by
  unfold networkSecondVariationAlongEnvelope
  exact Finset.sum_nonneg fun k _ =>
    add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
        (outerPhaseDirectionalEnvelope_nonneg fixed direction k))
      (mul_nonneg (abs_nonneg _) (sq_nonneg _))

/-- A hidden-coordinate variation is controlled by its literal finite `ℓ¹` envelope. -/
theorem abs_hiddenDirectionalVariation_le_hiddenDirectionalEnvelope {n r : ℕ}
    (fixed : FixedParameters n r) (direction : TrainableParameters n r)
    (i : Fin r) (x : ℝ) :
    |hiddenDirectionalVariation fixed direction i x| ≤ hiddenDirectionalEnvelope direction i := by
  simpa only [hiddenDirectionalVariation, hiddenCoordinate, hiddenDirectionalEnvelope] using
    abs_hiddenCoordinate_le_bias_add_weightSum fixed direction i x

/-- A directional outer phase is controlled by the corresponding fixed-weight envelope. -/
theorem abs_outerPhaseDirectionalVariation_le_outerPhaseDirectionalEnvelope {n r : ℕ}
    (fixed : FixedParameters n r) (direction : TrainableParameters n r)
    (k : Fin n) (x : ℝ) :
    |outerPhaseDirectionalVariation fixed direction k x| ≤
      outerPhaseDirectionalEnvelope fixed direction k := by
  unfold outerPhaseDirectionalVariation outerPhaseDirectionalEnvelope
  calc
    |∑ i, fixed.outerWeight k i * hiddenDirectionalVariation fixed direction i x| ≤
        ∑ i, |fixed.outerWeight k i * hiddenDirectionalVariation fixed direction i x| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ i, |fixed.outerWeight k i| * |hiddenDirectionalVariation fixed direction i x| := by
      simp only [abs_mul]
    _ ≤ ∑ i, |fixed.outerWeight k i| * hiddenDirectionalEnvelope direction i := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (abs_hiddenDirectionalVariation_le_hiddenDirectionalEnvelope fixed direction i x)
        (abs_nonneg _)

/-- The literal first variation is uniformly controlled by its finite affine-line envelope. -/
theorem abs_networkFirstVariationAlong_le_networkFirstVariationAlongEnvelope {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (t x : ℝ) :
    |networkFirstVariationAlong fixed parameters direction t x| ≤
      networkFirstVariationAlongEnvelope fixed parameters direction t := by
  have hphase (k : Fin n) :
      |Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
        outerPhaseDirectionalVariation fixed direction k x| ≤
        outerPhaseDirectionalEnvelope fixed direction k := by
    calc
      |Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
          outerPhaseDirectionalVariation fixed direction k x| =
          |Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x)| *
            |outerPhaseDirectionalVariation fixed direction k x| := abs_mul _ _
      _ ≤ 1 * |outerPhaseDirectionalVariation fixed direction k x| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _)
          (abs_nonneg _)
      _ ≤ 1 * outerPhaseDirectionalEnvelope fixed direction k :=
        mul_le_mul_of_nonneg_left
          (abs_outerPhaseDirectionalVariation_le_outerPhaseDirectionalEnvelope
            fixed direction k x)
          (by norm_num)
      _ = outerPhaseDirectionalEnvelope fixed direction k := by ring
  unfold networkFirstVariationAlong networkFirstVariationAlongEnvelope
  calc
    |direction.outputBias + ∑ k, (direction.outputAmplitude k *
        outerFeature fixed (parameterPerturb parameters direction t) k x +
        (parameterPerturb parameters direction t).outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            outerPhaseDirectionalVariation fixed direction k x))| ≤
        |direction.outputBias| + |∑ k, (direction.outputAmplitude k *
          outerFeature fixed (parameterPerturb parameters direction t) k x +
          (parameterPerturb parameters direction t).outputAmplitude k *
            (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
              outerPhaseDirectionalVariation fixed direction k x))| :=
      abs_add_le _ _
    _ ≤ |direction.outputBias| + ∑ k, (|direction.outputAmplitude k *
        outerFeature fixed (parameterPerturb parameters direction t) k x +
        (parameterPerturb parameters direction t).outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            outerPhaseDirectionalVariation fixed direction k x)|) := by
      exact add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ Finset.univ)
    _ ≤ |direction.outputBias| + ∑ k, (|direction.outputAmplitude k| +
        |(parameterPerturb parameters direction t).outputAmplitude k| *
          outerPhaseDirectionalEnvelope fixed direction k) := by
      apply add_le_add (le_refl _)
      apply Finset.sum_le_sum
      intro k _
      calc
        |direction.outputAmplitude k * outerFeature fixed
            (parameterPerturb parameters direction t) k x +
            (parameterPerturb parameters direction t).outputAmplitude k *
              (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                outerPhaseDirectionalVariation fixed direction k x)| ≤
            |direction.outputAmplitude k * outerFeature fixed
              (parameterPerturb parameters direction t) k x| +
              |(parameterPerturb parameters direction t).outputAmplitude k| *
                |Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                  outerPhaseDirectionalVariation fixed direction k x| := by
          calc
            |direction.outputAmplitude k * outerFeature fixed
                (parameterPerturb parameters direction t) k x +
                (parameterPerturb parameters direction t).outputAmplitude k *
                  (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                    outerPhaseDirectionalVariation fixed direction k x)| ≤
                |direction.outputAmplitude k * outerFeature fixed
                  (parameterPerturb parameters direction t) k x| +
                  |(parameterPerturb parameters direction t).outputAmplitude k *
                    (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                      outerPhaseDirectionalVariation fixed direction k x)| :=
              abs_add_le _ _
            _ = |direction.outputAmplitude k * outerFeature fixed
                  (parameterPerturb parameters direction t) k x| +
                  |(parameterPerturb parameters direction t).outputAmplitude k| *
                    |Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                      outerPhaseDirectionalVariation fixed direction k x| := by
              simp only [abs_mul]
        _ ≤ |direction.outputAmplitude k| * 1 +
            |(parameterPerturb parameters direction t).outputAmplitude k| *
              outerPhaseDirectionalEnvelope fixed direction k := by
          apply add_le_add
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (abs_outerFeature_le_one fixed (parameterPerturb parameters direction t) k x)
              (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_left (hphase k) (abs_nonneg _)
        _ = |direction.outputAmplitude k| +
            |(parameterPerturb parameters direction t).outputAmplitude k| *
              outerPhaseDirectionalEnvelope fixed direction k := by ring

/-- The literal network second variation is uniformly controlled by an explicit finite envelope. -/
theorem abs_networkSecondVariationAlong_le_networkSecondVariationAlongEnvelope {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (t x : ℝ) :
    |networkSecondVariationAlong fixed parameters direction t x| ≤
      networkSecondVariationAlongEnvelope fixed parameters direction t := by
  have hphase (k : Fin n) :
      |Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
        outerPhaseDirectionalVariation fixed direction k x| ≤
        outerPhaseDirectionalEnvelope fixed direction k := by
    calc
      |Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
          outerPhaseDirectionalVariation fixed direction k x| =
          |Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x)| *
            |outerPhaseDirectionalVariation fixed direction k x| := abs_mul _ _
      _ ≤ 1 * |outerPhaseDirectionalVariation fixed direction k x| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _)
          (abs_nonneg _)
      _ ≤ 1 * outerPhaseDirectionalEnvelope fixed direction k :=
        mul_le_mul_of_nonneg_left
          (abs_outerPhaseDirectionalVariation_le_outerPhaseDirectionalEnvelope
            fixed direction k x)
          (by norm_num)
      _ = outerPhaseDirectionalEnvelope fixed direction k := by ring
  have hphaseSq (k : Fin n) :
      |Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
        outerPhaseDirectionalVariation fixed direction k x ^ 2| ≤
        outerPhaseDirectionalEnvelope fixed direction k ^ 2 := by
    have hsquare : outerPhaseDirectionalVariation fixed direction k x ^ 2 ≤
        outerPhaseDirectionalEnvelope fixed direction k ^ 2 := by
      apply (sq_le_sq (a := outerPhaseDirectionalVariation fixed direction k x)
        (b := outerPhaseDirectionalEnvelope fixed direction k)).mpr
      rw [abs_of_nonneg (outerPhaseDirectionalEnvelope_nonneg fixed direction k)]
      exact abs_outerPhaseDirectionalVariation_le_outerPhaseDirectionalEnvelope fixed direction k x
    calc
      |Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
          outerPhaseDirectionalVariation fixed direction k x ^ 2| =
          |Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x)| *
            outerPhaseDirectionalVariation fixed direction k x ^ 2 := by
        rw [abs_mul, abs_sq]
      _ ≤ 1 * outerPhaseDirectionalVariation fixed direction k x ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _)
      _ ≤ 1 * outerPhaseDirectionalEnvelope fixed direction k ^ 2 :=
        mul_le_mul_of_nonneg_left hsquare (by norm_num)
      _ = outerPhaseDirectionalEnvelope fixed direction k ^ 2 := by ring
  unfold networkSecondVariationAlong networkSecondVariationAlongEnvelope
  calc
    |∑ k, (2 * direction.outputAmplitude k *
        (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
          outerPhaseDirectionalVariation fixed direction k x) -
        (parameterPerturb parameters direction t).outputAmplitude k *
          (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            outerPhaseDirectionalVariation fixed direction k x ^ 2))| ≤
        ∑ k, (|2 * direction.outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            outerPhaseDirectionalVariation fixed direction k x) -
          (parameterPerturb parameters direction t).outputAmplitude k *
            (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
              outerPhaseDirectionalVariation fixed direction k x ^ 2)|) :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, (2 * |direction.outputAmplitude k| *
        outerPhaseDirectionalEnvelope fixed direction k +
        |(parameterPerturb parameters direction t).outputAmplitude k| *
          outerPhaseDirectionalEnvelope fixed direction k ^ 2) := by
      apply Finset.sum_le_sum
      intro k _
      calc
        |2 * direction.outputAmplitude k *
            (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
              outerPhaseDirectionalVariation fixed direction k x) -
            (parameterPerturb parameters direction t).outputAmplitude k *
              (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                outerPhaseDirectionalVariation fixed direction k x ^ 2)| ≤
            |2 * direction.outputAmplitude k *
              (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                outerPhaseDirectionalVariation fixed direction k x)| +
              |(parameterPerturb parameters direction t).outputAmplitude k *
                (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                  outerPhaseDirectionalVariation fixed direction k x ^ 2)| :=
          calc
            |2 * direction.outputAmplitude k *
                (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                  outerPhaseDirectionalVariation fixed direction k x) -
                (parameterPerturb parameters direction t).outputAmplitude k *
                  (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                    outerPhaseDirectionalVariation fixed direction k x ^ 2)| ≤
                |2 * direction.outputAmplitude k *
                  (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                    outerPhaseDirectionalVariation fixed direction k x) - 0| +
                  |0 - (parameterPerturb parameters direction t).outputAmplitude k *
                    (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                      outerPhaseDirectionalVariation fixed direction k x ^ 2)| :=
              abs_sub_le _ _ _
            _ = |2 * direction.outputAmplitude k *
                  (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                    outerPhaseDirectionalVariation fixed direction k x)| +
                  |(parameterPerturb parameters direction t).outputAmplitude k *
                    (Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                      outerPhaseDirectionalVariation fixed direction k x ^ 2)| := by
              rw [sub_zero, zero_sub, abs_neg]
        _ = 2 * |direction.outputAmplitude k| *
            |Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
              outerPhaseDirectionalVariation fixed direction k x| +
            |(parameterPerturb parameters direction t).outputAmplitude k| *
              |Real.sin (outerPhase fixed (parameterPerturb parameters direction t) k x) *
                outerPhaseDirectionalVariation fixed direction k x ^ 2| := by
          rw [abs_mul, abs_mul, abs_mul]
          norm_num
        _ ≤ 2 * |direction.outputAmplitude k| * outerPhaseDirectionalEnvelope fixed direction k +
            |(parameterPerturb parameters direction t).outputAmplitude k| *
              outerPhaseDirectionalEnvelope fixed direction k ^ 2 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (hphase k)
              (mul_nonneg (by norm_num) (abs_nonneg _))
          · exact mul_le_mul_of_nonneg_left (hphaseSq k) (abs_nonneg _)

/-- A pointwise residual envelope turns the finite first/second-variation envelopes into a
concrete upper bound for the population-loss line curvature. -/
theorem populationLossLineSecondVariationAlong_le_firstSq_add_residual_mul_secondEnvelope
    {n r : ℕ} (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (t R : ℝ) (hR : 0 ≤ R)
    (hresidual : ∀ x, |residual fixed (parameterPerturb parameters direction t) target x| ≤ R) :
    populationLossLineSecondVariationAlong fixed parameters direction target t ≤
      networkFirstVariationAlongEnvelope fixed parameters direction t ^ 2 +
        R * networkSecondVariationAlongEnvelope fixed parameters direction t := by
  let firstEnvelope := networkFirstVariationAlongEnvelope fixed parameters direction t
  let secondEnvelope := networkSecondVariationAlongEnvelope fixed parameters direction t
  have hfirst : ∀ x, |networkFirstVariationAlong fixed parameters direction t x| ≤ firstEnvelope :=
    fun x ↦ abs_networkFirstVariationAlong_le_networkFirstVariationAlongEnvelope
      fixed parameters direction t x
  have hsecond : ∀ x,
      |networkSecondVariationAlong fixed parameters direction t x| ≤ secondEnvelope :=
    fun x ↦ abs_networkSecondVariationAlong_le_networkSecondVariationAlongEnvelope
      fixed parameters direction t x
  have hfirstNonneg : 0 ≤ firstEnvelope :=
    networkFirstVariationAlongEnvelope_nonneg fixed parameters direction t
  have hsecondNonneg : 0 ≤ secondEnvelope :=
    networkSecondVariationAlongEnvelope_nonneg fixed parameters direction t
  have hintegrand : Integrable (fun x =>
      networkFirstVariationAlong fixed parameters direction t x ^ 2 +
      residual fixed (parameterPerturb parameters direction t) target x *
        networkSecondVariationAlong fixed parameters direction t x) normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    have hsecondContinuous : Continuous (fun x =>
        networkSecondVariationAlong fixed parameters direction t x) := by
      simpa only [Function.comp_def, id_eq] using
        (continuous_networkSecondVariationAlong_joint fixed parameters direction).comp
          (continuous_const.prodMk continuous_id)
    exact ((continuous_networkFirstVariationAlong fixed parameters direction t).pow 2).add
      ((continuous_residual fixed (parameterPerturb parameters direction t) htarget).mul
        hsecondContinuous) |>.integrableOn_Icc.smul_measure (by norm_num)
  have hconstant : Integrable (fun _ : ℝ => firstEnvelope ^ 2 + R * secondEnvelope)
      normalizedIntervalMeasure :=
    integrable_const_normalizedIntervalMeasure _
  have hpoint (x : ℝ) :
      networkFirstVariationAlong fixed parameters direction t x ^ 2 +
        residual fixed (parameterPerturb parameters direction t) target x *
          networkSecondVariationAlong fixed parameters direction t x ≤
        firstEnvelope ^ 2 + R * secondEnvelope := by
    have hfirstSq : networkFirstVariationAlong fixed parameters direction t x ^ 2 ≤
        firstEnvelope ^ 2 := by
      apply (sq_le_sq (a := networkFirstVariationAlong fixed parameters direction t x)
        (b := firstEnvelope)).mpr
      rw [abs_of_nonneg hfirstNonneg]
      exact hfirst x
    have hproduct : residual fixed (parameterPerturb parameters direction t) target x *
        networkSecondVariationAlong fixed parameters direction t x ≤ R * secondEnvelope := by
      calc
        residual fixed (parameterPerturb parameters direction t) target x *
            networkSecondVariationAlong fixed parameters direction t x ≤
            |residual fixed (parameterPerturb parameters direction t) target x *
              networkSecondVariationAlong fixed parameters direction t x| := le_abs_self _
        _ = |residual fixed (parameterPerturb parameters direction t) target x| *
            |networkSecondVariationAlong fixed parameters direction t x| := abs_mul _ _
        _ ≤ R * |networkSecondVariationAlong fixed parameters direction t x| :=
          mul_le_mul_of_nonneg_right (hresidual x) (abs_nonneg _)
        _ ≤ R * secondEnvelope :=
          mul_le_mul_of_nonneg_left (hsecond x) hR
    exact add_le_add hfirstSq hproduct
  unfold populationLossLineSecondVariationAlong
  calc
    ∫ x, networkFirstVariationAlong fixed parameters direction t x ^ 2 +
        residual fixed (parameterPerturb parameters direction t) target x *
          networkSecondVariationAlong fixed parameters direction t x
        ∂normalizedIntervalMeasure ≤
        ∫ _x, firstEnvelope ^ 2 + R * secondEnvelope ∂normalizedIntervalMeasure :=
      integral_mono hintegrand hconstant hpoint
    _ = firstEnvelope ^ 2 + R * secondEnvelope := by
      rw [integral_const]
      rw [show normalizedIntervalMeasure.real Set.univ = 1 by
        rw [Measure.real, normalizedIntervalMeasure_univ]
        norm_num]
      ring
    _ = networkFirstVariationAlongEnvelope fixed parameters direction t ^ 2 +
        R * networkSecondVariationAlongEnvelope fixed parameters direction t := by
      rfl

end

end MMNNTrain
