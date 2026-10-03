import MMNNTrain.Model.Target.TargetCoefficientRecovery
import MMNNTrain.Model.Target.TargetMean

/-!
The exact finite normalized population norm of `RealTrigPolynomial`, obtained
by expanding only one target-evaluation factor and using coefficient recovery.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem integrable_normalized_of_continuous {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact hf.integrableOn_Icc.smul_measure (by norm_num)

namespace RealTrigPolynomial

/-- Exact normalized finite Parseval identity for the target representation.
The zero cosine mode has energy one and all positive modes have energy one
half. -/
theorem populationNormSq_eval_eq_coefficient_sq (target : RealTrigPolynomial) :
    populationNormSq target.eval = target.cosine 0 ^ 2 +
      (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.cosine k.succ ^ 2 +
      (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.sine k ^ 2 := by
  let C : ℝ → ℝ := fun x => ∑ q : Fin (target.degree + 1),
    target.cosine q * Real.cos (Real.pi * (q : ℝ) * x)
  let S : ℝ → ℝ := fun x => ∑ q : Fin target.degree,
    target.sine q * Real.sin (Real.pi * ((q : ℝ) + 1) * x)
  have hCcont : Continuous C := by
    dsimp [C]
    fun_prop
  have hScont : Continuous S := by
    dsimp [S]
    fun_prop
  have hEC : Integrable (fun x => target.eval x * C x) normalizedIntervalMeasure :=
    integrable_normalized_of_continuous (target.continuous_eval.mul hCcont)
  have hES : Integrable (fun x => target.eval x * S x) normalizedIntervalMeasure :=
    integrable_normalized_of_continuous (target.continuous_eval.mul hScont)
  have hCosTerm (q : Fin (target.degree + 1)) :
      Integrable (fun x => target.cosine q *
        (target.eval x * Real.cos (Real.pi * (q : ℝ) * x)))
        normalizedIntervalMeasure := by
    apply integrable_normalized_of_continuous
    exact continuous_const.mul
      (target.continuous_eval.mul (by fun_prop))
  have hSinTerm (q : Fin target.degree) :
      Integrable (fun x => target.sine q *
        (target.eval x * Real.sin (Real.pi * ((q : ℝ) + 1) * x)))
        normalizedIntervalMeasure := by
    apply integrable_normalized_of_continuous
    exact continuous_const.mul
      (target.continuous_eval.mul (by fun_prop))
  have hZeroPair :
      (∫ x, target.eval x *
        Real.cos (Real.pi * ((0 : Fin (target.degree + 1)) : ℝ) * x)
          ∂normalizedIntervalMeasure) = target.cosine 0 := by
    simpa [Fin.val_zero] using target.normalized_integral_eval_eq_cosine_zero
  have hCosSucc (k : Fin target.degree) :
      (∫ x, target.eval x *
        Real.cos (Real.pi * ((Fin.succ k : Fin (target.degree + 1)) : ℝ) * x)
          ∂normalizedIntervalMeasure) =
        (1 / 2 : ℝ) * target.cosine k.succ := by
    simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      target.normalized_integral_eval_mul_cos_pi_succ_eq_half_cosine k
  have hSinPair (k : Fin target.degree) :
      (∫ x, target.eval x *
        Real.sin (Real.pi * ((k : ℝ) + 1) * x)
          ∂normalizedIntervalMeasure) =
        (1 / 2 : ℝ) * target.sine k :=
    target.normalized_integral_eval_mul_sin_pi_succ_eq_half_sine k
  have hCosPart :
      (∫ x, target.eval x * C x ∂normalizedIntervalMeasure) =
        target.cosine 0 ^ 2 +
          (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.cosine k.succ ^ 2 := by
    calc
      (∫ x, target.eval x * C x ∂normalizedIntervalMeasure) =
          ∫ x, ∑ q : Fin (target.degree + 1), target.cosine q *
            (target.eval x * Real.cos (Real.pi * (q : ℝ) * x))
            ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [C]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = ∑ q : Fin (target.degree + 1), ∫ x, target.cosine q *
          (target.eval x * Real.cos (Real.pi * (q : ℝ) * x))
          ∂normalizedIntervalMeasure := by
        rw [integral_finsetSum]
        intro q _
        exact hCosTerm q
      _ = ∑ q : Fin (target.degree + 1), target.cosine q *
          (∫ x, target.eval x * Real.cos (Real.pi * (q : ℝ) * x)
            ∂normalizedIntervalMeasure) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [integral_const_mul]
      _ = target.cosine 0 *
          (∫ x, target.eval x *
            Real.cos (Real.pi * ((0 : Fin (target.degree + 1)) : ℝ) * x)
              ∂normalizedIntervalMeasure) +
          ∑ k : Fin target.degree, target.cosine k.succ *
            (∫ x, target.eval x *
              Real.cos (Real.pi * ((Fin.succ k : Fin (target.degree + 1)) : ℝ) * x)
                ∂normalizedIntervalMeasure) := by
        rw [Fin.sum_univ_succ]
      _ = target.cosine 0 ^ 2 +
          (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.cosine k.succ ^ 2 := by
        rw [hZeroPair]
        simp_rw [hCosSucc]
        calc
          target.cosine 0 * target.cosine 0 +
              ∑ k : Fin target.degree,
                target.cosine k.succ * ((1 / 2 : ℝ) * target.cosine k.succ) =
              target.cosine 0 ^ 2 + ∑ k : Fin target.degree,
                (1 / 2 : ℝ) * target.cosine k.succ ^ 2 := by
              congr 1
              · ring
              · apply Finset.sum_congr rfl
                intro k _
                ring
          _ = _ := by rw [Finset.mul_sum]
  have hSinPart :
      (∫ x, target.eval x * S x ∂normalizedIntervalMeasure) =
        (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.sine k ^ 2 := by
    calc
      (∫ x, target.eval x * S x ∂normalizedIntervalMeasure) =
          ∫ x, ∑ q : Fin target.degree, target.sine q *
            (target.eval x * Real.sin (Real.pi * ((q : ℝ) + 1) * x))
            ∂normalizedIntervalMeasure := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [S]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = ∑ q : Fin target.degree, ∫ x, target.sine q *
          (target.eval x * Real.sin (Real.pi * ((q : ℝ) + 1) * x))
          ∂normalizedIntervalMeasure := by
        rw [integral_finsetSum]
        intro q _
        exact hSinTerm q
      _ = ∑ q : Fin target.degree, target.sine q *
          (∫ x, target.eval x * Real.sin (Real.pi * ((q : ℝ) + 1) * x)
            ∂normalizedIntervalMeasure) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [integral_const_mul]
      _ = (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.sine k ^ 2 := by
        simp_rw [hSinPair]
        calc
          (∑ k : Fin target.degree,
              target.sine k * ((1 / 2 : ℝ) * target.sine k)) =
              ∑ k : Fin target.degree, (1 / 2 : ℝ) * target.sine k ^ 2 := by
              apply Finset.sum_congr rfl
              intro k _
              ring
          _ = _ := by rw [Finset.mul_sum]
  unfold populationNormSq
  calc
    (∫ x, target.eval x ^ 2 ∂normalizedIntervalMeasure) =
        ∫ x, target.eval x * (C x + S x) ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [C, S]
      unfold eval
      ring
    _ = (∫ x, target.eval x * C x ∂normalizedIntervalMeasure) +
        ∫ x, target.eval x * S x ∂normalizedIntervalMeasure := by
      rw [show (fun x => target.eval x * (C x + S x)) =
          fun x => target.eval x * C x + target.eval x * S x by
            funext x
            ring]
      exact integral_add hEC hES
    _ = target.cosine 0 ^ 2 +
        (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.cosine k.succ ^ 2 +
        (1 / 2 : ℝ) * ∑ k : Fin target.degree, target.sine k ^ 2 := by
      rw [hCosPart, hSinPart]

end RealTrigPolynomial

end

end MMNNTrain
