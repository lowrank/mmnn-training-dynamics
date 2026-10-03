import MMNNTrain.Model.Target.TrigonometricMeanZero

/-!
Exact normalized means of the finite real trigonometric target family.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

private theorem integrable_cos_mode (m : ℕ) :
    Integrable (fun x : ℝ => Real.cos (Real.pi * (m : ℝ) * x))
      normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact (by fun_prop : Continuous fun x : ℝ =>
    Real.cos (Real.pi * (m : ℝ) * x)).integrableOn_Icc.smul_measure (by norm_num)

private theorem integrable_sin_mode (m : ℕ) :
    Integrable (fun x : ℝ => Real.sin (Real.pi * (m : ℝ) * x))
      normalizedIntervalMeasure := by
  rw [normalizedIntervalMeasure]
  exact (by fun_prop : Continuous fun x : ℝ =>
    Real.sin (Real.pi * (m : ℝ) * x)).integrableOn_Icc.smul_measure (by norm_num)

/-- The normalized source mean of a finite real trigonometric target is its
zero-frequency cosine coefficient. -/
theorem normalized_integral_eval_eq_cosine_zero (target : RealTrigPolynomial) :
    (∫ x, target.eval x ∂normalizedIntervalMeasure) = target.cosine 0 := by
  have hcosTerm (k : Fin (target.degree + 1)) :
      Integrable (fun x : ℝ => target.cosine k *
        Real.cos (Real.pi * (k : ℝ) * x)) normalizedIntervalMeasure := by
    simpa using (integrable_cos_mode (k : ℕ)).const_mul (target.cosine k)
  have hsinTerm (k : Fin target.degree) :
      Integrable (fun x : ℝ => target.sine k *
        Real.sin (Real.pi * ((k : ℝ) + 1) * x)) normalizedIntervalMeasure := by
    simpa using (integrable_sin_mode ((k : ℕ) + 1)).const_mul (target.sine k)
  have hcosSum : Integrable (fun x : ℝ => ∑ k,
      target.cosine k * Real.cos (Real.pi * (k : ℝ) * x)) normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ fun k _ => hcosTerm k
  have hsinSum : Integrable (fun x : ℝ => ∑ k,
      target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * x)) normalizedIntervalMeasure :=
    integrable_finsetSum Finset.univ fun k _ => hsinTerm k
  have hcosSucc (k : Fin target.degree) :
      (∫ x, Real.cos (Real.pi * ((k : ℝ) + 1) * x)
        ∂normalizedIntervalMeasure) = 0 := by
    simpa using normalized_integral_cos_pi_nat_eq_zero (k.val + 1) (Nat.succ_pos _)
  have hsinMode (k : Fin target.degree) :
      (∫ x, Real.sin (Real.pi * ((k : ℝ) + 1) * x)
        ∂normalizedIntervalMeasure) = 0 := by
    simpa using normalized_integral_sin_pi_nat_eq_zero (k.val + 1) (Nat.succ_pos _)
  have hcosZero :
      (∫ x, Real.cos (Real.pi * ((0 : Fin (target.degree + 1)) : ℝ) * x)
        ∂normalizedIntervalMeasure) = 1 := by
    simpa using normalized_integral_one
  have hcosMean :
      (∫ x, ∑ k, target.cosine k *
        Real.cos (Real.pi * (k : ℝ) * x) ∂normalizedIntervalMeasure) =
        target.cosine 0 := by
    calc
      (∫ x, ∑ k, target.cosine k *
        Real.cos (Real.pi * (k : ℝ) * x) ∂normalizedIntervalMeasure) =
          ∑ k, ∫ x, target.cosine k *
            Real.cos (Real.pi * (k : ℝ) * x) ∂normalizedIntervalMeasure := by
              rw [integral_finsetSum Finset.univ fun k _ => hcosTerm k]
      _ = ∑ k, target.cosine k *
          (∫ x, Real.cos (Real.pi * (k : ℝ) * x) ∂normalizedIntervalMeasure) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [integral_const_mul]
      _ = target.cosine 0 *
          (∫ x, Real.cos (Real.pi * ((0 : Fin (target.degree + 1)) : ℝ) * x)
            ∂normalizedIntervalMeasure) +
          ∑ k : Fin target.degree, target.cosine (Fin.succ k) *
            (∫ x, Real.cos (Real.pi * ((Fin.succ k : Fin (target.degree + 1)) : ℝ) * x)
              ∂normalizedIntervalMeasure) := by
            rw [Fin.sum_univ_succ]
      _ = target.cosine 0 := by
            rw [hcosZero]
            simp [hcosSucc]
  have hsinMean :
      (∫ x, ∑ k, target.sine k *
        Real.sin (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) = 0 := by
    calc
      (∫ x, ∑ k, target.sine k *
        Real.sin (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure) =
          ∑ k, ∫ x, target.sine k *
            Real.sin (Real.pi * ((k : ℝ) + 1) * x) ∂normalizedIntervalMeasure := by
              rw [integral_finsetSum Finset.univ fun k _ => hsinTerm k]
      _ = ∑ k, target.sine k *
          (∫ x, Real.sin (Real.pi * ((k : ℝ) + 1) * x)
            ∂normalizedIntervalMeasure) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [integral_const_mul]
      _ = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            rw [hsinMode k, mul_zero]
  unfold eval
  rw [integral_add hcosSum hsinSum, hcosMean, hsinMean, add_zero]

/-- A target whose zero-frequency cosine coefficient vanishes has normalized
mean zero. -/
theorem normalized_integral_eval_eq_zero_of_cosine_zero (target : RealTrigPolynomial)
    (hzero : target.cosine 0 = 0) :
    (∫ x, target.eval x ∂normalizedIntervalMeasure) = 0 := by
  rw [normalized_integral_eval_eq_cosine_zero, hzero]

end RealTrigPolynomial

end

end MMNNTrain
