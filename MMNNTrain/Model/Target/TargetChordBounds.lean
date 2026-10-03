import MMNNTrain.Model.Target.TargetRegularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Explicit source-chord control for the fixed finite trigonometric target.
The envelope is the coefficient `ℓ¹` norm weighted by the corresponding
Fourier frequencies.
-/

namespace MMNNTrain

noncomputable section

namespace RealTrigPolynomial

/-- The finite Fourier-frequency-weighted `ℓ¹` envelope of a target. -/
def lipschitzEnvelope (target : RealTrigPolynomial) : ℝ :=
  (∑ k, |target.cosine k| * (Real.pi * (k : ℝ))) +
    ∑ k, |target.sine k| * (Real.pi * ((k : ℝ) + 1))

/-- Each cosine summand has the expected frequency-weighted chord bound. -/
private theorem abs_cosineTerm_sub_le (target : RealTrigPolynomial)
    (k : Fin (target.degree + 1)) (x y : ℝ) :
    |target.cosine k * Real.cos (Real.pi * (k : ℝ) * x) -
        target.cosine k * Real.cos (Real.pi * (k : ℝ) * y)| ≤
      (|target.cosine k| * (Real.pi * (k : ℝ))) * |x - y| := by
  calc
    |target.cosine k * Real.cos (Real.pi * (k : ℝ) * x) -
        target.cosine k * Real.cos (Real.pi * (k : ℝ) * y)| =
        |target.cosine k| *
          |Real.cos (Real.pi * (k : ℝ) * x) -
            Real.cos (Real.pi * (k : ℝ) * y)| := by
              rw [← mul_sub, abs_mul]
    _ ≤ |target.cosine k| *
          |Real.pi * (k : ℝ) * x - Real.pi * (k : ℝ) * y| :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _)
    _ = (|target.cosine k| * (Real.pi * (k : ℝ))) * |x - y| := by
      rw [show Real.pi * (k : ℝ) * x - Real.pi * (k : ℝ) * y =
          (Real.pi * (k : ℝ)) * (x - y) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _))]
      ring

/-- Each sine summand has the expected frequency-weighted chord bound. -/
private theorem abs_sineTerm_sub_le (target : RealTrigPolynomial)
    (k : Fin target.degree) (x y : ℝ) :
    |target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * x) -
        target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * y)| ≤
      (|target.sine k| * (Real.pi * ((k : ℝ) + 1))) * |x - y| := by
  calc
    |target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * x) -
        target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * y)| =
        |target.sine k| *
          |Real.sin (Real.pi * ((k : ℝ) + 1) * x) -
            Real.sin (Real.pi * ((k : ℝ) + 1) * y)| := by
              rw [← mul_sub, abs_mul]
    _ ≤ |target.sine k| *
          |Real.pi * ((k : ℝ) + 1) * x - Real.pi * ((k : ℝ) + 1) * y| :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)
    _ = (|target.sine k| * (Real.pi * ((k : ℝ) + 1))) * |x - y| := by
      rw [show Real.pi * ((k : ℝ) + 1) * x - Real.pi * ((k : ℝ) + 1) * y =
          (Real.pi * ((k : ℝ) + 1)) * (x - y) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg Real.pi_pos.le (by positivity : 0 ≤ (k : ℝ) + 1))]
      ring

/-- A fixed trigonometric target has the finite explicit source-chord bound
given by its frequency-weighted coefficient envelope. -/
theorem abs_eval_sub_le_lipschitzEnvelope (target : RealTrigPolynomial) (x y : ℝ) :
    |target.eval x - target.eval y| ≤ target.lipschitzEnvelope * |x - y| := by
  have hsub : target.eval x - target.eval y =
      (∑ k, target.cosine k *
          (Real.cos (Real.pi * (k : ℝ) * x) - Real.cos (Real.pi * (k : ℝ) * y))) +
        ∑ k, target.sine k *
          (Real.sin (Real.pi * ((k : ℝ) + 1) * x) -
            Real.sin (Real.pi * ((k : ℝ) + 1) * y)) := by
    unfold eval
    calc
      _ =
          ((∑ k, target.cosine k * Real.cos (Real.pi * (k : ℝ) * x)) -
            ∑ k, target.cosine k * Real.cos (Real.pi * (k : ℝ) * y)) +
          ((∑ k, target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * x)) -
            ∑ k, target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * y)) := by ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring
  calc
    |target.eval x - target.eval y| =
        |(∑ k, target.cosine k *
          (Real.cos (Real.pi * (k : ℝ) * x) - Real.cos (Real.pi * (k : ℝ) * y))) +
          ∑ k, target.sine k *
            (Real.sin (Real.pi * ((k : ℝ) + 1) * x) -
              Real.sin (Real.pi * ((k : ℝ) + 1) * y))| := by rw [hsub]
    _ ≤ |∑ k, target.cosine k *
          (Real.cos (Real.pi * (k : ℝ) * x) - Real.cos (Real.pi * (k : ℝ) * y))| +
          |∑ k, target.sine k *
            (Real.sin (Real.pi * ((k : ℝ) + 1) * x) -
              Real.sin (Real.pi * ((k : ℝ) + 1) * y))| := abs_add_le _ _
    _ ≤ (∑ k, |target.cosine k *
          (Real.cos (Real.pi * (k : ℝ) * x) - Real.cos (Real.pi * (k : ℝ) * y))|) +
          ∑ k, |target.sine k *
            (Real.sin (Real.pi * ((k : ℝ) + 1) * x) -
              Real.sin (Real.pi * ((k : ℝ) + 1) * y))| :=
      add_le_add (Finset.abs_sum_le_sum_abs _ Finset.univ)
        (Finset.abs_sum_le_sum_abs _ Finset.univ)
    _ ≤ (∑ k, (|target.cosine k| * (Real.pi * (k : ℝ))) * |x - y|) +
          ∑ k, (|target.sine k| * (Real.pi * ((k : ℝ) + 1))) * |x - y| := by
      gcongr with k
      · simpa only [mul_sub] using abs_cosineTerm_sub_le target k x y
      · simpa only [mul_sub] using abs_sineTerm_sub_le target k x y
    _ = target.lipschitzEnvelope * |x - y| := by
      unfold lipschitzEnvelope
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring

end RealTrigPolynomial

end

end MMNNTrain
