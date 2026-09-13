import MMNNTrain.StoppedPathTangentCrossEnvelope
import Mathlib.Algebra.Order.Chebyshev

/-!
Finite empirical-Gram consequences of the deterministic stopped-path tangent
cross envelope.  This is an upper spectral bound only; it makes no Hessian,
descent, probability, or adaptive-trajectory assertion.
-/

namespace MMNNTrain

noncomputable section

/-- A uniform absolute bound on a finite tangent Gram kernel bounds its
quadratic form by the cardinality times the Euclidean coefficient energy. -/
theorem tangentKernel_quadraticForm_le_card_mul_sum_sq_of_abs_le
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {ι : Type*} [Fintype ι] (coefficient : ι → ℝ) (point : ι → ℝ) (H : ℝ)
    (hH : 0 ≤ H)
    (hkernel : ∀ x y : ℝ, |tangentKernel fixed parameters x y| ≤ H) :
    (∑ a, ∑ b, coefficient a * coefficient b *
      tangentKernel fixed parameters (point a) (point b)) ≤
      (Fintype.card ι : ℝ) * H * ∑ a, coefficient a ^ 2 := by
  classical
  have habs :
      |∑ a, ∑ b, coefficient a * coefficient b *
        tangentKernel fixed parameters (point a) (point b)| ≤
        H * (∑ a, |coefficient a|) ^ 2 := by
    calc
      |∑ a, ∑ b, coefficient a * coefficient b *
          tangentKernel fixed parameters (point a) (point b)| ≤
          ∑ a, ∑ b, |coefficient a * coefficient b *
            tangentKernel fixed parameters (point a) (point b)| := by
              calc
                |∑ a, ∑ b, coefficient a * coefficient b *
                    tangentKernel fixed parameters (point a) (point b)| ≤
                    ∑ a, |∑ b, coefficient a * coefficient b *
                      tangentKernel fixed parameters (point a) (point b)| :=
                  Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ a, ∑ b, |coefficient a * coefficient b *
                    tangentKernel fixed parameters (point a) (point b)| := by
                  apply Finset.sum_le_sum
                  intro a _
                  exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a, ∑ b, |coefficient a| * |coefficient b| *
            |tangentKernel fixed parameters (point a) (point b)| := by
              simp only [abs_mul]
      _ ≤ ∑ a, ∑ b, |coefficient a| * |coefficient b| * H := by
              apply Finset.sum_le_sum
              intro a _
              apply Finset.sum_le_sum
              intro b _
              exact mul_le_mul_of_nonneg_left (hkernel (point a) (point b))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = H * (∑ a, |coefficient a|) ^ 2 := by
              rw [show (∑ a, ∑ b, |coefficient a| * |coefficient b| * H) =
                (∑ a, |coefficient a|) * (∑ b, |coefficient b|) * H by
                  calc
                    ∑ a, ∑ b, |coefficient a| * |coefficient b| * H =
                        ∑ a, (|coefficient a| * ∑ b, |coefficient b|) * H := by
                          apply Finset.sum_congr rfl
                          intro a _
                          rw [← Finset.sum_mul, ← Finset.mul_sum]
                    _ = (∑ a, |coefficient a| * ∑ b, |coefficient b|) * H :=
                      (Finset.sum_mul _ _ _).symm
                    _ = (∑ a, |coefficient a|) * (∑ b, |coefficient b|) * H := by
                      rw [← Finset.sum_mul]]
              ring
  have hcs : (∑ a, |coefficient a|) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ a, coefficient a ^ 2 := by
    simpa only [Finset.card_univ, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun a => |coefficient a|))
  calc
    (∑ a, ∑ b, coefficient a * coefficient b *
        tangentKernel fixed parameters (point a) (point b)) ≤
        |∑ a, ∑ b, coefficient a * coefficient b *
          tangentKernel fixed parameters (point a) (point b)| := le_abs_self _
    _ ≤ H * (∑ a, |coefficient a|) ^ 2 := habs
    _ ≤ H * ((Fintype.card ι : ℝ) * ∑ a, coefficient a ^ 2) :=
      mul_le_mul_of_nonneg_left hcs hH
    _ = (Fintype.card ι : ℝ) * H * ∑ a, coefficient a ^ 2 := by ring

/-- A common absolute kernel envelope gives a normalized finite empirical
Gram quadratic bound. -/
theorem normalized_tangentKernel_quadraticForm_le_sum_sq_of_abs_le
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {ι : Type*} [Fintype ι] [Nonempty ι] (coefficient : ι → ℝ) (point : ι → ℝ)
    (H : ℝ) (hH : 0 ≤ H)
    (hkernel : ∀ x y : ℝ, |tangentKernel fixed parameters x y| ≤ H) :
    (1 / (Fintype.card ι : ℝ)) *
        (∑ a, ∑ b, coefficient a * coefficient b *
          tangentKernel fixed parameters (point a) (point b)) ≤
      H * ∑ a, coefficient a ^ 2 := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [show (1 / (Fintype.card ι : ℝ)) *
      (∑ a, ∑ b, coefficient a * coefficient b *
        tangentKernel fixed parameters (point a) (point b)) =
        (∑ a, ∑ b, coefficient a * coefficient b *
          tangentKernel fixed parameters (point a) (point b)) /
          (Fintype.card ι : ℝ) by ring]
  apply (div_le_iff₀ hcard).2
  calc
    (∑ a, ∑ b, coefficient a * coefficient b *
        tangentKernel fixed parameters (point a) (point b)) ≤
        (Fintype.card ι : ℝ) * H * ∑ a, coefficient a ^ 2 :=
      tangentKernel_quadraticForm_le_card_mul_sum_sq_of_abs_le fixed parameters
        coefficient point H hH hkernel
    _ = (H * ∑ a, coefficient a ^ 2) * (Fintype.card ι : ℝ) := by ring

/-- The manuscript stopped-path budget provides the same normalized empirical
tangent-Gram upper bound at each iterate in its finite horizon. -/
theorem ScheduledMMNNRun.normalized_tangentKernel_postEntry_quadraticForm_le_of_manuscript_budget_uniform
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E ρ : ℝ)
    (hρ : 0 ≤ ρ)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (henergy : run.postEntryWeightedGradientEnergy N ≤ 2 * E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ ρ ^ 2)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (coefficient : ι → ℝ) (point : ι → ℝ) :
    ∀ t ≤ N,
      (1 / (Fintype.card ι : ℝ)) *
          (∑ a, ∑ b, coefficient a * coefficient b *
            tangentKernel run.fixed (run.postEntryTrajectory t) (point a) (point b)) ≤
        stoppedBallTangentKernelDiagonalEnvelope run.fixed (run.postEntryTrajectory 0) ρ *
          ∑ a, coefficient a ^ 2 := by
  intro t ht
  apply normalized_tangentKernel_quadraticForm_le_sum_sq_of_abs_le
    run.fixed (run.postEntryTrajectory t) coefficient point
    (stoppedBallTangentKernelDiagonalEnvelope run.fixed (run.postEntryTrajectory 0) ρ)
  · exact le_trans
      (tangentKernel_diagonal_nonneg run.fixed (run.postEntryTrajectory t) 0)
      (run.tangentKernel_postEntry_diagonal_le_of_manuscript_budget_uniform
        N E ρ hρ hInfinity hKick henergy hbudget t ht 0)
  · intro x y
    exact run.abs_tangentKernel_postEntry_le_of_manuscript_budget_uniform
      N E ρ hρ hInfinity hKick henergy hbudget t ht x y

end

end MMNNTrain
