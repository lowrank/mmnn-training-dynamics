import MMNNTrain.FiniteSourceRidgeQuadraticSpectral

/-!
# A trace-controlled norm tail for finite Gaussian synthesis

The zero covariance map in the existing ridge-energy Chernoff theorem
majorizes the ordinary squared norm. This avoids a second spectral proof.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A finite Gaussian synthesis with Hilbert--Schmidt mass at most one has
a width-independent exponential tail for its squared norm. -/
theorem measureReal_norm_sq_standardizedOutputAmplitude_synthesis_ge_exp
    {n r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : InitialAmplitudeEuclideanSpace n →L[ℝ] H) (hn : n ≠ 0)
    (hS : ∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ 1)
    (threshold : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤
        ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} ≤
      Real.exp (-(threshold / 2) + 1 / 3) := by
  let T : InitialAmplitudeEuclideanSpace n →L[ℝ] H := 0
  have htrace :
      (finiteSourceCovarianceResolventQuadraticMatrix T S 1 (by norm_num)).trace ≤ 1 := by
    have h := finiteSourceCovarianceResolventQuadraticMatrix_trace_le_hilbertSchmidt_sq_div
      T S (by norm_num : (0 : ℝ) < 1)
    rw [euclideanBasisHilbertSchmidtNorm_sq] at h
    have h' : (finiteSourceCovarianceResolventQuadraticMatrix T S 1
        (by norm_num)).trace ≤
        ∑ k : Fin n, ‖S (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
      simpa only [div_one] using h
    exact h'.trans hS
  have henergy := measureReal_finiteSourceCovarianceResolventEnergy_ge_exp_trace_of_half_domain
    (r := r) T S (by norm_num : (0 : ℝ) < 1) threshold 1 1 hn (by norm_num)
    htrace (by norm_num)
  have hresolvent : finiteRankCovarianceResolvent T 1 (by norm_num) =
      ContinuousLinearMap.id ℝ H := by
    have hshift : finiteRankCovarianceShift T 1 = ContinuousLinearMap.id ℝ H := by
      ext y
      simp [T, finiteRankCovarianceShift]
    have h := finiteRankCovarianceShift_mul_resolvent T (by norm_num : (0 : ℝ) < 1)
    rw [hshift] at h
    apply ContinuousLinearMap.ext
    intro y
    have hy := congrArg (fun R : H →L[ℝ] H ↦ R y) h
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.id_apply,
      one_apply_eq_self] using hy
  have hsubset :
      {z | threshold ≤
        ‖S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2} ⊆
      {z | threshold ≤ inner ℝ
        (finiteRankCovarianceResolvent T 1 (by norm_num)
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
          (S (initializationStandardizedOutputAmplitudeEuclideanVector n r z))} := by
    intro z hz
    simpa only [hresolvent, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq] using hz
  exact (measureReal_mono hsubset).trans (by simpa only [one_mul] using henergy)

end

end MMNNTrain
