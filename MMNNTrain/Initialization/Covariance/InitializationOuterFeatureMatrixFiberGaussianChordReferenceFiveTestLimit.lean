import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordReferenceLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The diagonal limit of the width-normalized five-test Gaussian-chord reference.

The finite five-row determinant tail needs a lower bound which does not lose
with the width.  This file isolates the analytic part of that input: the
literal normalized five-test matrix converges, entrywise and in determinant,
to an explicit matrix for the diagonal Gaussian-chord limit kernel.  A later
strict-kernel argument need only prove that one limiting determinant is
positive; the eventual finite-width floor is then immediate here.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

/-- The five-test matrix of the explicit diagonal Gaussian-chord limit
kernel. -/
def diagonalGaussianChordReferenceFiveTestMatrixLimit : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j ↦ ∫ p : ℝ × ℝ,
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

/-- Every normalized five-test reference entry converges along diagonal
widths to its literal limiting source integral. -/
theorem tendsto_diagonalGaussianChordReferenceFiveTestMatrix_apply
    (i j : Fin 5) :
    Tendsto (fun t : ℕ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix t t i j)
      atTop (𝓝 (diagonalGaussianChordReferenceFiveTestMatrixLimit i j)) := by
  let ν : Measure ℝ := normalizedIntervalMeasure
  let F : ℕ → ℝ × ℝ → ℝ := fun t p ↦
    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
  let f : ℝ × ℝ → ℝ := fun p ↦
    diagonalGaussianChordReferenceLimitKernel p.1 p.2 *
      trigonometricFiveTest i p.1 * trigonometricFiveTest j p.2
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hDint : Integrable (fun _ : ℝ × ℝ ↦ (2 : ℝ)) (ν.prod ν) :=
    integrable_const _
  have hmeas (t : ℕ) : AEStronglyMeasurable (F t) (ν.prod ν) := by
    dsimp only [F, ν]
    exact (integrable_initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_weighted
      t t i j).aestronglyMeasurable
  have hbound (t : ℕ) (p : ℝ × ℝ) : ‖F t p‖ ≤ 2 := by
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    rw [abs_of_nonneg
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg t t p.1 p.2)]
    calc
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel t t p.1 p.2 *
          |trigonometricFiveTest i p.1| * |trigonometricFiveTest j p.2| ≤
          (1 / 2 : ℝ) * 2 * 2 := by
            gcongr
            · exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
                t t p.1 p.2
            · exact abs_trigonometricFiveTest_le_two i p.1
            · exact abs_trigonometricFiveTest_le_two j p.2
      _ = 2 := by norm_num
  have hlim (p : ℝ × ℝ) : Tendsto (fun t : ℕ ↦ F t p) atTop (𝓝 (f p)) := by
    dsimp only [F, f]
    exact ((tendsto_diagonalGaussianChordReferenceKernel p.1 p.2).mul_const
      (trigonometricFiveTest i p.1)).mul_const (trigonometricFiveTest j p.2)
  have hintegral : Tendsto (fun t : ℕ ↦ ∫ p, F t p ∂ν.prod ν) atTop
      (𝓝 (∫ p, f p ∂ν.prod ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ)) hmeas hDint
    · intro t
      exact Eventually.of_forall fun p ↦ hbound t p
    · exact Eventually.of_forall hlim
  simpa only [initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix,
    diagonalGaussianChordReferenceFiveTestMatrixLimit, F, f, ν] using hintegral

/-- The complete normalized five-test reference matrix converges along
diagonal widths. -/
theorem tendsto_diagonalGaussianChordReferenceFiveTestMatrix :
    Tendsto (fun t : ℕ ↦
      initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix t t)
      atTop (𝓝 diagonalGaussianChordReferenceFiveTestMatrixLimit) := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  exact tendsto_diagonalGaussianChordReferenceFiveTestMatrix_apply i j

/-- Determinants of the normalized five-test references converge to the
determinant of the explicit diagonal limit matrix. -/
theorem tendsto_diagonalGaussianChordReferenceFiveTestMatrix_det :
    Tendsto (fun t : ℕ ↦
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix t t).det)
      atTop (𝓝 diagonalGaussianChordReferenceFiveTestMatrixLimit.det) := by
  have hdet : Continuous
      (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M.det) :=
    Continuous.matrix_det continuous_id
  have hdet_at : Tendsto
      (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M.det)
      (𝓝 diagonalGaussianChordReferenceFiveTestMatrixLimit)
      (𝓝 diagonalGaussianChordReferenceFiveTestMatrixLimit.det) :=
    hdet.tendsto diagonalGaussianChordReferenceFiveTestMatrixLimit
  apply hdet_at.comp
  exact tendsto_diagonalGaussianChordReferenceFiveTestMatrix

/-- Any strict lower bound for the limit determinant is eventually a lower
bound for the literal diagonal normalized five-test determinant. -/
theorem eventually_diagonalGaussianChordReferenceFiveTest_det_lower_of_limit_det_lt
    {d : ℝ} (hd : d < diagonalGaussianChordReferenceFiveTestMatrixLimit.det) :
    ∀ᶠ t : ℕ in atTop, d ≤
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceFiveTestMatrix t t).det := by
  filter_upwards [tendsto_diagonalGaussianChordReferenceFiveTestMatrix_det.eventually
    (Ioi_mem_nhds hd)] with t ht
  exact ht.le

end

end MMNNTrain
