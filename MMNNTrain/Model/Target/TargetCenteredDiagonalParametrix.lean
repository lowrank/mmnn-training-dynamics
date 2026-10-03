import MMNNTrain.Model.Target.TargetL2Finite
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
The canonical diagonal coordinates on the manuscript's two-generator target
space.  Centering the target against the constant generator makes its finite
Gram matrix diagonal.  This is deterministic finite-dimensional preparation
for a future population-covariance parametrix; it asserts no covariance
estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The target with its constant component removed in normalized `L²`. -/
def centeredTargetL2 (target : RealTrigPolynomial) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  target.evalL2 - target.cosine 0 • oneL2

/-- The orthogonal constant/centered-target coordinates of the target space. -/
def centeredTargetL2Basis (target : RealTrigPolynomial) :
    Fin 2 → Lp ℝ 2 normalizedIntervalMeasure
  | 0 => oneL2
  | 1 => target.centeredTargetL2

/-- The squared norm of the centered target coordinate. -/
def centeredTargetL2Energy (target : RealTrigPolynomial) : ℝ :=
  inner ℝ target.centeredTargetL2 target.centeredTargetL2

/-- The exact finite Gram matrix in the centered target coordinates. -/
def centeredTargetL2Gram (target : RealTrigPolynomial) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.gram ℝ target.centeredTargetL2Basis

theorem inner_oneL2_self_eq_one : inner ℝ oneL2 oneL2 = 1 := by
  rw [L2.inner_def]
  have hone : (oneL2 : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure] fun _ => (1 : ℝ) := by
    exact one_memLpTwo.coeFn_toLp
  calc
    (∫ x, (oneL2 : ℝ → ℝ) x * (oneL2 : ℝ → ℝ) x
        ∂normalizedIntervalMeasure) =
        ∫ _ : ℝ, (1 : ℝ) ∂normalizedIntervalMeasure := by
          apply integral_congr_ae
          filter_upwards [hone] with x hx
          rw [hx]
          norm_num
    _ = 1 := normalized_integral_one

theorem inner_oneL2_evalL2_eq_cosine_zero (target : RealTrigPolynomial) :
    inner ℝ oneL2 target.evalL2 = target.cosine 0 := by
  rw [L2.inner_def]
  have hone : (oneL2 : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure] fun _ => (1 : ℝ) := by
    exact one_memLpTwo.coeFn_toLp
  calc
    _ =
        ∫ x, target.eval x ∂normalizedIntervalMeasure := by
          apply integral_congr_ae
          filter_upwards [hone, target.evalL2_coeFn_ae] with x h1 htarget
          rw [h1, htarget, Real.inner_apply]
          ring
    _ = target.cosine 0 := target.normalized_integral_eval_eq_cosine_zero

theorem inner_oneL2_centeredTargetL2_eq_zero (target : RealTrigPolynomial) :
    inner ℝ oneL2 target.centeredTargetL2 = 0 := by
  rw [centeredTargetL2, inner_sub_right, inner_smul_right,
    inner_oneL2_evalL2_eq_cosine_zero, inner_oneL2_self_eq_one]
  ring

theorem inner_centeredTargetL2_oneL2_eq_zero (target : RealTrigPolynomial) :
    inner ℝ target.centeredTargetL2 oneL2 = 0 := by
  simpa only [real_inner_comm] using target.inner_oneL2_centeredTargetL2_eq_zero

theorem centeredTargetL2Energy_eq (target : RealTrigPolynomial) :
    target.centeredTargetL2Energy =
      inner ℝ target.evalL2 target.evalL2 - target.cosine 0 ^ 2 := by
  rw [centeredTargetL2Energy, centeredTargetL2, inner_sub_sub_self]
  simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm oneL2 target.evalL2,
    inner_oneL2_evalL2_eq_cosine_zero, inner_oneL2_self_eq_one]
  ring

theorem centeredTargetL2Gram_eq_diagonal (target : RealTrigPolynomial) :
    target.centeredTargetL2Gram =
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then 1 else target.centeredTargetL2Energy) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change inner ℝ oneL2 oneL2 = 1
    exact inner_oneL2_self_eq_one
  · change inner ℝ oneL2 target.centeredTargetL2 = 0
    exact target.inner_oneL2_centeredTargetL2_eq_zero
  · change inner ℝ target.centeredTargetL2 oneL2 = 0
    exact target.inner_centeredTargetL2_oneL2_eq_zero
  · change inner ℝ target.centeredTargetL2 target.centeredTargetL2 =
      target.centeredTargetL2Energy
    rfl

/-- The explicit inverse coefficient vector for the diagonal target Gram
matrix, when the centered target has nonzero `L²` energy. -/
def centeredTargetL2GramParametrix (target : RealTrigPolynomial)
    (a : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => a 0
  | 1 => a 1 / target.centeredTargetL2Energy

/-- The centered-coordinate Gram action applied to its explicit parametrix
is the identity, provided the nonconstant coordinate has nonzero energy. -/
theorem centeredTargetL2Gram_mulVec_parametrix
    (target : RealTrigPolynomial) {a : Fin 2 → ℝ}
    (henergy : target.centeredTargetL2Energy ≠ 0) :
    Matrix.mulVec target.centeredTargetL2Gram
      (target.centeredTargetL2GramParametrix a) = a := by
  rw [centeredTargetL2Gram_eq_diagonal]
  funext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i
  · simp [centeredTargetL2GramParametrix]
  · change target.centeredTargetL2Energy *
      (a 1 / target.centeredTargetL2Energy) = a 1
    exact mul_div_cancel₀ _ henergy

end RealTrigPolynomial

end

end MMNNTrain
