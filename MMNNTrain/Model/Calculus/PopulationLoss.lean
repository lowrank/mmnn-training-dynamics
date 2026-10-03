import MMNNTrain.Model.Network.Architecture
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
## Mathematical correspondence

Role: Target and loss-definition scaffold.
Mathematical content: The source measure is normalized Lebesgue measure on [-1,1]; the population
loss is the squared residual norm of a real trigonometric target.
Lean entry: `populationLoss`.
Manuscript references (secondary): `eq: target introduction`, `eq: main hitting conclusion`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
The normalized population loss and fixed trigonometric targets from the
main theorem.  The loss is defined on the actual MMNN output; later
calculus work will identify its parameter gradient.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A real trigonometric polynomial in the Fourier convention used by the
manuscript.  The cosine coefficient includes frequency zero; sine terms use
the positive frequencies `1, ..., degree`. -/
structure RealTrigPolynomial where
  degree : ℕ
  cosine : Fin (degree + 1) → ℝ
  sine : Fin degree → ℝ

/-- Evaluate a real trigonometric polynomial on the source interval. -/
def RealTrigPolynomial.eval (target : RealTrigPolynomial) (x : ℝ) : ℝ :=
  (∑ k, target.cosine k * Real.cos (Real.pi * (k : ℝ) * x)) +
    ∑ k, target.sine k * Real.sin (Real.pi * ((k : ℝ) + 1) * x)

/-- Normalized Lebesgue measure on `[-1, 1]`. -/
def normalizedIntervalMeasure : Measure ℝ :=
  (1 / 2 : ENNReal) •
    (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)

/-- The normalizing measure has total mass one. -/
theorem normalizedIntervalMeasure_univ :
    normalizedIntervalMeasure Set.univ = 1 := by
  simp only [normalizedIntervalMeasure, Measure.smul_apply,
    Measure.restrict_apply_univ, Real.volume_Icc, one_div]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Squared population norm for scalar functions on the source interval. -/
def populationNormSq (f : ℝ → ℝ) : ℝ :=
  ∫ x, f x ^ 2 ∂normalizedIntervalMeasure

/-- The MMNN residual against a fixed target. -/
def residual {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (target : ℝ → ℝ) : ℝ → ℝ :=
  fun x => network fixed trainable x - target x

/-- The source's exact population loss `L = 1/2 ‖f - g‖²`. -/
def populationLoss {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (target : ℝ → ℝ) : ℝ :=
  (1 / 2) * populationNormSq (residual fixed trainable target)

/-- The loss associated with a parameter trajectory. -/
def populationLossTrace {n r : ℕ} (fixed : FixedParameters n r)
    (target : ℝ → ℝ) (trajectory : ℕ → TrainableParameters n r) : ℕ → ℝ :=
  fun m => populationLoss fixed (trajectory m) target

/-- A squared population norm is nonnegative, without any integrability
side condition because the Bochner integral of a nonnegative real function
is nonnegative. -/
theorem populationNormSq_nonneg (f : ℝ → ℝ) : 0 ≤ populationNormSq f :=
  MeasureTheory.integral_nonneg fun x => sq_nonneg (f x)

/-- The concrete MMNN population loss is nonnegative. -/
theorem populationLoss_nonneg {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (target : ℝ → ℝ) :
    0 ≤ populationLoss fixed trainable target :=
  mul_nonneg (by norm_num) (populationNormSq_nonneg _)

/-- Every entry of the concrete population-loss trace is nonnegative. -/
theorem populationLossTrace_nonneg {n r : ℕ} (fixed : FixedParameters n r)
    (target : ℝ → ℝ) (trajectory : ℕ → TrainableParameters n r) (m : ℕ) :
    0 ≤ populationLossTrace fixed target trajectory m :=
  populationLoss_nonneg _ _ _

end

end MMNNTrain
