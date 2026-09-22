import MMNNTrain.InitializationOuterFeatureMatrixFiberDirectTaylorTruncatedReferenceTail
import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceDeterminantTail

/-!
Deterministic calibration of the direct-Taylor mean-reference radius.

The analytic tail supplies an entrywise radius.  This file converts a
uniform entry bound and a scalar determinant margin into positivity of the
standard finite `2 x 2` determinant threshold.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The finite determinant loss is bounded by a uniform-entry quadratic
expression. -/
theorem finiteTwoDeterminantEntrywiseLoss_le_of_uniform_entry_bound
    {A δ : ℝ} (reference : Matrix (Fin 2) (Fin 2) ℝ) (hδ : 0 ≤ δ)
    (h00 : |reference 0 0| ≤ A) (h01 : |reference 0 1| ≤ A)
    (h10 : |reference 1 0| ≤ A) (h11 : |reference 1 1| ≤ A) :
    finiteTwoDeterminantEntrywiseLoss reference δ ≤ 4 * A * δ + 2 * δ ^ 2 := by
  have h00' : |reference 0 0| * δ ≤ A * δ :=
    mul_le_mul_of_nonneg_right h00 hδ
  have h01' : |reference 0 1| * δ ≤ A * δ :=
    mul_le_mul_of_nonneg_right h01 hδ
  have h10' : |reference 1 0| * δ ≤ A * δ :=
    mul_le_mul_of_nonneg_right h10 hδ
  have h11' : |reference 1 1| * δ ≤ A * δ :=
    mul_le_mul_of_nonneg_right h11 hδ
  unfold finiteTwoDeterminantEntrywiseLoss
  calc
    |reference 0 0| * δ + |reference 1 1| * δ + δ * δ +
          |reference 0 1| * δ + |reference 1 0| * δ + δ * δ ≤
        A * δ + A * δ + δ * δ + A * δ + A * δ + δ * δ := by
      nlinarith [h00', h01', h10', h11']
    _ = 4 * A * δ + 2 * δ ^ 2 := by ring

/-- A uniform reference-entry bound and a strict scalar margin make the
determinant threshold after an entrywise radius positive. -/
theorem positive_determinant_threshold_of_uniform_entry_bound
    {A δ : ℝ} (reference : Matrix (Fin 2) (Fin 2) ℝ)
    (hδ : 0 ≤ δ) (h00 : |reference 0 0| ≤ A) (h01 : |reference 0 1| ≤ A)
    (h10 : |reference 1 0| ≤ A) (h11 : |reference 1 1| ≤ A)
    (hmargin : 4 * A * δ + 2 * δ ^ 2 < reference.det) :
    0 < reference.det - finiteTwoDeterminantEntrywiseLoss reference δ := by
  have hloss := finiteTwoDeterminantEntrywiseLoss_le_of_uniform_entry_bound
    reference hδ h00 h01 h10 h11
  linarith

/-- The explicit direct-Taylor truncated-mean radius is admissible for the
positive determinant threshold whenever its scalar stability margin closes. -/
theorem positive_initializationDirectTaylorTruncatedMeanReferenceDetThreshold
    {n r N M : ℕ} (target : RealTrigPolynomial)
    (W H deviation tau A epsilon : ℝ)
    (reference : Matrix (Fin 2) (Fin 2) ℝ)
    (hδ : 0 ≤ epsilon +
      initializationDirectTaylorTruncatedMeanReferenceRadius
        (n := n) (r := r) (N := N) target M W H deviation tau)
    (h00 : |reference 0 0| ≤ A) (h01 : |reference 0 1| ≤ A)
    (h10 : |reference 1 0| ≤ A) (h11 : |reference 1 1| ≤ A)
    (hmargin : 4 * A *
        (epsilon + initializationDirectTaylorTruncatedMeanReferenceRadius
          (n := n) (r := r) (N := N) target M W H deviation tau) +
      2 * (epsilon + initializationDirectTaylorTruncatedMeanReferenceRadius
        (n := n) (r := r) (N := N) target M W H deviation tau) ^ 2 < reference.det) :
    0 < reference.det - finiteTwoDeterminantEntrywiseLoss reference
      (epsilon + initializationDirectTaylorTruncatedMeanReferenceRadius
        (n := n) (r := r) (N := N) target M W H deviation tau) := by
  exact positive_determinant_threshold_of_uniform_entry_bound reference hδ h00 h01 h10 h11
    hmargin

end RealTrigPolynomial

end

end MMNNTrain
