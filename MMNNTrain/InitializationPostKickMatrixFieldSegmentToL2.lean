import MMNNTrain.InitializationPostKickMatrixQuadraticPolarization
import MMNNTrain.InitializationPostKickHiddenResponseL2SourceSupport

/-!
# Uniform quadratic matrix field to hidden-response transport

The Gaussian net argument naturally supplies a bound on every quadratic
projection of the symmetric sine-weighted matrix field. Polarization turns
that into the bilinear segment bound required by hidden-response transport.
The uniform quadratic event itself remains an explicit analytic input.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A uniform quadratic cap on the actual anchored matrix field, combined
with a hidden-curve displacement envelope, gives the exact bilinear
segment premise used by the aggregate hidden-response theorem. -/
theorem centerAmplitude_matrixFieldSegment_bilinear_le_of_quadratic
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (M E : ℝ)
    (hM : 0 ≤ M)
    (hhidden : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      Real.sqrt (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) ^ 2) ≤ E)
    (hquad : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ w : Fin r → ℝ,
        |rowQuadratic fixed.outerWeight
          (fun k ↦ center.outputAmplitude k *
            Real.sin (fixed.outerBias k +
              ∑ i, fixed.outerWeight k i *
                (hiddenCoordinate fixed center i x + t *
                  (hiddenCoordinate fixed parameters i x -
                    hiddenCoordinate fixed center i x)))) w| ≤
          M * ∑ i, w i ^ 2) :
    ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (u : Fin r → ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      |∑ k, ((∑ i, u i * fixed.outerWeight k i) * center.outputAmplitude k) *
        (∑ i, (hiddenCoordinate fixed parameters i x -
          hiddenCoordinate fixed center i x) * fixed.outerWeight k i) *
        Real.sin (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i *
            (hiddenCoordinate fixed center i x + t *
              (hiddenCoordinate fixed parameters i x -
                hiddenCoordinate fixed center i x)))| ≤
        (M * E) * Real.sqrt (∑ i, u i ^ 2) := by
  intro x hx u t ht
  let v : Fin r → ℝ := fun i ↦
    hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x
  let c : Fin n → ℝ := fun k ↦ center.outputAmplitude k *
    Real.sin (fixed.outerBias k +
      ∑ i, fixed.outerWeight k i * (hiddenCoordinate fixed center i x + t * v i))
  have hb := abs_rowBilinear_le_of_quadratic_bound fixed.outerWeight c M hM
    (hquad x hx t ht) u v
  have hrep :
      (∑ k, ((∑ i, u i * fixed.outerWeight k i) * center.outputAmplitude k) *
        (∑ i, v i * fixed.outerWeight k i) *
        Real.sin (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i *
            (hiddenCoordinate fixed center i x + t * v i))) =
      rowBilinear fixed.outerWeight c u v := by
    unfold rowBilinear
    apply Finset.sum_congr rfl
    intro k _
    dsimp [c]
    ring
  change |(∑ k, ((∑ i, u i * fixed.outerWeight k i) * center.outputAmplitude k) *
      (∑ i, v i * fixed.outerWeight k i) *
      Real.sin (fixed.outerBias k +
        ∑ i, fixed.outerWeight k i *
          (hiddenCoordinate fixed center i x + t * v i)))| ≤ _
  rw [hrep]
  calc
    |rowBilinear fixed.outerWeight c u v| ≤
        M * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := hb
    _ ≤ M * Real.sqrt (∑ i, u i ^ 2) * E := by
      exact mul_le_mul_of_nonneg_left (hhidden x hx)
        (mul_nonneg hM (Real.sqrt_nonneg _))
    _ = (M * E) * Real.sqrt (∑ i, u i ^ 2) := by ring

/-- The analytic matrix-field quadratic cap is sufficient for the literal
aggregate source-`L²` hidden-response transport. -/
theorem sum_sq_hiddenBiasFeatureL2_sub_le_of_projectedRow_and_quadraticMatrixField
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (R M E : ℝ)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 2) ≤ R * ∑ i, u i ^ 2)
    (hhidden : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      Real.sqrt (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) ^ 2) ≤ E)
    (hquad : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ w : Fin r → ℝ,
        |rowQuadratic fixed.outerWeight
          (fun k ↦ center.outputAmplitude k *
            Real.sin (fixed.outerBias k +
              ∑ i, fixed.outerWeight k i *
                (hiddenCoordinate fixed center i x + t *
                  (hiddenCoordinate fixed parameters i x -
                    hiddenCoordinate fixed center i x)))) w| ≤
          M * ∑ i, w i ^ 2) :
    (∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
      tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) ≤
      (Real.sqrt R * Real.sqrt (∑ k,
        (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) + M * E) ^ 2 := by
  have hME : 0 ≤ M * E := mul_nonneg hM hE
  have hfield := centerAmplitude_matrixFieldSegment_bilinear_le_of_quadratic
    fixed center parameters M E hM hhidden hquad
  exact sum_sq_hiddenBiasFeatureL2_sub_le_of_projectedRow_and_matrixSegment_on_sourceIcc
    fixed center parameters R (M * E) hR hME hrow hfield

#print axioms centerAmplitude_matrixFieldSegment_bilinear_le_of_quadratic
#print axioms sum_sq_hiddenBiasFeatureL2_sub_le_of_projectedRow_and_quadraticMatrixField

end

end MMNNTrain
