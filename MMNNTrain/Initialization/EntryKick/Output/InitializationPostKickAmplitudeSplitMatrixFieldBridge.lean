import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldSegmentToL2
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickRowFourthMatrixCap

/-!
# Initialized-amplitude and adaptive-amplitude matrix-field split

The initialized field can be controlled by a uniform Gaussian net event. The
post-kick amplitude increment is adaptive, but the row-fourth event controls
its matrix field deterministically at every hidden value. This file combines
those distinct inputs into the exact quadratic premise of source-`L²`
hidden-response transport.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem postKickAnchoredMatrixFieldQuadratic_eq_rowQuadratic
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) (A : Fin n → ℝ) :
    postKickAnchoredMatrixFieldQuadratic W B z u A =
      rowQuadratic W
        (fun k ↦ A k * Real.sin (B k + ∑ i, W k i * z i)) u := by
  unfold postKickAnchoredMatrixFieldQuadratic rowQuadratic
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The center-amplitude matrix field is the initialized field plus the
field of the adaptive amplitude increment. -/
theorem postKickAnchoredMatrixFieldQuadratic_amplitude_split
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (z u : Fin r → ℝ) (A₀ A₁ : Fin n → ℝ) :
    postKickAnchoredMatrixFieldQuadratic W B z u A₁ =
      postKickAnchoredMatrixFieldQuadratic W B z u A₀ +
      postKickAnchoredMatrixFieldQuadratic W B z u (fun k ↦ A₁ k - A₀ k) := by
  unfold postKickAnchoredMatrixFieldQuadratic
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Two explicit events suffice: a genuinely uniform initialized-amplitude
field cap and a uniform directional row-fourth cap. The latter can be applied
to the adaptive amplitude increment without conditioning on its value. -/
theorem postKick_centerAmplitude_matrixFieldSegment_quadratic_le_of_split
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (A₀ : Fin n → ℝ)
    (F M₀ MΔ : ℝ) (hMΔ : 0 ≤ MΔ)
    (hinitialized : ∀ z u : Fin r → ℝ,
      |postKickAnchoredMatrixFieldQuadratic
        fixed.outerWeight fixed.outerBias z u A₀| ≤ M₀ * ∑ i, u i ^ 2)
    (hfourth : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 4) ≤
        F * (∑ i, u i ^ 2) ^ 2)
    (hamplitude : F * (∑ k, (center.outputAmplitude k - A₀ k) ^ 2) ≤ MΔ ^ 2) :
    ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ u : Fin r → ℝ,
        |rowQuadratic fixed.outerWeight
          (fun k ↦ center.outputAmplitude k *
            Real.sin (fixed.outerBias k +
              ∑ i, fixed.outerWeight k i *
                (hiddenCoordinate fixed center i x + t *
                  (hiddenCoordinate fixed parameters i x -
                    hiddenCoordinate fixed center i x)))) u| ≤
          (M₀ + MΔ) * ∑ i, u i ^ 2 := by
  intro x _ t _ u
  let z : Fin r → ℝ := fun i ↦ hiddenCoordinate fixed center i x + t *
    (hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x)
  have hperturb :=
    postKickAnchoredMatrixFieldQuadratic_abs_le_of_rowFourth_amplitudeEnergy
      fixed.outerWeight fixed.outerBias
      (fun k ↦ center.outputAmplitude k - A₀ k) F MΔ hMΔ
      hfourth hamplitude z u
  have hsplit := postKickAnchoredMatrixFieldQuadratic_amplitude_split
    fixed.outerWeight fixed.outerBias z u A₀ center.outputAmplitude
  have htri := abs_add_le
    (postKickAnchoredMatrixFieldQuadratic fixed.outerWeight fixed.outerBias z u A₀)
    (postKickAnchoredMatrixFieldQuadratic fixed.outerWeight fixed.outerBias z u
      (fun k ↦ center.outputAmplitude k - A₀ k))
  rw [← hsplit] at htri
  rw [← postKickAnchoredMatrixFieldQuadratic_eq_rowQuadratic]
  change |postKickAnchoredMatrixFieldQuadratic fixed.outerWeight fixed.outerBias z u
    center.outputAmplitude| ≤ _
  nlinarith [hinitialized z u]

/-- The amplitude split supplies the exact premise consumed by the existing
aggregate source-`L²` hidden-response theorem. -/
theorem sum_sq_hiddenBiasFeatureL2_sub_le_of_initializedField_and_rowFourth
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (A₀ : Fin n → ℝ)
    (R F M₀ MΔ E : ℝ)
    (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀) (hMΔ : 0 ≤ MΔ) (hE : 0 ≤ E)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 2) ≤ R * ∑ i, u i ^ 2)
    (hhidden : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      Real.sqrt (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) ^ 2) ≤ E)
    (hinitialized : ∀ z u : Fin r → ℝ,
      |postKickAnchoredMatrixFieldQuadratic
        fixed.outerWeight fixed.outerBias z u A₀| ≤ M₀ * ∑ i, u i ^ 2)
    (hfourth : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 4) ≤
        F * (∑ i, u i ^ 2) ^ 2)
    (hamplitude : F * (∑ k, (center.outputAmplitude k - A₀ k) ^ 2) ≤ MΔ ^ 2) :
    (∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
      tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) ≤
      (Real.sqrt R * Real.sqrt (∑ k,
        (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) +
        (M₀ + MΔ) * E) ^ 2 := by
  exact sum_sq_hiddenBiasFeatureL2_sub_le_of_projectedRow_and_quadraticMatrixField
    fixed center parameters R (M₀ + MΔ) E hR (add_nonneg hM₀ hMΔ) hE
    hrow hhidden
    (postKick_centerAmplitude_matrixFieldSegment_quadratic_le_of_split
      fixed center parameters A₀ F M₀ MΔ hMΔ
      hinitialized hfourth hamplitude)

#print axioms sum_sq_hiddenBiasFeatureL2_sub_le_of_initializedField_and_rowFourth

end

end MMNNTrain
