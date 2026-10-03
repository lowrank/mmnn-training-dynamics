import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickHiddenResponseL2Transport

/-!
# Hidden-response transport on the source support

The normalized source measure is supported on `[-1,1]`. This variant of
aggregate response transport needs the matrix-field segment bound only there;
it leaves the previously published all-real theorem unchanged.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem norm_sq_hiddenBiasFeatureL2_sub_eq_integral_support
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (i : Fin r) :
    ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
      tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2 =
      ∫ x, (hiddenTangentCoefficient fixed parameters i x -
        hiddenTangentCoefficient fixed center i x) ^ 2
        ∂normalizedIntervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub
      (tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i))
      (tangentCoordinateFeatureL2 fixed center (.hiddenBias i)),
    tangentCoordinateFeatureL2_coeFn_ae fixed parameters (.hiddenBias i),
    tangentCoordinateFeatureL2_coeFn_ae fixed center (.hiddenBias i)]
    with x hsub hp hc
  rw [hsub, Pi.sub_apply, hp, hc, Real.inner_apply]
  change (hiddenTangentCoefficient fixed parameters i x -
      hiddenTangentCoefficient fixed center i x) *
    (hiddenTangentCoefficient fixed parameters i x -
      hiddenTangentCoefficient fixed center i x) = _
  ring

/-- Aggregate source-`L²` hidden-response transport from a segment bound
only on the support of the normalized source measure. -/
theorem sum_sq_hiddenBiasFeatureL2_sub_le_of_projectedRow_and_matrixSegment_on_sourceIcc
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (R C : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 2) ≤ R * ∑ i, u i ^ 2)
    (hfield : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (u : Fin r → ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      |∑ k, ((∑ i, u i * fixed.outerWeight k i) * center.outputAmplitude k) *
        (∑ i, (hiddenCoordinate fixed parameters i x -
          hiddenCoordinate fixed center i x) * fixed.outerWeight k i) *
        Real.sin (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i *
            (hiddenCoordinate fixed center i x + t *
              (hiddenCoordinate fixed parameters i x -
                hiddenCoordinate fixed center i x)))| ≤
        C * Real.sqrt (∑ i, u i ^ 2)) :
    (∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
      tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) ≤
      (Real.sqrt R * Real.sqrt (∑ k,
        (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) + C) ^ 2 := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  let D : ℝ := Real.sqrt R * Real.sqrt (∑ k,
    (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) + C
  let f : Fin r → ℝ → ℝ := fun i x ↦
    (hiddenTangentCoefficient fixed parameters i x -
      hiddenTangentCoefficient fixed center i x) ^ 2
  have hD : 0 ≤ D := add_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC
  have hfint (i : Fin r) : Integrable (f i) normalizedIntervalMeasure := by
    change Integrable (fun x ↦
      (hiddenTangentCoefficient fixed parameters i x -
        hiddenTangentCoefficient fixed center i x) ^ 2) normalizedIntervalMeasure
    rw [normalizedIntervalMeasure]
    exact ((continuous_hiddenTangentCoefficient fixed parameters i).sub
      (continuous_hiddenTangentCoefficient fixed center i)).pow 2 |>.integrableOn_Icc
        |>.smul_measure (by norm_num)
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      (∑ i, f i x) ≤ D ^ 2 := by
    have h := sqrt_sum_sq_hiddenTangentCoefficient_sub_le_of_projectedRow_and_matrixSegment
      fixed center parameters x R C hR hC hrow (hfield x hx)
    have hsum : 0 ≤ ∑ i, f i x := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) hD).mpr h
    rw [Real.sq_sqrt hsum] at hsq
    exact hsq
  calc
    (∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
        tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) =
        ∑ i, ∫ x, f i x ∂normalizedIntervalMeasure := by
      apply Finset.sum_congr rfl
      intro i _
      exact norm_sq_hiddenBiasFeatureL2_sub_eq_integral_support fixed center parameters i
    _ = ∫ x, ∑ i, f i x ∂normalizedIntervalMeasure := by
      rw [integral_finsetSum Finset.univ (by
        intro i _
        exact hfint i)]
    _ ≤ ∫ _x, D ^ 2 ∂normalizedIntervalMeasure := by
      apply integral_mono_ae
      · exact integrable_finsetSum _ (fun i _ ↦ hfint i)
      · exact integrable_const _
      · have hsource : ∀ᵐ x ∂normalizedIntervalMeasure,
            x ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [normalizedIntervalMeasure]
          exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
            (1 / 2 : ENNReal)
        filter_upwards [hsource] with x hx
        exact hpoint x hx
    _ = D ^ 2 := by
      rw [integral_const]
      rw [show normalizedIntervalMeasure.real Set.univ = 1 by
        change (normalizedIntervalMeasure Set.univ).toReal = 1
        rw [normalizedIntervalMeasure_univ]
        norm_num]
      ring

#print axioms sum_sq_hiddenBiasFeatureL2_sub_le_of_projectedRow_and_matrixSegment_on_sourceIcc

end

end MMNNTrain
