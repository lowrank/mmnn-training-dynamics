import MMNNTrain.Initialization.Compression.Taylor.InitializationFiniteTaylorAssembly
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterResponseTaylor
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenResponseL2Fields

/-!
Direct Taylor tails for the two initialized amplitude field families.  The
finite amplitude sum is assembled before entering the Hilbert direct sum, so
the only loss is an explicit `ℓ¹` amplitude factor.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The output-amplitude field has the amplitude-weighted sum of the actual
outer-feature Taylor remainders. -/
theorem norm_sub_outerFeatureSynthesis_sourceTaylorPolynomialTestL2_le {n r : ℕ}
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (a : Fin n → ℝ) (M : ℕ) :
    ‖outerFeatureSynthesis fixed trainable a -
        sourcePolynomialTestL2
          (∑ k, a k • sourceTaylorPolynomial (outerFeature fixed trainable k) M)‖ ≤
      ∑ k, |a k| *
        (outerFeatureDerivativeEnvelope fixed trainable k (M + 1) / M.factorial) := by
  change ‖∑ k, a k • (outerFeature_memLpTwo fixed trainable k).toLp
      (outerFeature fixed trainable k) -
        sourcePolynomialTestL2
          (∑ k, a k • sourceTaylorPolynomial (outerFeature fixed trainable k) M)‖ ≤ _
  apply norm_sub_sum_smul_sourcePolynomialTestL2_le
  intro k
  exact norm_sub_outerFeature_sourceTaylorPolynomialTestL2_le fixed trainable k M

/-- The finite response synthesis for one hidden coordinate. -/
def outerWeightCosineFeatureSynthesis {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (i : Fin r) (a : Fin n → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  ∑ k, a k • (outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
    (outerWeightCosineFeature fixed trainable k i)

/-- One finite response synthesis has the amplitude-weighted sum of its
actual cosine-column Taylor remainders. -/
theorem norm_sub_outerWeightCosineFeatureSynthesis_sourceTaylorPolynomialTestL2_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) (a : Fin n → ℝ) (M : ℕ) :
    ‖outerWeightCosineFeatureSynthesis fixed trainable i a -
        sourcePolynomialTestL2
          (∑ k, a k • sourceTaylorPolynomial
            (outerWeightCosineFeature fixed trainable k i) M)‖ ≤
      ∑ k, |a k| *
        (outerWeightCosineDerivativeEnvelope fixed trainable k i (M + 1) / M.factorial) := by
  unfold outerWeightCosineFeatureSynthesis
  apply norm_sub_sum_smul_sourcePolynomialTestL2_le
  intro k
  exact norm_sub_outerWeightCosineFeature_sourceTaylorPolynomialTestL2_le
    fixed trainable k i M

/-- The hidden-bias tangent coordinate is exactly the corresponding
cosine--outer-weight response synthesis. -/
theorem tangentCoordinateFeatureL2_hiddenBias_eq_outerWeightCosineFeatureSynthesis
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (i : Fin r) :
    tangentCoordinateFeatureL2 fixed trainable (.hiddenBias i) =
      outerWeightCosineFeatureSynthesis fixed trainable i trainable.outputAmplitude := by
  rw [Lp.ext_iff]
  have hterms : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ k : Fin n,
      (trainable.outputAmplitude k •
        (outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
          (outerWeightCosineFeature fixed trainable k i)) x =
        trainable.outputAmplitude k * outerWeightCosineFeature fixed trainable k i x := by
    rw [ae_all_iff]
    intro k
    change (↑(trainable.outputAmplitude k •
      (outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
        (outerWeightCosineFeature fixed trainable k i)) : ℝ → ℝ) =ᵐ[
      normalizedIntervalMeasure] fun x =>
        trainable.outputAmplitude k * outerWeightCosineFeature fixed trainable k i x
    simpa only [Pi.smul_def, smul_eq_mul] using
      (Lp.coeFn_smul (trainable.outputAmplitude k)
        ((outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
          (outerWeightCosineFeature fixed trainable k i))).trans
        ((outerWeightCosineFeature_memLpTwo fixed trainable k i).coeFn_toLp.const_smul
          (trainable.outputAmplitude k))
  filter_upwards [tangentCoordinateFeatureL2_coeFn_ae fixed trainable (.hiddenBias i),
    hterms, Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin n))
      (fun k => trainable.outputAmplitude k •
        (outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
          (outerWeightCosineFeature fixed trainable k i))] with x htangent hx hsum
  rw [htangent]
  change (∑ k, trainable.outputAmplitude k * Real.cos (outerPhase fixed trainable k x) *
      fixed.outerWeight k i) =
    (↑(∑ k, trainable.outputAmplitude k •
      (outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
        (outerWeightCosineFeature fixed trainable k i)) : ℝ → ℝ) x
  calc
    (∑ k, trainable.outputAmplitude k * Real.cos (outerPhase fixed trainable k x) *
        fixed.outerWeight k i) =
        ∑ k, trainable.outputAmplitude k * outerWeightCosineFeature fixed trainable k i x := by
      apply Finset.sum_congr rfl
      intro k _
      unfold outerWeightCosineFeature
      ring
    _ = ∑ k, (trainable.outputAmplitude k •
        (outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
          (outerWeightCosineFeature fixed trainable k i) :
          Lp ℝ 2 normalizedIntervalMeasure) x := by
      symm
      apply Finset.sum_congr rfl
      intro k _
      exact hx k
    _ = (↑(∑ k, trainable.outputAmplitude k •
        (outerWeightCosineFeature_memLpTwo fixed trainable k i).toLp
          (outerWeightCosineFeature fixed trainable k i)) : ℝ → ℝ) x := by
      exact hsum.symm

end

end MMNNTrain
