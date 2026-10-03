import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCosineKernelAdaptedGram

/-!
# Almost-everywhere congruence for kernel-adapted sections

The normalized source law only sees the source interval.  This file records
that changing a continuous section away from that interval does not change
the sine-section columns, the adapted analysis matrix, or its Gram.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Almost-everywhere equal continuous sections give the same frozen sine
section in normalized source `L²`. -/
theorem frozenHiddenTaylorConditionalSineSectionL2_eq_of_ae_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w)
    (hvw : v =ᵐ[normalizedIntervalMeasure] w) (k : Fin n) :
    frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k =
      frozenHiddenTaylorConditionalSineSectionL2 n r M e w hw k := by
  apply Lp.ext
  filter_upwards
    [frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e v hv k,
      frozenHiddenTaylorConditionalSineSectionL2_coeFn_ae n r M e w hw k,
      hvw] with x hvx hwx hx
  rw [hvx, hwx]
  unfold frozenHiddenTaylorConditionalSineSection
  rw [hx]

/-- The kernel-adapted analysis matrix depends only on the normalized-source
almost-everywhere class of its continuous section. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_eq_of_ae_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w)
    (hvw : v =ᵐ[normalizedIntervalMeasure] w)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
        (n := n) (r := r) (M := M) e v hv phi =
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
        (n := n) (r := r) (M := M) e w hw phi := by
  ext i k
  unfold frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
  rw [frozenHiddenTaylorConditionalSineSectionL2_eq_of_ae_eq e v w hv hw hvw k]

/-- The kernel-adapted Gram depends only on the normalized-source
almost-everywhere class of its continuous section. -/
theorem frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_eq_of_ae_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w)
    (hvw : v =ᵐ[normalizedIntervalMeasure] w)
    (phi : Fin 5 → Lp ℝ 2 normalizedIntervalMeasure) :
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e v hv phi =
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e w hw phi := by
  unfold frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix_eq_of_ae_eq
    e v w hv hw hvw phi]

end

end MMNNTrain
