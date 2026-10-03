import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorScaledFactorialChordApproximation
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryScaledFactorialBudgetCalibration
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridRelativeBandReferenceTail

/-!
# Calibrated frozen-to-reference Gaussian chord event

The adapted determinant ledger needs a factorial event with a tunable failure
charge. This event replaces its fixed factorial threshold by the existing
`q / 8`-calibrated one, while retaining the literal reference-tail event.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Joint scaled-factorial and literal Gaussian-reference good event. -/
def initializationFrozenHiddenTaylorScaledFactorialReferenceGoodEvent
    (n r N : ℕ) (B A W H L deviation tau : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L ∩
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
      n r N deviation tau)ᶜ

/-- On the calibrated joint event, the frozen Gaussian chord kernel is
uniformly close to its deterministic reference. -/
theorem abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_of_scaledGoodEvent
    {n r N : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (M : ℕ) {deviation tau : ℝ}
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1)
    (hz : z ∈ initializationFrozenHiddenTaylorScaledFactorialReferenceGoodEvent
      n r N B A W H L deviation tau) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
        initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N tau) := by
  rcases hz with ⟨hfactorial, htail⟩
  apply abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_uniform_of_scaledFactorial
    B A W H hL hcenter hfactorial M hsmall
  exact abs_hiddenGaussianChordKernel_sub_reference_le_of_not_mem_tail z htail

/-- Relative-band control of the calibrated event has no fixed all-order
factorial charge: its factorial contribution is the chosen `q / 8`. -/
theorem measure_scaledFactorialReferenceGoodEvent_compl_le_relativeBand
    {n r N : ℕ} (k : Fin n) (B A W H delta eta tau : ℝ) {q : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (hq : 0 < q) (hq_le_one : q ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenHiddenTaylorScaledFactorialReferenceGoodEvent
        n r N B A W H (factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta) tau)ᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + q / 8) +
        ENNReal.ofReal
          (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r delta eta +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let L := factorialCauchyAllOrderCalibrationAmplitude r (q / 8)
  let deviation :=
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
      n delta eta
  let F := initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L
  let C := initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
    n r N deviation tau
  have hfull : μ Fᶜ ≤ ENNReal.ofReal
      (fullEntryGaussianFailureBudget n r B A W H + q / 8) := by
    simpa only [μ, F, L] using
      initialization_fullEntryScaledFactorialCauchyHiddenGoodEvent_compl_measure_le_eighthBudget
        n r B A W H hn hr hq hq_le_one hB hA hW hH
  have hrelative : μ C ≤ ENNReal.ofReal
      (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
    have hreal : μ.real C ≤
        ((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n r delta eta +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
      simpa only [μ, C, deviation] using
        (relativeBandReferenceTail_compactified_measureReal_le_of_profileRadiusEnvelope
          k hn (Nat.pos_of_ne_zero hr) hN delta eta tau
            hdelta hdelta_lt_one hdelta_rank heta htau)
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  change μ (F ∩ Cᶜ)ᶜ ≤ _
  rw [compl_inter, compl_compl]
  exact (measure_union_le _ _).trans (add_le_add hfull hrelative)

/-- Calibrated reference event with the five Hilbert-image deviations removed. -/
def initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
    (n r N M : ℕ) (B A W H L deviation tau epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationFrozenHiddenTaylorScaledFactorialReferenceGoodEvent
      n r N B A W H L deviation tau \
    initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent n r M epsilon

/-- A calibrated factorial event gives the strong empirical cosine-image
comparison used by the adapted Gram argument. -/
theorem norm_frozenHiddenTaylorCosineFiveImage_sub_reference_le_of_scaledGoodEvent
    {n r N : ℕ} (hn : n ≠ 0) (B A W H : ℝ)
    {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (M : ℕ) (epsilon : ℝ) {deviation tau : ℝ}
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1)
    (hgood : z ∈ initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
      n r N M B A W H L deviation tau epsilon)
    (i : Fin 5) :
    ‖frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i) -
        initializationGaussianChordReferenceKernelFiveTestActionL2 n r i‖ ≤
      epsilon + 2 *
        (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N tau)) := by
  rcases hgood with ⟨hreference, hstrong⟩
  let e := outerFeatureMatrixEnvironmentTuple n r z
  let avg : Lp ℝ 2 normalizedIntervalMeasure :=
    (n : ℝ)⁻¹ • ∑ k,
      outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage M e k
        (trigonometricFiveTestL2 i)
  let E : ℝ := initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L +
    (deviation +
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess n r N tau)
  have happrox : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M e x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ E :=
    abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_of_scaledGoodEvent
      B A W H hL hcenter M hsmall hreference
  have hE : 0 ≤ E :=
    (abs_nonneg _).trans (happrox 0 (by norm_num) 0 (by norm_num))
  have hemp :
      ‖frozenHiddenTaylorConditionalCosineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i) - avg‖ ≤
        epsilon := by
    have hnot := hstrong
    simp only [initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent,
      Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    exact (hnot i).le
  have hpop :
      ‖avg - initializationGaussianChordReferenceKernelFiveTestActionL2 n r i‖ ≤
        2 * E :=
    norm_average_outerFeatureMatrixFiberFrozenHiddenTaylorCosinePopulationImage_fiveTest_sub_reference_le_of_uniform
      hn M e i hE happrox
  calc
    ‖frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i) -
        initializationGaussianChordReferenceKernelFiveTestActionL2 n r i‖ =
      ‖(frozenHiddenTaylorConditionalCosineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i) - avg) +
        (avg - initializationGaussianChordReferenceKernelFiveTestActionL2 n r i)‖ := by
      congr 1
      abel
    _ ≤ ‖frozenHiddenTaylorConditionalCosineCovariance n r M
            (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i) - avg‖ +
          ‖avg - initializationGaussianChordReferenceKernelFiveTestActionL2 n r i‖ :=
      norm_add_le _ _
    _ ≤ epsilon + 2 * E := add_le_add hemp hpop
    _ = _ := rfl

/-- The strong cosine-image event adds only its dimension-free sample-mean
charge to the calibrated reference ledger. -/
theorem measure_scaledFactorialCosineImageGoodEvent_compl_le_relativeBand
    {n r N M : ℕ} (k : Fin n) (B A W H delta eta tau epsilon : ℝ) {q : ℝ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (hq : 0 < q) (hq_le_one : q ≤ 1)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta)
    (heta : 0 ≤ eta) (htau : 0 ≤ tau) (hepsilon : 0 < epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenHiddenTaylorScaledFactorialCosineImageGoodEvent
        n r N M B A W H (factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta) tau epsilon)ᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H + q / 8) +
        ENNReal.ofReal
          (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n r delta eta +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
        ENNReal.ofReal (20 / ((n : ℝ) * epsilon ^ 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let R := initializationFrozenHiddenTaylorScaledFactorialReferenceGoodEvent
    n r N B A W H (factorialCauchyAllOrderCalibrationAmplitude r (q / 8))
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta) tau
  let S := initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent n r M epsilon
  have hstrong : μ S ≤ ENNReal.ofReal (20 / ((n : ℝ) * epsilon ^ 2)) := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent_le
        hn hepsilon)
  change μ (R \ S)ᶜ ≤ _
  rw [sdiff_eq, compl_inter, compl_compl]
  exact (measure_union_le _ _).trans
    (add_le_add
      (measure_scaledFactorialReferenceGoodEvent_compl_le_relativeBand
        k B A W H delta eta tau hn hr hN hq hq_le_one
          hB hA hW hH hdelta hdelta_lt_one hdelta_rank heta htau)
      hstrong)

end

end MMNNTrain
