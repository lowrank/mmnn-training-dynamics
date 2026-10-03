import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineImageReferenceGoodEvent

/-!
# Failure ledger for the strong cosine-image reference event

The event is the Gaussian-chord reference event with the simultaneous five
Hilbert-image deviation removed.  Its complement therefore costs the existing
reference charge plus the dimension-free `20 / (n * epsilon^2)` image charge.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Failure of the strong cosine-image reference event is bounded by the
reference-kernel failure and the five-image sample-mean charge. -/
theorem measure_initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent_compl_le
    {n r N M : ℕ} (B A W H deviation tau : ℝ)
    {epsilon : ℝ} (hn : n ≠ 0) (hepsilon : 0 < epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
          n r N M B A W H deviation tau epsilon)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
            n r N B A W H deviation tau)ᶜ +
        ENNReal.ofReal (20 / ((n : ℝ) * epsilon ^ 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let R := initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
    n r N B A W H deviation tau
  let S := initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent n r M epsilon
  have hstrong : μ S ≤ ENNReal.ofReal (20 / ((n : ℝ) * epsilon ^ 2)) := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_initializationFrozenHiddenTaylorCosineFiveStrongImageBadEvent_le
        hn hepsilon)
  change μ ((R \ S)ᶜ) ≤ _
  rw [diff_eq, compl_inter, compl_compl]
  exact (measure_union_le _ _).trans (add_le_add le_rfl hstrong)

/-- Fully explicit calibrated failure ledger for the strong cosine-image
reference event. -/
theorem
    measure_initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent_compl_le_calibrated
    {n r N M : ℕ} (k : Fin n) (B A W H profileEpsilon deviation tau : ℝ)
    {epsilon : ℝ} (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (htau : 0 ≤ tau) (hepsilon : 0 < epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
          n r N M B A W H deviation tau epsilon)ᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
      ENNReal.ofReal
        (∑ x ∈ compactifiedChordSourceGrid N, ∑ y ∈ compactifiedChordSourceGrid N,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
            n r x y profileEpsilon deviation +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) +
      ENNReal.ofReal (20 / ((n : ℝ) * epsilon ^ 2)) := by
  have href :=
    initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent_compl_measure_le_calibrated
      k B A W H profileEpsilon deviation tau hn hr hN hB hA hW hH
        hprofileEpsilon hdeviation hdeviation_lt_reference htau
  exact
    (measure_initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent_compl_le
      B A W H deviation tau hn hepsilon).trans (add_le_add href le_rfl)

end

end MMNNTrain
