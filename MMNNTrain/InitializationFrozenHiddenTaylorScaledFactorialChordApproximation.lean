import MMNNTrain.InitializationFullEntryScaledFactorialHiddenUniformTail
import MMNNTrain.InitializationFrozenHiddenTaylorFiberGaussianChordActualComparison

/-!
# Frozen hidden chords on the budget-scaled factorial event

The old adapted-determinant comparison used a fixed all-order factorial
event whose failure charge does not vanish on the manuscript schedule.
The calibrated scaled event is already available. Its Taylor remainder is
the old geometric remainder multiplied by its explicit amplitude `L`.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The geometric frozen-hidden remainder under an all-order factorial
threshold enlarged by the calibration amplitude. -/
def initializationFrozenHiddenTaylorScaledUniformRemainder
    (n M : ℕ) (H L : ℝ) : ℝ :=
  L * initializationFrozenHiddenTaylorUniformRemainder n M H

/-- On the scaled factorial good event, each literal hidden coordinate is
approximated by its canonical frozen Taylor polynomial. -/
theorem abs_frozenHiddenTaylorPolynomial_sub_hiddenCoordinate_le_of_scaledFactorial
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (i : Fin r) (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
        (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x| ≤
      initializationFrozenHiddenTaylorScaledUniformRemainder n M H L := by
  rw [outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial_apply_eq_candidate]
  have htail :=
    initializationFullEntryScaledFactorialCauchyHiddenGoodEvent_hiddenCoordinate_abs_sub_sourceTaylorPolynomial_le_uniform
      B A W H hL hcenter hz i M hx
  rw [abs_sub_comm]
  convert htail using 1
  · ring_nf
  · unfold initializationFrozenHiddenTaylorScaledUniformRemainder
      initializationFrozenHiddenTaylorUniformRemainder
    ring

/-- The same scaled remainder controls the difference between the frozen
hidden chord and the actual hidden chord at every source endpoint pair. -/
theorem abs_frozenHiddenTaylorChord_sub_hiddenCoordinateChord_le_of_scaledFactorial
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (i : Fin r) (M : ℕ) {x y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |(outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
          (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
        outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
          (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2)) -
      (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y)| ≤
      2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L := by
  let a := outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
    (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2)
  let b := outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
    (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2)
  let c := hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x
  let d := hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y
  have hxerror : |a - c| ≤ initializationFrozenHiddenTaylorScaledUniformRemainder n M H L :=
    abs_frozenHiddenTaylorPolynomial_sub_hiddenCoordinate_le_of_scaledFactorial
      B A W H hL hcenter hz i M hx
  have hyerror : |b - d| ≤ initializationFrozenHiddenTaylorScaledUniformRemainder n M H L :=
    abs_frozenHiddenTaylorPolynomial_sub_hiddenCoordinate_le_of_scaledFactorial
      B A W H hL hcenter hz i M hy
  change |(a - b) - (c - d)| ≤ _
  calc
    |(a - b) - (c - d)| = |(a - c) - (b - d)| := by ring_nf
    _ ≤ |a - c| + |b - d| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (a - c) 0 (b - d)
    _ ≤ initializationFrozenHiddenTaylorScaledUniformRemainder n M H L +
          initializationFrozenHiddenTaylorScaledUniformRemainder n M H L :=
      add_le_add hxerror hyerror
    _ = _ := by ring

/-- The scaled factorial chord error also controls the quadratic chord energy. -/
theorem abs_frozenHiddenTaylorChordEnergy_sub_hiddenChordEnergy_le_of_scaledFactorial
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) {x y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |(∑ i,
        (outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
            (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
          outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
            (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2)) ^ 2) -
      ∑ i,
        (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
          hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y) ^ 2| ≤
      (r : ℝ) * (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L) *
        (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L +
          2 * ((n : ℝ) * H * |x - y|)) := by
  have hH : 0 ≤ H := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    nlinarith
  have hdelta :
      0 ≤ 2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L := by
    unfold initializationFrozenHiddenTaylorScaledUniformRemainder
      initializationFrozenHiddenTaylorUniformRemainder
    positivity
  have hbound : 0 ≤ (n : ℝ) * H * |x - y| := by positivity
  apply abs_sum_sq_sub_le_of_abs_sub_le_and_abs_le
    (fun i ↦ outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
      (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
      outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
        (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2))
    (fun i ↦ hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y)
    hdelta hbound
  · intro i
    exact abs_frozenHiddenTaylorChord_sub_hiddenCoordinateChord_le_of_scaledFactorial
      B A W H hL hcenter hz i M hx hy
  · intro i
    exact fullEntryEvent_abs_decoded_hiddenCoordinate_sub_le B A W H hH z hz.1 i x y

end

end MMNNTrain
