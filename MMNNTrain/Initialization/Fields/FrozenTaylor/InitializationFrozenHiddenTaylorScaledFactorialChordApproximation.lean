import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryScaledFactorialHiddenUniformTail
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordActualComparison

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

/-- The source-square Gaussian chord error induced by the calibrated
factorial remainder. -/
def initializationFrozenHiddenTaylorScaledGaussianChordUniformError
    (n r M : ℕ) (H L : ℝ) : ℝ :=
  (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
    (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L) *
      (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L +
        4 * (n : ℝ) * H)

/-- At fixed width, rank, envelope, and calibration amplitude, the scaled
Gaussian chord error vanishes as the frozen Taylor degree grows. -/
theorem tendsto_scaledGaussianChordUniformError_atTop
    (n r : ℕ) (H L : ℝ) :
    Filter.Tendsto
      (fun M : ℕ ↦ initializationFrozenHiddenTaylorScaledGaussianChordUniformError
        n r M H L) Filter.atTop (nhds 0) := by
  have hhalf : Filter.Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) ^ M)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hrem : Filter.Tendsto
      (fun M : ℕ ↦ initializationFrozenHiddenTaylorScaledUniformRemainder n M H L)
      Filter.atTop (nhds 0) := by
    have heq :
        (fun M : ℕ ↦ initializationFrozenHiddenTaylorScaledUniformRemainder n M H L) =
          fun M ↦ (L * (((n : ℝ) + 1) * H)) * (1 / 2 : ℝ) ^ M := by
      funext M
      unfold initializationFrozenHiddenTaylorScaledUniformRemainder
        initializationFrozenHiddenTaylorUniformRemainder
      rw [pow_succ]
      ring
    rw [heq]
    simpa only [mul_zero] using hhalf.const_mul (L * (((n : ℝ) + 1) * H))
  let R : ℕ → ℝ := fun M ↦ initializationFrozenHiddenTaylorScaledUniformRemainder n M H L
  have htwice : Filter.Tendsto (fun M : ℕ ↦ 2 * R M)
      Filter.atTop (nhds 0) := by
    simpa only [R, mul_zero] using hrem.const_mul (2 : ℝ)
  have hsum : Filter.Tendsto (fun M : ℕ ↦ 2 * R M + 4 * (n : ℝ) * H)
      Filter.atTop (nhds (4 * (n : ℝ) * H)) := by
    simpa only [zero_add] using htwice.add tendsto_const_nhds
  have hproduct : Filter.Tendsto
      (fun M : ℕ ↦ (2 * R M) * (2 * R M + 4 * (n : ℝ) * H))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using htwice.mul hsum
  let K : ℝ := (outerWeightVariance r : ℝ) / 2 * (r : ℝ)
  have hscaled : Filter.Tendsto
      (fun M : ℕ ↦ K * ((2 * R M) * (2 * R M + 4 * (n : ℝ) * H)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hproduct.const_mul K
  convert hscaled using 1
  funext M
  unfold initializationFrozenHiddenTaylorScaledGaussianChordUniformError
  dsimp only [K, R]
  ring

/-- A degree exists for every positive scaled kernel-error budget, and it
can simultaneously enter the unit regime of the exponential comparison. -/
theorem exists_scaledGaussianChordUniformError_lt_and_le_one
    (n r : ℕ) (H L : ℝ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ M : ℕ,
      initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L <
        epsilon ∧
      initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L ≤ 1 := by
  have h := (tendsto_scaledGaussianChordUniformError_atTop n r H L).eventually
    (Iio_mem_nhds (lt_min hepsilon (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨M, hM⟩ := h.exists
  exact ⟨M, hM.trans_le (min_le_left _ _), hM.le.trans (min_le_right _ _)⟩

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

/-- Pointwise comparison of the frozen and actual Gaussian chord kernels
under the budget-scaled factorial event. -/
theorem abs_frozenHiddenTaylorGaussianChordKernel_sub_actual_le_of_scaledFactorial
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) {x y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hsmall : (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
      (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L) *
        (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L +
          2 * ((n : ℝ) * H * |x - y|)) ≤ 1) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
      outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y| ≤
      (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
        (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L) *
          (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L +
            2 * ((n : ℝ) * H * |x - y|)) := by
  let P : Fin r → ℝ := fun i ↦
    outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
      (outerFeatureMatrixEnvironmentTuple n r z) i ((x + 1) / 2) -
      outerFeatureMatrixFiberFrozenHiddenTaylorPolynomial M
        (outerFeatureMatrixEnvironmentTuple n r z) i ((y + 1) / 2)
  let Q : Fin r → ℝ :=
    outerFeatureMatrixFiberHiddenCoordinateChord
      (outerFeatureMatrixEnvironmentTuple n r z) x y
  let G : ℝ := (r : ℝ) *
    (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L) *
      (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L +
        2 * ((n : ℝ) * H * |x - y|))
  let sigma : ℝ := outerWeightVariance r
  have henergy : |(∑ i, (P i) ^ 2) - ∑ i, (Q i) ^ 2| ≤ G := by
    dsimp only [P, Q, G]
    rw [outerFeatureMatrixFiberHiddenCoordinateChord_apply_environment]
    exact abs_frozenHiddenTaylorChordEnergy_sub_hiddenChordEnergy_le_of_scaledFactorial
      B A W H hL hcenter hz M hx hy
  have hkernel := abs_half_exp_neg_quadratic_sub_le sigma P Q
    (by dsimp only [sigma]; positivity) henergy
    (by simpa only [sigma, G, mul_assoc] using hsmall)
  convert hkernel using 1
  · congr 1
    unfold outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel
      outerFeatureMatrixFiberGaussianChordKernel
    simp only [P, Q, sigma]
    congr 1 <;> congr 1 <;> congr 1 <;> congr 1
    · rw [← Finset.sum_div]
      ring
    · rw [← Finset.sum_div]
      ring
  · ring

/-- Uniform frozen-to-actual Gaussian kernel comparison on the source square. -/
theorem abs_frozenHiddenTaylorGaussianChordKernel_sub_actual_le_uniform_of_scaledFactorial
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ)
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y| ≤
        initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L := by
  intro x hx y hy
  have hH : 0 ≤ H := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    nlinarith
  have hxy : |x - y| ≤ 2 := by
    rw [abs_le]
    constructor
    · linarith [hx.1, hy.2]
    · linarith [hx.2, hy.1]
  have hrem : 0 ≤ initializationFrozenHiddenTaylorScaledUniformRemainder n M H L := by
    unfold initializationFrozenHiddenTaylorScaledUniformRemainder
      initializationFrozenHiddenTaylorUniformRemainder
    positivity
  have hinside :
      2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L +
          2 * ((n : ℝ) * H * |x - y|) ≤
        2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L +
          4 * (n : ℝ) * H := by
    have hprod : (n : ℝ) * H * |x - y| ≤ (n : ℝ) * H * 2 :=
      mul_le_mul_of_nonneg_left hxy (by positivity)
    nlinarith
  have hcoef : 0 ≤ (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
      (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L) := by
    rw [outerWeightVariance_coe]
    positivity
  have hpoint_bound :
      (outerWeightVariance r : ℝ) / 2 * (r : ℝ) *
        (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L) *
          (2 * initializationFrozenHiddenTaylorScaledUniformRemainder n M H L +
            2 * ((n : ℝ) * H * |x - y|)) ≤
        initializationFrozenHiddenTaylorScaledGaussianChordUniformError
          n r M H L := by
    unfold initializationFrozenHiddenTaylorScaledGaussianChordUniformError
    exact mul_le_mul_of_nonneg_left hinside hcoef
  exact (abs_frozenHiddenTaylorGaussianChordKernel_sub_actual_le_of_scaledFactorial
    B A W H hL hcenter hz M hx hy (hpoint_bound.trans hsmall)).trans hpoint_bound

/-- A literal-to-reference comparison completes the scaled-factorial
frozen-to-reference kernel estimate. -/
theorem abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_uniform_of_scaledFactorial
    {n r : ℕ} (B A W H : ℝ) {L : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) {epsilon : ℝ}
    (hsmall : initializationFrozenHiddenTaylorScaledGaussianChordUniformError
      n r M H L ≤ 1)
    (hreference : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤ epsilon) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
        initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
          epsilon := by
  intro x hx y hy
  calc
    |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
        |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
            (outerFeatureMatrixEnvironmentTuple n r z) x y -
          outerFeatureMatrixFiberGaussianChordKernel
            (outerFeatureMatrixEnvironmentTuple n r z) x y| +
          |outerFeatureMatrixFiberGaussianChordKernel
            (outerFeatureMatrixEnvironmentTuple n r z) x y -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| :=
      abs_sub_le _ _ _
    _ ≤ initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
          epsilon := add_le_add
            (abs_frozenHiddenTaylorGaussianChordKernel_sub_actual_le_uniform_of_scaledFactorial
              B A W H hL hcenter hz M hsmall x hx y hy)
            (hreference x hx y hy)

end

end MMNNTrain
