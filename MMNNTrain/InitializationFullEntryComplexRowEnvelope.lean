import MMNNTrain.InitializationFullEntryComplexOuterCauchyTail

/-!
Row-wise full-entry complex-circle envelopes.  Unlike the coarse global
envelope, the hidden contribution retains each actual hidden-row `ℓ¹` norm
and the outer phase retains its actual weighted row sum.  No Taylor-degree,
probability, covariance, or dynamics estimate is asserted.
-/

namespace MMNNTrain

open Metric Set

noncomputable section

/-- The full-entry radius-seven envelope for one hidden row, retaining the
actual hidden-weight row sum rather than replacing it by `n * H`. -/
def entryComplexHiddenRowRadiusSevenEnvelope {n r : ℕ} (H : ℝ)
    (trainable : TrainableParameters n r) (i : Fin r) : ℝ :=
  H + (∑ j, |trainable.hiddenWeight i j|) * Real.exp 7

/-- The corresponding row-wise radius-two outer-phase envelope. -/
def entryComplexOuterPhaseRowRadiusTwoEnvelope {n r : ℕ} (H : ℝ)
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) : ℝ :=
  |fixed.outerBias k| + ∑ i, |fixed.outerWeight k i| *
    entryComplexHiddenRowRadiusSevenEnvelope H trainable i

/-- The associated row-wise outer-feature circle amplitude. -/
def entryComplexOuterFeatureRowRadiusTwoEnvelope {n r : ℕ} (H : ℝ)
    (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) : ℝ :=
  Real.exp (entryComplexOuterPhaseRowRadiusTwoEnvelope H fixed trainable k)

/-- Heterogeneous hidden-coordinate bounds propagate through an outer phase
with the literal weighted outer row sum. -/
theorem norm_complexOuterPhase_le_of_hidden_row_norm_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (z : ℂ) (D : Fin r → ℝ)
    (hhidden : ∀ i, ‖complexHiddenCoordinate fixed trainable i z‖ ≤ D i) :
    ‖complexOuterPhase fixed trainable k z‖ ≤
      |fixed.outerBias k| + ∑ i, |fixed.outerWeight k i| * D i := by
  unfold complexOuterPhase
  calc
    ‖(fixed.outerBias k : ℂ) + ∑ i,
        (fixed.outerWeight k i : ℂ) * complexHiddenCoordinate fixed trainable i z‖ ≤
        ‖(fixed.outerBias k : ℂ)‖ + ‖∑ i,
          (fixed.outerWeight k i : ℂ) * complexHiddenCoordinate fixed trainable i z‖ :=
      norm_add_le _ _
    _ ≤ ‖(fixed.outerBias k : ℂ)‖ + ∑ i,
          ‖(fixed.outerWeight k i : ℂ) * complexHiddenCoordinate fixed trainable i z‖ := by
      gcongr
      exact norm_sum_le _ _
    _ = |fixed.outerBias k| + ∑ i,
          |fixed.outerWeight k i| * ‖complexHiddenCoordinate fixed trainable i z‖ := by
      simp_rw [norm_mul]
      simp
    _ ≤ |fixed.outerBias k| + ∑ i, |fixed.outerWeight k i| * D i := by
      gcongr with i
      exact hhidden i

/-- Full entry bounds each complex hidden coordinate by its actual hidden-row
`ℓ¹` envelope on the radius-seven disk. -/
theorem fullEntryEvent_norm_complexHiddenCoordinate_le_rowRadiusSeven
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (i : Fin r) (w : ℂ)
    (hw : ‖w‖ ≤ 7) :
    ‖complexHiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i w‖ ≤
      entryComplexHiddenRowRadiusSevenEnvelope H (decodeInitialization z).2 i := by
  let fixed := (decodeInitialization z).1
  let trainable := (decodeInitialization z).2
  have hfixed := fullEntryEvent_decoded_fixed_mem_compactUniformFixedBlock
    B A W H z hz
  have hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1 := by
    intro j
    exact abs_le.mpr (hfixed.1 j)
  have hbias : |trainable.hiddenBias i| ≤ H := by
    exact le_of_lt
      ((fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz).2.1 i)
  calc
    ‖complexHiddenCoordinate fixed trainable i w‖ ≤
        |trainable.hiddenBias i| +
          (∑ j, |trainable.hiddenWeight i j|) * Real.exp (1 * 7) :=
      norm_complexHiddenCoordinate_le_of_norm_le fixed trainable i
        (show 0 ≤ (1 : ℝ) by norm_num) w hw hfrequency
    _ ≤ H + (∑ j, |trainable.hiddenWeight i j|) * Real.exp 7 := by
      rw [one_mul]
      exact add_le_add hbias le_rfl
    _ = entryComplexHiddenRowRadiusSevenEnvelope H trainable i := by rfl

/-- A source radius-two circle is carried to the radius-seven disk by the
rescaling `z ↦ 2z - 1`. -/
theorem norm_sourceTaylorRescaled_circle_image_le_seven
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ sphere (y : ℂ) 2) : ‖2 * z - 1‖ ≤ 7 := by
  have hdist : ‖z - (y : ℂ)‖ = 2 := by
    simpa only [mem_sphere, dist_eq_norm] using hz
  have hy_norm : ‖(y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  have hz_norm : ‖z‖ ≤ 3 := by
    calc
      ‖z‖ = ‖(z - (y : ℂ)) + y‖ := by
        congr 1
        ring
      _ ≤ ‖z - (y : ℂ)‖ + ‖(y : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 + 1 := add_le_add (le_of_eq hdist) hy_norm
      _ = 3 := by norm_num
  calc
    ‖2 * z - 1‖ ≤ ‖2 * z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 * ‖z‖ + 1 := by norm_num [norm_mul]
    _ ≤ 2 * 3 + 1 := by gcongr
    _ = 7 := by norm_num

/-- The row-wise hidden envelope holds on every radius-two source circle. -/
theorem fullEntryEvent_sourceTaylorRescaledComplexHiddenCoordinate_circle_bound_row
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (i : Fin r)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (ζ : ℂ) (hζ : ζ ∈ sphere (y : ℂ) 2) :
    ‖sourceTaylorRescaledComplexHiddenCoordinate
      (decodeInitialization z).1 (decodeInitialization z).2 i ζ‖ ≤
      entryComplexHiddenRowRadiusSevenEnvelope H (decodeInitialization z).2 i := by
  unfold sourceTaylorRescaledComplexHiddenCoordinate
  exact fullEntryEvent_norm_complexHiddenCoordinate_le_rowRadiusSeven
    B A W H hz i (2 * ζ - 1)
      (norm_sourceTaylorRescaled_circle_image_le_seven hy hζ)

/-- The full-entry outer phase on a source circle is bounded by the literal
outer-row-weighted sum of the actual hidden-row envelopes. -/
theorem fullEntryEvent_sourceTaylorRescaledComplexOuterPhase_circle_bound_row
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (ζ : ℂ) (hζ : ζ ∈ sphere (y : ℂ) 2) :
    ‖sourceTaylorRescaledComplexOuterPhase
      (decodeInitialization z).1 (decodeInitialization z).2 k ζ‖ ≤
      entryComplexOuterPhaseRowRadiusTwoEnvelope H
        (decodeInitialization z).1 (decodeInitialization z).2 k := by
  unfold sourceTaylorRescaledComplexOuterPhase
  exact norm_complexOuterPhase_le_of_hidden_row_norm_le
    (decodeInitialization z).1 (decodeInitialization z).2 k (2 * ζ - 1)
    (entryComplexHiddenRowRadiusSevenEnvelope H (decodeInitialization z).2)
    (fun i => fullEntryEvent_norm_complexHiddenCoordinate_le_rowRadiusSeven
      B A W H hz i (2 * ζ - 1)
        (norm_sourceTaylorRescaled_circle_image_le_seven hy hζ))

/-- The outer sine on a source circle has the exponential of the row-wise
outer-phase envelope. -/
theorem fullEntryEvent_sourceTaylorRescaledComplexOuterFeature_circle_bound_row
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (ζ : ℂ) (hζ : ζ ∈ sphere (y : ℂ) 2) :
    ‖sourceTaylorRescaledComplexOuterFeature
      (decodeInitialization z).1 (decodeInitialization z).2 k ζ‖ ≤
      entryComplexOuterFeatureRowRadiusTwoEnvelope H
        (decodeInitialization z).1 (decodeInitialization z).2 k := by
  unfold sourceTaylorRescaledComplexOuterFeature complexOuterFeature
  calc
    ‖Complex.sin (complexOuterPhase (decodeInitialization z).1
        (decodeInitialization z).2 k (2 * ζ - 1))‖ ≤
        Real.exp ‖complexOuterPhase (decodeInitialization z).1
          (decodeInitialization z).2 k (2 * ζ - 1)‖ :=
      norm_complex_sin_le_exp_norm _
    _ ≤ Real.exp (entryComplexOuterPhaseRowRadiusTwoEnvelope H
        (decodeInitialization z).1 (decodeInitialization z).2 k) := by
      gcongr
      exact fullEntryEvent_sourceTaylorRescaledComplexOuterPhase_circle_bound_row
        B A W H hz k y hy ζ hζ
    _ = entryComplexOuterFeatureRowRadiusTwoEnvelope H
        (decodeInitialization z).1 (decodeInitialization z).2 k := by rfl

end

end MMNNTrain
