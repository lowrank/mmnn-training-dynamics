import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenCircleEnvelope
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterCauchyH10Tail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterEnvelope
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent

/-!
A direct full-entry complex-circle bound for initialized outer features.

The radius-two source circles give an actual geometric Cauchy tail.  Its
amplitude is intentionally coarse: this module establishes the analytic tail,
not the later degree/rate calibration.
-/

namespace MMNNTrain

open Metric Set MeasureTheory

noncomputable section

/-- A full-entry radius-seven complex hidden-coordinate envelope.  The radius
seven is the elementary image bound for a source circle of radius two under
`z ↦ 2z - 1`. -/
def entryComplexHiddenRadiusSevenEnvelope (n : ℕ) (H : ℝ) : ℝ :=
  H + (n : ℝ) * H * Real.exp 7

/-- The resulting full-entry source-circle envelope for an outer sine
feature. -/
def entryComplexOuterFeatureRadiusTwoEnvelope (n r : ℕ) (W H : ℝ) : ℝ :=
  Real.exp (Real.pi + (r : ℝ) * W *
    entryComplexHiddenRadiusSevenEnvelope n H)

private theorem fullEntryEvent_hiddenWeight_abs_sum_le
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (i : Fin r) :
    ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ≤ (n : ℝ) * H := by
  have hweight := fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz
  calc
    ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ≤ ∑ _j : Fin n, H := by
      apply Finset.sum_le_sum
      intro j _
      exact le_of_lt (hweight.2.2 i j)
    _ = (n : ℝ) * H := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]

private theorem norm_sourceCircle_image_le_seven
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

/-- Every radius-two source circle has an explicit full-entry complex outer
phase bound. -/
theorem fullEntryEvent_sourceTaylorRescaledComplexOuterPhase_circle_bound
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (ζ : ℂ) (hζ : ζ ∈ sphere (y : ℂ) 2) :
    ‖sourceTaylorRescaledComplexOuterPhase
      (decodeInitialization z).1 (decodeInitialization z).2 k ζ‖ ≤
      Real.pi + (r : ℝ) * W * entryComplexHiddenRadiusSevenEnvelope n H := by
  let fixed := (decodeInitialization z).1
  let trainable := (decodeInitialization z).2
  let D : ℝ := entryComplexHiddenRadiusSevenEnvelope n H
  have hfixed := fullEntryEvent_decoded_fixed_mem_compactUniformFixedBlock
    B A W H z hz
  have hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1 := by
    intro j
    exact abs_le.mpr (hfixed.1 j)
  have hhiddenBias : ∀ i, |trainable.hiddenBias i| ≤ H := by
    intro i
    exact le_of_lt
      ((fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz).2.1 i)
  have hhidden : ∀ w : ℂ, ‖w‖ ≤ 7 → ∀ i,
      ‖complexHiddenCoordinate fixed trainable i w‖ ≤ D := by
    intro w hw i
    calc
      ‖complexHiddenCoordinate fixed trainable i w‖ ≤
          |trainable.hiddenBias i| +
            (∑ j, |trainable.hiddenWeight i j|) * Real.exp (1 * 7) :=
        norm_complexHiddenCoordinate_le_of_norm_le fixed trainable i
          (show 0 ≤ (1 : ℝ) by norm_num) w hw hfrequency
      _ ≤ H + ((n : ℝ) * H) * Real.exp 7 := by
        rw [one_mul]
        exact add_le_add (hhiddenBias i)
          (mul_le_mul_of_nonneg_right
            (fullEntryEvent_hiddenWeight_abs_sum_le B A W H hz i)
            (le_of_lt (Real.exp_pos _)))
      _ = D := by rfl
  have hD : 0 ≤ D := by
    dsimp only [D, entryComplexHiddenRadiusSevenEnvelope]
    positivity
  have houterBias : |fixed.outerBias k| ≤ Real.pi := by
    exact abs_le.mpr (hfixed.2.2 k)
  have houter : (∑ i, |fixed.outerWeight k i|) ≤ (r : ℝ) * W := by
    calc
      ∑ i, |fixed.outerWeight k i| ≤ ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  unfold sourceTaylorRescaledComplexOuterPhase
  exact norm_complexOuterPhase_le_of_norm_le fixed trainable k hD hhidden
    houterBias houter (2 * ζ - 1) (norm_sourceCircle_image_le_seven hy hζ)

/-- Every radius-two source circle is bounded on full entry by the explicit
outer Cauchy envelope. -/
theorem fullEntryEvent_sourceTaylorRescaledComplexOuterFeature_circle_bound
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
    (ζ : ℂ) (hζ : ζ ∈ sphere (y : ℂ) 2) :
    ‖sourceTaylorRescaledComplexOuterFeature
      (decodeInitialization z).1 (decodeInitialization z).2 k ζ‖ ≤
      entryComplexOuterFeatureRadiusTwoEnvelope n r W H := by
  unfold sourceTaylorRescaledComplexOuterFeature complexOuterFeature
  calc
    ‖Complex.sin (complexOuterPhase (decodeInitialization z).1
        (decodeInitialization z).2 k (2 * ζ - 1))‖ ≤
        Real.exp ‖complexOuterPhase (decodeInitialization z).1
          (decodeInitialization z).2 k (2 * ζ - 1)‖ :=
      norm_complex_sin_le_exp_norm _
    _ ≤ Real.exp (Real.pi + (r : ℝ) * W *
        entryComplexHiddenRadiusSevenEnvelope n H) := by
      gcongr
      simpa only [sourceTaylorRescaledComplexOuterPhase] using
        (fullEntryEvent_sourceTaylorRescaledComplexOuterPhase_circle_bound
          B A W H hH hz k y hy ζ hζ)
    _ = entryComplexOuterFeatureRadiusTwoEnvelope n r W H := by rfl

/-- The preceding actual source-circle estimate gives the full-entry outer
Taylor `H^10` tail with geometric factor `1/2`.  The amplitude remains the
explicit coarse finite-entry envelope. -/
theorem fullEntryEvent_normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_of_complex
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H) (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    normalizedIntervalH10Norm
      (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k -
        sourcePolynomialTest (sourceTaylorPolynomial
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) M))
      ((contDiff_of_contDiff_sourceTaylorRescaled
        (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) 10
        ((contDiff_sourceTaylorRescaled_outerFeature (M + 1)
          (decodeInitialization z).1 (decodeInitialization z).2 k).of_le
          (by exact_mod_cast hM.trans (Nat.le_succ _)))).sub
        (contDiff_sourcePolynomialTest (sourceTaylorPolynomial
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k) M) 10)) ≤
      √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M
        (entryComplexOuterFeatureRadiusTwoEnvelope n r W H) (2 : ℝ)⁻¹ m ^ 2) := by
  exact normalizedIntervalH10Norm_sub_outerFeature_sourceTaylorPolynomial_le_of_complex
    (decodeInitialization z).1 (decodeInitialization z).2 k M hM
    (A := entryComplexOuterFeatureRadiusTwoEnvelope n r W H) (R := 2)
    (by norm_num) fun y hy ζ hζ =>
      fullEntryEvent_sourceTaylorRescaledComplexOuterFeature_circle_bound
        B A W H hH hz k y hy ζ hζ

end

end MMNNTrain
