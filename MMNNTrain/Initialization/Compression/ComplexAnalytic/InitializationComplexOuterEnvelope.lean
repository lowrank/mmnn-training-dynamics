import MMNNTrain.Model.MathematicalAdapters.ComplexSineEnvelope
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterResponseExtension

/-!
Pointwise deterministic complex envelopes for the initialized outer layer.

These lemmas deliberately start from a uniform bound on the complex hidden
coordinates on one disk.  They propagate that hypothesis through the outer
affine phase, outer sine, and one cosine--outer-weight response column.  No
probability statement or disk-supremum assertion is made here.
-/

namespace MMNNTrain

open scoped BigOperators

noncomputable section

/-- Complex cosine has the same imaginary-direction envelope as complex sine. -/
theorem norm_complex_cos_le_exp_abs_im (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [← Complex.sin_add_pi_div_two z]
  simpa using
    (norm_complex_sin_le_exp_abs_im (z + (Real.pi / 2 : ℂ)))

/-- A uniform hidden-coordinate bound propagates through one complex outer
phase, with the exact `ℓ¹` outer-row norm. -/
theorem norm_complexOuterPhase_le_of_hidden_norm_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (z : ℂ) {H : ℝ}
    (hhidden : ∀ i, ‖complexHiddenCoordinate fixed trainable i z‖ ≤ H) :
    ‖complexOuterPhase fixed trainable k z‖ ≤
      |fixed.outerBias k| + (∑ i, |fixed.outerWeight k i|) * H := by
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
    _ ≤ |fixed.outerBias k| + ∑ i, |fixed.outerWeight k i| * H := by
      gcongr with i
      exact hhidden i
    _ = _ := by rw [Finset.sum_mul]

/-- The preceding phase envelope with externally supplied bias and outer-row
`ℓ¹` bounds. -/
theorem norm_complexOuterPhase_le_of_hidden_norm_le_of_outer_bounds
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (z : ℂ) {H B W : ℝ} (hH : 0 ≤ H)
    (hhidden : ∀ i, ‖complexHiddenCoordinate fixed trainable i z‖ ≤ H)
    (hbias : |fixed.outerBias k| ≤ B)
    (houter : (∑ i, |fixed.outerWeight k i|) ≤ W) :
    ‖complexOuterPhase fixed trainable k z‖ ≤ B + W * H := by
  calc
    ‖complexOuterPhase fixed trainable k z‖ ≤
        |fixed.outerBias k| + (∑ i, |fixed.outerWeight k i|) * H :=
      norm_complexOuterPhase_le_of_hidden_norm_le fixed trainable k z hhidden
    _ ≤ B + W * H := by
      gcongr

/-- A pointwise disk hypothesis on all complex hidden coordinates yields an
outer-phase bound on that disk. -/
theorem norm_complexOuterPhase_le_of_norm_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) {R H B W : ℝ} (hH : 0 ≤ H)
    (hhidden : ∀ w : ℂ, ‖w‖ ≤ R → ∀ i,
      ‖complexHiddenCoordinate fixed trainable i w‖ ≤ H)
    (hbias : |fixed.outerBias k| ≤ B)
    (houter : (∑ i, |fixed.outerWeight k i|) ≤ W)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖complexOuterPhase fixed trainable k z‖ ≤ B + W * H :=
  norm_complexOuterPhase_le_of_hidden_norm_le_of_outer_bounds fixed trainable k z hH
    (hhidden z hz) hbias houter

/-- Under the same pointwise disk hypothesis, the complex outer sine has an
explicit exponential envelope. -/
theorem norm_complexOuterFeature_le_exp_of_norm_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) {R H B W : ℝ} (hH : 0 ≤ H)
    (hhidden : ∀ w : ℂ, ‖w‖ ≤ R → ∀ i,
      ‖complexHiddenCoordinate fixed trainable i w‖ ≤ H)
    (hbias : |fixed.outerBias k| ≤ B)
    (houter : (∑ i, |fixed.outerWeight k i|) ≤ W)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖complexOuterFeature fixed trainable k z‖ ≤ Real.exp (B + W * H) := by
  unfold complexOuterFeature
  calc
    ‖Complex.sin (complexOuterPhase fixed trainable k z)‖ ≤
        Real.exp ‖complexOuterPhase fixed trainable k z‖ :=
      norm_complex_sin_le_exp_norm _
    _ ≤ Real.exp (B + W * H) := by
      gcongr
      exact norm_complexOuterPhase_le_of_norm_le fixed trainable k hH hhidden hbias houter z hz

/-- The corresponding pointwise envelope for one cosine--outer-weight
response column. -/
theorem norm_complexOuterWeightCosineFeature_le_exp_of_norm_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (i : Fin r) {R H B W : ℝ} (hH : 0 ≤ H)
    (hhidden : ∀ w : ℂ, ‖w‖ ≤ R → ∀ i,
      ‖complexHiddenCoordinate fixed trainable i w‖ ≤ H)
    (hbias : |fixed.outerBias k| ≤ B)
    (houter : (∑ i, |fixed.outerWeight k i|) ≤ W)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖complexOuterWeightCosineFeature fixed trainable k i z‖ ≤
      |fixed.outerWeight k i| * Real.exp (B + W * H) := by
  unfold complexOuterWeightCosineFeature
  calc
    ‖(fixed.outerWeight k i : ℂ) * Complex.cos (complexOuterPhase fixed trainable k z)‖ =
        |fixed.outerWeight k i| * ‖Complex.cos (complexOuterPhase fixed trainable k z)‖ := by
      rw [norm_mul]
      simp
    _ ≤ |fixed.outerWeight k i| * Real.exp |(complexOuterPhase fixed trainable k z).im| := by
      gcongr
      exact norm_complex_cos_le_exp_abs_im _
    _ ≤ |fixed.outerWeight k i| * Real.exp (B + W * H) := by
      gcongr
      exact le_trans (Complex.abs_im_le_norm _) <|
        norm_complexOuterPhase_le_of_norm_le fixed trainable k hH hhidden hbias houter z hz

end

end MMNNTrain
