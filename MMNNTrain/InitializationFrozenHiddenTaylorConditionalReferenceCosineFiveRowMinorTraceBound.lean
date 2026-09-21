import MMNNTrain.InitializationFrozenHiddenTaylorConditionalReferenceCosineFiveRowMinor
import MMNNTrain.InitializationNonAmplitudeFrequencySupport

/-!
The deterministic trace ceiling for a selected reference-cosine five-row
minor evaluated at the compactified chord section.

On unit inner-frequency support, the chord section and both normalized frozen
features have norm at most one. Consequently every selected row has squared
Euclidean mass at most one, giving the fixed trace cap used by the finite
determinant-to-singular-margin bridge.
-/

namespace MMNNTrain

open MeasureTheory
open Set

noncomputable section

/-- Under unit inner-frequency support, each entry of the selected
reference-cosine minor at the compactified chord section has its sharper
`n⁻¹` bound. -/
theorem abs_referenceCosineFiveRowMinorMatrix_compactifiedChordSection_le_inv
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (x y : ℝ)
    (s : Fin 5 → Fin n) (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (j : Fin 5) (k : Fin n) :
    |frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s j k| ≤
      (n : ℝ)⁻¹ := by
  let φ : Lp ℝ 2 normalizedIntervalMeasure :=
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) (s j)
  let ψ : Lp ℝ 2 normalizedIntervalMeasure :=
    frozenHiddenTaylorConditionalSineSectionL2 n r M e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) k
  have hn_real : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hinv_nonneg : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hthird_nonneg : 0 ≤ Real.sqrt (1 / 3 : ℝ) := Real.sqrt_nonneg _
  have hthird_le_one : Real.sqrt (1 / 3 : ℝ) ≤ 1 := by
    rw [Real.sqrt_le_one]
    norm_num
  have hsection : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |nonAmplitudeEnvironmentCompactifiedChordSection n r x y e t| ≤ 1 := by
    intro t ht
    exact abs_nonAmplitudeEnvironmentCompactifiedChordSection_le_one_of_mem hn e he x y t
  have hcosine : ‖φ‖ ≤ 1 := by
    dsimp [φ]
    exact frozenCosineFeatureL2_norm_le_one n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) (s j)
  have hsine : ‖ψ‖ ≤ 1 := by
    dsimp [ψ]
    exact frozenHiddenTaylorConditionalSineSectionL2_norm_le_of_bound n r M e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) (by norm_num)
      hsection k
  have hinner : |inner ℝ φ ψ| ≤ 1 := by
    calc
      |inner ℝ φ ψ| ≤ ‖φ‖ * ‖ψ‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul hcosine hsine (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  change |Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ *
      (Real.sqrt (n : ℝ))⁻¹ * inner ℝ φ ψ| ≤ (n : ℝ)⁻¹
  rw [abs_mul, abs_mul, abs_mul]
  simp only [abs_of_nonneg hthird_nonneg, abs_of_nonneg hinv_nonneg]
  have hproduct : Real.sqrt (1 / 3 : ℝ) * |inner ℝ φ ψ| ≤ 1 := by
    calc
      Real.sqrt (1 / 3 : ℝ) * |inner ℝ φ ψ| ≤ 1 * 1 := by
        gcongr
      _ = 1 := by norm_num
  calc
    Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ *
        |inner ℝ φ ψ| =
        ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) *
          (Real.sqrt (1 / 3 : ℝ) * |inner ℝ φ ψ|) := by
      ring
    _ ≤ ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹) * 1 :=
      mul_le_mul_of_nonneg_left hproduct (mul_nonneg hinv_nonneg hinv_nonneg)
    _ = ((Real.sqrt (n : ℝ))⁻¹) ^ 2 := by ring
    _ = (n : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hn_real.le]

/-- Under unit inner-frequency support, each entry of the selected
reference-cosine minor at the compactified chord section has the usual
normalized `n⁻¹ᐟ²` bound. -/
theorem
    abs_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_compactifiedChordSection_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (x y : ℝ)
    (s : Fin 5 → Fin n) (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (j : Fin 5) (k : Fin n) :
    |frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s j k| ≤
      (Real.sqrt (n : ℝ))⁻¹ := by
  have hn_real : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hn_one : (1 : ℝ) ≤ n := by
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hn)
  have hinv_nonneg : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hinv_le_one : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hn_one)
  calc
    |frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
        (n := n) (r := r) (M := M) e
        (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
        (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s j k| ≤
        (n : ℝ)⁻¹ :=
      abs_referenceCosineFiveRowMinorMatrix_compactifiedChordSection_le_inv hn e x y s he j k
    _ = ((Real.sqrt (n : ℝ))⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hn_real.le]
    _ ≤ (Real.sqrt (n : ℝ))⁻¹ * 1 := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hinv_le_one hinv_nonneg
    _ = (Real.sqrt (n : ℝ))⁻¹ := by ring

/-- Each diagonal entry of the actual selected row Gram is at most one on
unit inner-frequency support. -/
theorem referenceCosineFiveRowMinorGram_compactifiedChordSection_diagonal_le_one
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (x y : ℝ)
    (s : Fin 5 → Fin n) (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (j : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s j j ≤ 1 := by
  let C : Matrix (Fin 5) (Fin n) ℝ :=
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s
  have hn_real : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hentry (k : Fin n) : |C j k| ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    dsimp [C]
    exact
      abs_frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix_compactifiedChordSection_le
        hn e x y s he j k
  have hterm (k : Fin n) : C j k * C j k ≤ (n : ℝ)⁻¹ := by
    calc
      C j k * C j k = |C j k| ^ 2 := by
        rw [sq_abs]
        ring
      _ ≤ ((Real.sqrt (n : ℝ))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hentry k) 2
      _ = (n : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hn_real.le]
  change (∑ k, C j k * C j k) ≤ 1
  calc
    ∑ k, C j k * C j k ≤ ∑ _ : Fin n, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ) * (n : ℝ)⁻¹ := by simp
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hn_real)

/-- Each diagonal entry of the actual selected row Gram is at most `n⁻¹` on
unit inner-frequency support. -/
theorem referenceCosineFiveRowMinorGram_compactifiedChordSection_diagonal_le_inv
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (x y : ℝ)
    (s : Fin 5 → Fin n) (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (j : Fin 5) :
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s j j ≤
      (n : ℝ)⁻¹ := by
  let C : Matrix (Fin 5) (Fin n) ℝ :=
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorMatrix
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s
  have hn_real : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hentry (k : Fin n) : |C j k| ≤ (n : ℝ)⁻¹ := by
    dsimp [C]
    exact abs_referenceCosineFiveRowMinorMatrix_compactifiedChordSection_le_inv
      hn e x y s he j k
  have hterm (k : Fin n) : C j k * C j k ≤ ((n : ℝ)⁻¹) ^ 2 := by
    calc
      C j k * C j k = |C j k| ^ 2 := by
        rw [sq_abs]
        ring
      _ ≤ ((n : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hentry k) 2
  change (∑ k, C j k * C j k) ≤ (n : ℝ)⁻¹
  calc
    ∑ k, C j k * C j k ≤ ∑ _ : Fin n, ((n : ℝ)⁻¹) ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by simp
    _ = ((n : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ := by ring
    _ = (n : ℝ)⁻¹ := by rw [mul_inv_cancel₀ (ne_of_gt hn_real), one_mul]

/-- The actual compactified selected five-row Gram has trace at most five on
unit inner-frequency support. -/
theorem trace_referenceCosineFiveRowMinorGram_compactifiedChordSection_le_five
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (x y : ℝ)
    (s : Fin 5 → Fin n) (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r) :
    Matrix.trace (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s) ≤ 5 := by
  let G : Matrix (Fin 5) (Fin 5) ℝ :=
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s
  have hdiagonal (j : Fin 5) : G j j ≤ 1 := by
    dsimp [G]
    exact
      referenceCosineFiveRowMinorGram_compactifiedChordSection_diagonal_le_one
        hn e x y s he j
  change (∑ j : Fin 5, G j j) ≤ 5
  calc
    ∑ j : Fin 5, G j j ≤ ∑ _ : Fin 5, 1 := Finset.sum_le_sum fun j _ ↦ hdiagonal j
    _ = 5 := by norm_num

/-- The actual compactified selected five-row Gram has the width-sensitive
trace ceiling `5 / n` on unit inner-frequency support. -/
theorem trace_referenceCosineFiveRowMinorGram_compactifiedChordSection_le_five_div
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (x y : ℝ)
    (s : Fin 5 → Fin n) (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r) :
    Matrix.trace (frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s) ≤ 5 / (n : ℝ) := by
  let G : Matrix (Fin 5) (Fin 5) ℝ :=
    frozenHiddenTaylorConditionalReferenceCosineFiveRowMinorGram
      (n := n) (r := r) (M := M) e
      (nonAmplitudeEnvironmentCompactifiedChordSection n r x y e)
      (continuous_nonAmplitudeEnvironmentCompactifiedChordSection n r x y e) s
  have hdiagonal (j : Fin 5) : G j j ≤ (n : ℝ)⁻¹ := by
    dsimp [G]
    exact referenceCosineFiveRowMinorGram_compactifiedChordSection_diagonal_le_inv
      hn e x y s he j
  change (∑ j : Fin 5, G j j) ≤ 5 / (n : ℝ)
  calc
    ∑ j : Fin 5, G j j ≤ ∑ _ : Fin 5, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum fun j _ ↦ hdiagonal j
    _ = 5 * (n : ℝ)⁻¹ := by norm_num
    _ = 5 / (n : ℝ) := by rw [div_eq_mul_inv]

end

end MMNNTrain
