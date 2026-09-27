import MMNNTrain.Paper.DeterministicTubeRenewal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic

/-!
# One Hilbert--Schmidt row for deterministic-tube renewal

The three old--new feature blocks are combined pointwise in the Euclidean
direct sum `ℝ ⊕ ℝ^r ⊕ ℝ^r`, then represented by one `L²` element on the source
pair.  This is the row object required by the Hilbert concentration step.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

private instance : IsProbabilityMeasure normalizedIntervalMeasure :=
  ⟨normalizedIntervalMeasure_univ⟩

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- The pointwise Euclidean fiber of the three-block renewal Hilbert space. -/
abbrev deterministicTubeRenewalFiber (r : ℕ) :=
  EuclideanSpace ℝ (Fin 1 ⊕ (Fin r ⊕ Fin r))

/-- The `L²(I²)` Hilbert direct sum of the scalar, left-weighted, and
right-weighted old--new kernels. -/
abbrev deterministicTubeRenewalHilbertSchmidtSpace (r : ℕ) :=
  Lp (deterministicTubeRenewalFiber r) 2
    (normalizedIntervalMeasure.prod normalizedIntervalMeasure)

/-- Assemble a scalar and two vector blocks using the Euclidean direct-sum
norm, rather than the max norm on a product. -/
def deterministicTubeRenewalDirectSumValue {r : ℕ}
    (a : ℝ) (b c : Fin r → ℝ) : deterministicTubeRenewalFiber r :=
  WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ a)
    (fun bc : Fin r ⊕ Fin r ↦ Sum.elim b c bc))

/-- A deterministic-tube row at a source pair: scalar sine--sine, weighted
cosine--sine, and weighted sine--cosine blocks. -/
def deterministicTubeRenewalThreeBlockRowValue {r : ℕ}
    (Theta Psi : ℝ → Fin r → ℝ) (p : ℝ × (Fin r → ℝ))
    (x y : ℝ) : deterministicTubeRenewalFiber r :=
  deterministicTubeRenewalDirectSumValue
    (Real.sin (p.1 + ∑ i, p.2 i * Theta x i) *
      Real.sin (p.1 + ∑ i, p.2 i * Psi y i))
    (fun j ↦ p.2 j * Real.cos (p.1 + ∑ i, p.2 i * Theta x i) *
      Real.sin (p.1 + ∑ i, p.2 i * Psi y i))
    (fun j ↦ Real.sin (p.1 + ∑ i, p.2 i * Theta x i) * p.2 j *
      Real.cos (p.1 + ∑ i, p.2 i * Psi y i))

/-- The direct-sum norm is controlled by the scalar envelope plus the two
vector envelopes. -/
theorem norm_deterministicTubeRenewalDirectSumValue_le
    {r : ℕ} (a : ℝ) (b c w : Fin r → ℝ)
    (ha : |a| ≤ 1)
    (hb : ∀ i, |b i| ≤ |w i|)
    (hc : ∀ i, |c i| ≤ |w i|) :
    ‖deterministicTubeRenewalDirectSumValue a b c‖ ≤
      1 + 2 * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin r))‖ := by
  let z := deterministicTubeRenewalDirectSumValue a b c
  let w₂ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 w
  have hnormsq : ‖z‖ ^ 2 = a ^ 2 + (∑ i, b i ^ 2) + ∑ i, c i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [z, deterministicTubeRenewalDirectSumValue, Fintype.sum_sum_type]
    ring
  have hw : ∑ i, w i ^ 2 = ‖w₂‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq w₂).symm
  have haSq : a ^ 2 ≤ 1 := by
    calc
      a ^ 2 = |a| ^ 2 := by rw [sq_abs]
      _ ≤ 1 ^ 2 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr ha
      _ = 1 := by norm_num
  have hbSq : ∀ i, b i ^ 2 ≤ w i ^ 2 := by
    intro i
    have h := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hb i)
    simpa only [sq_abs] using h
  have hcSq : ∀ i, c i ^ 2 ≤ w i ^ 2 := by
    intro i
    have h := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hc i)
    simpa only [sq_abs] using h
  have hsumB : ∑ i, b i ^ 2 ≤ ∑ i, w i ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ hbSq i
  have hsumC : ∑ i, c i ^ 2 ≤ ∑ i, w i ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ hcSq i
  have hsum : a ^ 2 + (∑ i, b i ^ 2) + ∑ i, c i ^ 2 ≤
      1 + 2 * ‖w₂‖ ^ 2 := by
    calc
      a ^ 2 + (∑ i, b i ^ 2) + ∑ i, c i ^ 2 ≤
          1 + (∑ i, w i ^ 2) + ∑ i, w i ^ 2 := by
        linarith [haSq, hsumB, hsumC]
      _ = 1 + 2 * ‖w₂‖ ^ 2 := by rw [← hw]; ring
  have hwNonneg : 0 ≤ ‖w₂‖ := norm_nonneg _
  have hupper : 0 ≤ 1 + 2 * ‖w₂‖ := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hupper).mp
  calc
    ‖z‖ ^ 2 = a ^ 2 + (∑ i, b i ^ 2) + ∑ i, c i ^ 2 := hnormsq
    _ ≤ 1 + 2 * ‖w₂‖ ^ 2 := hsum
    _ ≤ (1 + 2 * ‖w₂‖) ^ 2 := by nlinarith [sq_nonneg ‖w₂‖]

/-- Pointwise bound for the old--new row, retaining both vector blocks in
one Euclidean direct sum. -/
theorem norm_deterministicTubeRenewalThreeBlockRowValue_le
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (x y : ℝ) :
    ‖deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y‖ ≤
      1 + 2 * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖ := by
  apply norm_deterministicTubeRenewalDirectSumValue_le
  · rw [abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _)
      (Real.abs_sin_le_one _)
  · intro j
    rw [abs_mul, abs_mul]
    calc
      (|p.2 j| * |Real.cos (p.1 + ∑ i, p.2 i * Theta x i)|) *
          |Real.sin (p.1 + ∑ i, p.2 i * Psi y i)| =
        |p.2 j| * (|Real.cos (p.1 + ∑ i, p.2 i * Theta x i)| *
          |Real.sin (p.1 + ∑ i, p.2 i * Psi y i)|) := by ring
      _ ≤ |p.2 j| * 1 :=
        mul_le_mul_of_nonneg_left
          (mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _)
            (Real.abs_sin_le_one _)) (abs_nonneg _)
      _ = |p.2 j| := by ring
  · intro j
    rw [abs_mul, abs_mul]
    calc
      (|Real.sin (p.1 + ∑ i, p.2 i * Theta x i)| * |p.2 j|) *
          |Real.cos (p.1 + ∑ i, p.2 i * Psi y i)| =
        |p.2 j| *
          (|Real.sin (p.1 + ∑ i, p.2 i * Theta x i)| *
            |Real.cos (p.1 + ∑ i, p.2 i * Psi y i)|) := by ring
      _ ≤ |p.2 j| * 1 :=
        mul_le_mul_of_nonneg_left
          (mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _)
            (Real.abs_cos_le_one _)) (abs_nonneg _)
      _ = |p.2 j| := by ring

/-- For continuous deterministic curves, the direct-sum row field is
continuous in the two source variables. -/
theorem continuous_deterministicTubeRenewalThreeBlockRowValue
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    Continuous (fun xy : ℝ × ℝ ↦
      deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1 xy.2) := by
  unfold deterministicTubeRenewalThreeBlockRowValue deterministicTubeRenewalDirectSumValue
  refine (PiLp.continuous_toLp (2 : ℝ≥0∞)
    (fun _ : Fin 1 ⊕ (Fin r ⊕ Fin r) ↦ ℝ)).comp ?_
  apply continuous_pi
  intro q
  rcases q with q | q
  · fin_cases q
    simp
    fun_prop
  · rcases q with q | q
    · simp
      fun_prop
    · simp
      fun_prop

private theorem memLp_deterministicTubeRenewalThreeBlockRowValue
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    MemLp (fun xy : ℝ × ℝ ↦
      deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1 xy.2) 2
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
  apply MemLp.of_bound
    (continuous_deterministicTubeRenewalThreeBlockRowValue Theta Psi p hTheta hPsi
      |>.aestronglyMeasurable)
    (1 + 2 * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖)
  filter_upwards with xy
  exact norm_deterministicTubeRenewalThreeBlockRowValue_le Theta Psi p xy.1 xy.2

/-- The actual Hilbert--Schmidt row associated with a deterministic curve
pair and one initialized phase/weight row. -/
def deterministicTubeRenewalThreeBlockRowL2
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    deterministicTubeRenewalHilbertSchmidtSpace r :=
  (memLp_deterministicTubeRenewalThreeBlockRowValue Theta Psi p hTheta hPsi).toLp
    (fun xy : ℝ × ℝ ↦
      deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1 xy.2)

/-- The L²(I²) row norm has the same envelope as the pointwise direct-sum
row, because the normalized source-pair measure has mass one. -/
theorem norm_deterministicTubeRenewalThreeBlockRowL2_le
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    ‖deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi‖ ≤
      1 + 2 * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖ := by
  rw [deterministicTubeRenewalThreeBlockRowL2, Lp.norm_toLp]
  let f : ℝ × ℝ → deterministicTubeRenewalFiber r := fun xy ↦
    deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1 xy.2
  let C := 1 + 2 * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖
  have hC : 0 ≤ C := by positivity
  have hbound : eLpNorm f 2
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) ≤
        (normalizedIntervalMeasure.prod normalizedIntervalMeasure) Set.univ ^
          ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal C := by
    have h := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
      (μ := normalizedIntervalMeasure.prod normalizedIntervalMeasure)
      (f := f) (C := C)
      (Filter.Eventually.of_forall fun xy ↦ by
        exact norm_deterministicTubeRenewalThreeBlockRowValue_le
          Theta Psi p xy.1 xy.2)
    exact h
  calc
    ENNReal.toReal (eLpNorm f 2
        (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) ≤
      ENNReal.toReal
        ((normalizedIntervalMeasure.prod normalizedIntervalMeasure) Set.univ ^
          (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal C) :=
      ENNReal.toReal_mono (by simp) hbound
    _ = C := by simp [C, normalizedIntervalMeasure_univ, hC]

end

end MMNNTrain
