import MMNNTrain.Paper.DeterministicTubeRenewal
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowEnergyMomentBounds
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixConditionalLaw
import MMNNTrain.Model.Initialization.InitializationCrossMoments
import MMNNTrain.Scaffold.Probability.Concentration.HilbertBernstein
import MMNNTrain.Scaffold.Probability.Concentration.HilbertBernsteinProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-!
## Mathematical correspondence

Role: Paper-specific renewal proof step.
Mathematical content: Packages three feature blocks into one source-pair L2 Hilbert row and proves
centered finite-product tail and union estimates.
Lean entry: `measureReal_iUnion_norm_ge_le_deterministicTubeRenewalRowPairMeanCentered_pi`.
Manuscript references (secondary): `lem: deterministic tube renewal`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# One Hilbert--Schmidt row for deterministic-tube renewal

The three old--new feature blocks are combined pointwise in the Euclidean
direct sum `ℝ ⊕ ℝ^r ⊕ ℝ^r`, then represented by one `L²` element on the source
pair.  This is the row object required by the Hilbert concentration step.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal
open scoped BoundedContinuousFunction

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

private instance {r : ℕ} :
    MeasurableSpace (deterministicTubeRenewalHilbertSchmidtSpace r) :=
  borel (deterministicTubeRenewalHilbertSchmidtSpace r)

private instance {r : ℕ} :
    BorelSpace (deterministicTubeRenewalHilbertSchmidtSpace r) := ⟨rfl⟩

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

/-- The row's squared Euclidean norm has the sharper quadratic envelope
`1 + 2 ‖w‖²`, which preserves the correct variance scale for concentration. -/
theorem norm_sq_deterministicTubeRenewalThreeBlockRowValue_le
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (x y : ℝ) :
    ‖deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y‖ ^ 2 ≤
      1 + 2 * ∑ i, p.2 i ^ 2 := by
  let alpha := p.1 + ∑ i, p.2 i * Theta x i
  let beta := p.1 + ∑ i, p.2 i * Psi y i
  let a := Real.sin alpha * Real.sin beta
  let b : Fin r → ℝ := fun j ↦ p.2 j * Real.cos alpha * Real.sin beta
  let c : Fin r → ℝ := fun j ↦ Real.sin alpha * p.2 j * Real.cos beta
  have hsin : |a| ≤ 1 := by
    dsimp [a]
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _)
      (Real.abs_sin_le_one _)
  have hcosSin : (Real.cos alpha * Real.sin beta) ^ 2 ≤ 1 := by
    have h : |Real.cos alpha * Real.sin beta| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _)
        (Real.abs_sin_le_one _)
    have hsquare := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr h
    simpa [sq_abs] using hsquare
  have hsinCos : (Real.sin alpha * Real.cos beta) ^ 2 ≤ 1 := by
    have h : |Real.sin alpha * Real.cos beta| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _)
        (Real.abs_cos_le_one _)
    have hsquare := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr h
    simpa [sq_abs] using hsquare
  have hnormsq : ‖deterministicTubeRenewalDirectSumValue a b c‖ ^ 2 =
      a ^ 2 + (∑ j, b j ^ 2) + ∑ j, c j ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [deterministicTubeRenewalDirectSumValue, Fintype.sum_sum_type]
    ring
  have ha : a ^ 2 ≤ 1 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hsin
  have hb : ∀ j, b j ^ 2 ≤ p.2 j ^ 2 := by
    intro j
    dsimp [b]
    calc
      (p.2 j * Real.cos alpha * Real.sin beta) ^ 2 =
          p.2 j ^ 2 * (Real.cos alpha * Real.sin beta) ^ 2 := by ring
      _ ≤ p.2 j ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hcosSin (sq_nonneg _)
      _ = p.2 j ^ 2 := by ring
  have hc : ∀ j, c j ^ 2 ≤ p.2 j ^ 2 := by
    intro j
    dsimp [c]
    calc
      (Real.sin alpha * p.2 j * Real.cos beta) ^ 2 =
          p.2 j ^ 2 * (Real.sin alpha * Real.cos beta) ^ 2 := by ring
      _ ≤ p.2 j ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hsinCos (sq_nonneg _)
      _ = p.2 j ^ 2 := by ring
  have hsumB : ∑ j, b j ^ 2 ≤ ∑ j, p.2 j ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ hb j
  have hsumC : ∑ j, c j ^ 2 ≤ ∑ j, p.2 j ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ hc j
  have hvalue : deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y =
      deterministicTubeRenewalDirectSumValue a b c := by
    simp [deterministicTubeRenewalThreeBlockRowValue,
      deterministicTubeRenewalDirectSumValue, a, b, c, alpha, beta]
  rw [hvalue, hnormsq]
  linarith

private theorem norm_deterministicTubeRenewalDirectSumValue_le_abs_add
    {r : ℕ} (a : ℝ) (b c : Fin r → ℝ) :
    ‖deterministicTubeRenewalDirectSumValue a b c‖ ≤
      |a| + ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin r))‖ +
        ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Fin r))‖ := by
  let z := deterministicTubeRenewalDirectSumValue a b c
  let b₂ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 b
  let c₂ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 c
  have hnormsq : ‖z‖ ^ 2 = a ^ 2 + (∑ i, b i ^ 2) + ∑ i, c i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [z, deterministicTubeRenewalDirectSumValue, Fintype.sum_sum_type]
    ring
  have hb : ‖b₂‖ ^ 2 = ∑ i, b i ^ 2 := by
    simpa [b₂] using (EuclideanSpace.real_norm_sq_eq b₂)
  have hc : ‖c₂‖ ^ 2 = ∑ i, c i ^ 2 := by
    simpa [c₂] using (EuclideanSpace.real_norm_sq_eq c₂)
  have hrhs : 0 ≤ |a| + ‖b₂‖ + ‖c₂‖ := by positivity
  apply (sq_le_sq₀ (norm_nonneg z) hrhs).mp
  rw [hnormsq, ← hb, ← hc]
  nlinarith [sq_abs a, mul_nonneg (abs_nonneg a) (norm_nonneg b₂),
    mul_nonneg (abs_nonneg a) (norm_nonneg c₂),
    mul_nonneg (norm_nonneg b₂) (norm_nonneg c₂)]

private theorem abs_weightedCurvePhase_sub_le
    {r : ℕ} (w : Fin r → ℝ) (f g : ℝ → Fin r → ℝ)
    {x δ : ℝ}
    (hfg : ∀ i, |f x i - g x i| ≤ δ) :
    |∑ i, w i * f x i - ∑ i, w i * g x i| ≤
      (∑ i, |w i|) * δ := by
  calc
    |∑ i, w i * f x i - ∑ i, w i * g x i| =
        |∑ i, (w i * f x i - w i * g x i)| := by rw [← Finset.sum_sub_distrib]
    _ = |∑ i, w i * (f x i - g x i)| := by congr 2; funext i; ring
    _ ≤
        ∑ i, |w i| * |f x i - g x i| := by
      calc
        _ ≤ ∑ i, |w i * (f x i - g x i)| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by simp [abs_mul]
    _ ≤ ∑ i, |w i| * δ := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hfg i) (abs_nonneg _)
    _ = (∑ i, |w i|) * δ := by rw [Finset.sum_mul]

private theorem abs_mul_trig_sub_mul_le
    (f g : ℝ → ℝ) (a a' b b' : ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1)
    (hfd : |f a - f a'| ≤ |a - a'|)
    (hgd : |g b - g b'| ≤ |b - b'|) :
    |f a * g b - f a' * g b'| ≤ |a - a'| + |b - b'| := by
  calc
    |f a * g b - f a' * g b'| =
        |(f a - f a') * g b + f a' * (g b - g b')| := by ring_nf
    _ ≤ |f a - f a'| * |g b| + |f a'| * |g b - g b'| := by
      calc
        _ ≤ |(f a - f a') * g b| + |f a' * (g b - g b')| := abs_add_le _ _
        _ = _ := by simp [abs_mul]
    _ ≤ |a - a'| + |b - b'| := by
      calc
        _ ≤ |a - a'| * 1 + 1 * |b - b'| := add_le_add
          (mul_le_mul hfd (hg b) (abs_nonneg _) (by positivity))
          (mul_le_mul (hf a') hgd (by positivity) (by norm_num))
        _ = _ := by ring

private theorem norm_deterministicTubeRenewalThreeBlockRowValue_sub_le
    {r : ℕ} (Theta Theta' Psi Psi' : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) {x y deltaTheta deltaPsi : ℝ}
    (hdeltaTheta : 0 ≤ deltaTheta) (hdeltaPsi : 0 ≤ deltaPsi)
    (hTheta : ∀ i, |Theta x i - Theta' x i| ≤ deltaTheta)
    (hPsi : ∀ i, |Psi y i - Psi' y i| ≤ deltaPsi) :
    ‖deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y -
        deterministicTubeRenewalThreeBlockRowValue Theta' Psi' p x y‖ ≤
      (r : ℝ) * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖ *
        (1 + 2 * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖) *
          (deltaTheta + deltaPsi) := by
  let w₂ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 p.2
  let l1 : ℝ := ∑ i, |p.2 i|
  let d : ℝ := deltaTheta + deltaPsi
  let alpha := p.1 + ∑ i, p.2 i * Theta x i
  let alpha' := p.1 + ∑ i, p.2 i * Theta' x i
  let beta := p.1 + ∑ i, p.2 i * Psi y i
  let beta' := p.1 + ∑ i, p.2 i * Psi' y i
  have hl1 : 0 ≤ l1 := by dsimp [l1]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hl1_le : l1 ≤ (r : ℝ) * ‖w₂‖ := by
    calc
      l1 = ∑ i : Fin r, |p.2 i| := rfl
      _ ≤ ∑ _i : Fin r, ‖w₂‖ := by
        apply Finset.sum_le_sum
        intro i hi
        simpa [w₂, Real.norm_eq_abs] using
          (PiLp.norm_apply_le (w₂ : EuclideanSpace ℝ (Fin r)) i)
      _ = (r : ℝ) * ‖w₂‖ := by simp
  have hAlpha : |alpha - alpha'| ≤ l1 * deltaTheta := by
    dsimp [alpha, alpha']
    calc
      |(p.1 + ∑ i, p.2 i * Theta x i) -
          (p.1 + ∑ i, p.2 i * Theta' x i)| =
          |∑ i, p.2 i * Theta x i - ∑ i, p.2 i * Theta' x i| := by congr 1 <;> ring
      _ ≤ l1 * deltaTheta :=
        abs_weightedCurvePhase_sub_le p.2 Theta Theta' hTheta
  have hBeta : |beta - beta'| ≤ l1 * deltaPsi := by
    dsimp [beta, beta']
    calc
      |(p.1 + ∑ i, p.2 i * Psi y i) -
          (p.1 + ∑ i, p.2 i * Psi' y i)| =
          |∑ i, p.2 i * Psi y i - ∑ i, p.2 i * Psi' y i| := by congr 1 <;> ring
      _ ≤ l1 * deltaPsi :=
        abs_weightedCurvePhase_sub_le p.2 Psi Psi' hPsi
  have hsinSin :
      |Real.sin alpha * Real.sin beta - Real.sin alpha' * Real.sin beta'| ≤
        l1 * d := by
    calc
      _ ≤ |alpha - alpha'| + |beta - beta'| :=
        abs_mul_trig_sub_mul_le Real.sin Real.sin alpha alpha' beta beta'
          (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_sin_le_one _)
          ((Real.abs_sin_sub_sin_le alpha) alpha')
          ((Real.abs_sin_sub_sin_le beta) beta')
      _ ≤ l1 * d := by dsimp [d]; nlinarith [hAlpha, hBeta]
  have hcosSin :
      |Real.cos alpha * Real.sin beta - Real.cos alpha' * Real.sin beta'| ≤
        l1 * d := by
    calc
      _ ≤ |alpha - alpha'| + |beta - beta'| :=
        abs_mul_trig_sub_mul_le Real.cos Real.sin alpha alpha' beta beta'
          (fun _ ↦ Real.abs_cos_le_one _) (fun _ ↦ Real.abs_sin_le_one _)
          ((Real.abs_cos_sub_cos_le alpha) alpha')
          ((Real.abs_sin_sub_sin_le beta) beta')
      _ ≤ l1 * d := by dsimp [d]; nlinarith [hAlpha, hBeta]
  have hsinCos :
      |Real.sin alpha * Real.cos beta - Real.sin alpha' * Real.cos beta'| ≤
        l1 * d := by
    calc
      _ ≤ |alpha - alpha'| + |beta - beta'| :=
        abs_mul_trig_sub_mul_le Real.sin Real.cos alpha alpha' beta beta'
          (fun _ ↦ Real.abs_sin_le_one _) (fun _ ↦ Real.abs_cos_le_one _)
          ((Real.abs_sin_sub_sin_le alpha) alpha')
          ((Real.abs_cos_sub_cos_le beta) beta')
      _ ≤ l1 * d := by dsimp [d]; nlinarith [hAlpha, hBeta]
  let b : Fin r → ℝ := fun j ↦ p.2 j *
    (Real.cos alpha * Real.sin beta - Real.cos alpha' * Real.sin beta')
  let c : Fin r → ℝ := fun j ↦ p.2 j *
    (Real.sin alpha * Real.cos beta - Real.sin alpha' * Real.cos beta')
  have hb : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin r))‖ ≤ l1 * d * ‖w₂‖ := by
    have hbEq : (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin r)) =
        (Real.cos alpha * Real.sin beta - Real.cos alpha' * Real.sin beta') • w₂ := by
      ext j
      simp [b, w₂, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hbEq, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hcosSin (norm_nonneg _)
  have hc : ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Fin r))‖ ≤ l1 * d * ‖w₂‖ := by
    have hcEq : (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin r)) =
        (Real.sin alpha * Real.cos beta - Real.sin alpha' * Real.cos beta') • w₂ := by
      ext j
      simp [c, w₂, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hcEq, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hsinCos (norm_nonneg _)
  have hvalue :
      deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y -
        deterministicTubeRenewalThreeBlockRowValue Theta' Psi' p x y =
      deterministicTubeRenewalDirectSumValue
        (Real.sin alpha * Real.sin beta - Real.sin alpha' * Real.sin beta') b c := by
    ext q
    rcases q with q | q
    · fin_cases q
      simp [deterministicTubeRenewalThreeBlockRowValue,
        deterministicTubeRenewalDirectSumValue, alpha, alpha', beta, beta', b, c]
    · rcases q with q | q
      · simp [deterministicTubeRenewalThreeBlockRowValue,
          deterministicTubeRenewalDirectSumValue, alpha, alpha', beta, beta', b, c]
        ring
      · simp [deterministicTubeRenewalThreeBlockRowValue,
          deterministicTubeRenewalDirectSumValue, alpha, alpha', beta, beta', b, c]
        ring
  calc
    _ = ‖deterministicTubeRenewalDirectSumValue
        (Real.sin alpha * Real.sin beta - Real.sin alpha' * Real.sin beta') b c‖ :=
          congrArg norm hvalue
    _ ≤ |Real.sin alpha * Real.sin beta - Real.sin alpha' * Real.sin beta'| +
        ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin r))‖ +
          ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Fin r))‖ :=
        norm_deterministicTubeRenewalDirectSumValue_le_abs_add _ _ _
    _ ≤ l1 * d + (l1 * d * ‖w₂‖) + (l1 * d * ‖w₂‖) := by
      nlinarith [hsinSin, hb, hc]
    _ = l1 * d * (1 + 2 * ‖w₂‖) := by ring
    _ ≤ (r : ℝ) * ‖w₂‖ * d * (1 + 2 * ‖w₂‖) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hl1_le hd
    _ = (r : ℝ) * ‖w₂‖ * (1 + 2 * ‖w₂‖) * d := by ring
    _ = _ := by dsimp [d]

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

private theorem sourceIcc_le : (-1 : ℝ) ≤ 1 := by norm_num

/-- The compact square of normalized source coordinates. -/
abbrev deterministicTubeRenewalSourceSquare :=
  Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1

private instance {r : ℕ} :
    MeasurableSpace (C(deterministicTubeRenewalSourceSquare,
      deterministicTubeRenewalFiber r)) := borel _

private instance {r : ℕ} :
    BorelSpace (C(deterministicTubeRenewalSourceSquare,
      deterministicTubeRenewalFiber r)) := ⟨rfl⟩

private def deterministicTubeRenewalSourceSquareValue :
    C(deterministicTubeRenewalSourceSquare, ℝ × ℝ) where
  toFun xy := (xy.1.1, xy.2.1)
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)

private def deterministicTubeRenewalSourceSquareClamp :
    C(ℝ × ℝ, deterministicTubeRenewalSourceSquare) where
  toFun xy := (Set.projIcc (-1 : ℝ) 1 sourceIcc_le xy.1,
    Set.projIcc (-1 : ℝ) 1 sourceIcc_le xy.2)
  continuous_toFun := continuous_projIcc.prodMap continuous_projIcc

set_option maxHeartbeats 800000 in
/-- Restrict one complete three-block row to the compact source square. -/
def deterministicTubeRenewalThreeBlockRowSourceMap {r : ℕ}
    (Theta Psi : ℝ → Fin r → ℝ) (p : ℝ × (Fin r → ℝ))
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
  C(deterministicTubeRenewalSourceSquare, deterministicTubeRenewalFiber r) where
  toFun xy := deterministicTubeRenewalThreeBlockRowValue
    Theta Psi p xy.1.1 xy.2.1
  continuous_toFun := by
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

set_option maxHeartbeats 800000 in
private theorem continuous_deterministicTubeRenewalThreeBlockRowSourceMap
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    Continuous (fun p : ℝ × (Fin r → ℝ) ↦
      deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi p hTheta hPsi) := by
  refine ContinuousMap.continuous_of_continuous_uncurry
    (fun p ↦ deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi p hTheta hPsi) ?_
  change Continuous (fun q : (ℝ × (Fin r → ℝ)) × deterministicTubeRenewalSourceSquare ↦
    deterministicTubeRenewalThreeBlockRowValue Theta Psi q.1 q.2.1.1 q.2.2.1)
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

private noncomputable def deterministicTubeRenewalSourceSquareExtension
    {r : ℕ} (f : C(deterministicTubeRenewalSourceSquare,
      deterministicTubeRenewalFiber r)) :
  (ℝ × ℝ) →ᵇ deterministicTubeRenewalFiber r :=
  ((ContinuousMap.linearIsometryBoundedOfCompact
    deterministicTubeRenewalSourceSquare
    (deterministicTubeRenewalFiber r) ℝ) f).compContinuous
      deterministicTubeRenewalSourceSquareClamp

private noncomputable def deterministicTubeRenewalSourceSquareExtensionCLM
    {r : ℕ} :
    C(deterministicTubeRenewalSourceSquare, deterministicTubeRenewalFiber r) →L[ℝ]
      ((ℝ × ℝ) →ᵇ deterministicTubeRenewalFiber r) :=
  (BoundedContinuousFunction.compContinuousCLM (deterministicTubeRenewalFiber r) ℝ
    deterministicTubeRenewalSourceSquareClamp).comp
      (ContinuousMap.linearIsometryBoundedOfCompact
        deterministicTubeRenewalSourceSquare
        (deterministicTubeRenewalFiber r) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

/-- The compact-source row's canonical continuous inclusion into normalized
source-pair `L²`. -/
noncomputable def deterministicTubeRenewalSourceSquareToL2CLM
    {r : ℕ} :
    C(deterministicTubeRenewalSourceSquare, deterministicTubeRenewalFiber r) →L[ℝ]
      deterministicTubeRenewalHilbertSchmidtSpace r :=
  (BoundedContinuousFunction.toLp 2
    (normalizedIntervalMeasure.prod normalizedIntervalMeasure) ℝ).comp
      deterministicTubeRenewalSourceSquareExtensionCLM

private theorem ae_normalizedIntervalMeasure_prod_mem_sourceSquare :
    ∀ᵐ xy ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure),
      xy.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ xy.2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
      (1 / 2 : ℝ≥0∞)
  refine (Measure.ae_prod_iff_ae_ae
    (p := fun xy : ℝ × ℝ ↦
      xy.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ xy.2 ∈ Set.Icc (-1 : ℝ) 1) ?_).2 ?_
  · exact (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd)
  · filter_upwards [hIcc] with x hx
    filter_upwards [hIcc] with y hy
    exact ⟨hx, hy⟩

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

/-- The squared Hilbert--Schmidt norm of one row is bounded by its scalar
envelope plus twice the initialized outer-row energy. -/
theorem norm_sq_deterministicTubeRenewalThreeBlockRowL2_le
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    ‖deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi‖ ^ 2 ≤
      1 + 2 * ∑ i, p.2 i ^ 2 := by
  let f : ℝ × ℝ → deterministicTubeRenewalFiber r := fun xy ↦
    deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1 xy.2
  let μ := normalizedIntervalMeasure.prod normalizedIntervalMeasure
  have hf := memLp_deterministicTubeRenewalThreeBlockRowValue Theta Psi p hTheta hPsi
  have hnorm : ‖hf.toLp f‖ ^ 2 = ∫ xy, ‖f xy‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with xy hxy
    rw [hxy, real_inner_self_eq_norm_sq]
  have hsqInt : Integrable (fun xy ↦ ‖f xy‖ ^ 2) μ := hf.norm.integrable_sq
  have hbound (xy : ℝ × ℝ) : ‖f xy‖ ^ 2 ≤ 1 + 2 * ∑ i, p.2 i ^ 2 := by
    exact norm_sq_deterministicTubeRenewalThreeBlockRowValue_le
      Theta Psi p xy.1 xy.2
  change ‖hf.toLp f‖ ^ 2 ≤ _
  rw [hnorm]
  calc
    ∫ xy, ‖f xy‖ ^ 2 ∂μ ≤
        ∫ _xy : ℝ × ℝ, (1 + 2 * ∑ i, p.2 i ^ 2) ∂μ :=
      integral_mono_ae hsqInt (integrable_const _) (Filter.Eventually.of_forall hbound)
    _ = 1 + 2 * ∑ i, p.2 i ^ 2 := by simp [μ]

/-- The expected squared energy of one initialized outer-weight row is its
rank times the coordinate variance, hence exactly `1/3`. -/
theorem initializationOuterWeightRowEnergy_integral_eq_third
    (n r : ℕ) (hr : r ≠ 0) (k : Fin n) :
    ∫ z, ∑ i : Fin r, z (.outerWeight k i : InitializationCoordinate n r) ^ 2
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
        1 / 3 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hcoord (i : Fin r) : Integrable
      (fun z : InitializationCoordinate n r → ℝ ↦ z (.outerWeight k i) ^ 2) μ := by
    exact (initialization_outerWeight_hasSubgaussianMGF n r k i).memLp 2 |>.integrable_sq
  have hsum :
      ∫ z, ∑ i : Fin r, z (.outerWeight k i : InitializationCoordinate n r) ^ 2 ∂μ =
        ∑ i : Fin r, ∫ z, z (.outerWeight k i : InitializationCoordinate n r) ^ 2 ∂μ := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hcoord i]
  calc
    ∫ z, ∑ i : Fin r, z (.outerWeight k i : InitializationCoordinate n r) ^ 2 ∂μ =
        ∑ i : Fin r, ∫ z, z (.outerWeight k i : InitializationCoordinate n r) ^ 2 ∂μ := hsum
    _ = ∑ _i : Fin r, (outerWeightVariance r : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact initialization_outerWeight_second_moment n r k i
    _ = 1 / 3 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        outerWeightVariance_coe]
      have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      simp only [nsmul_eq_mul]
      field_simp [ne_of_gt hrpos]

/-- The compact-source `Lp` construction agrees with the direct `MemLp`
representative of the row. -/
private theorem deterministicTubeRenewalSourceSquareToL2_eq_rowL2
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    deterministicTubeRenewalSourceSquareToL2CLM
      (deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi p hTheta hPsi) =
        deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi := by
  change BoundedContinuousFunction.toLp (E := deterministicTubeRenewalFiber r)
      (p := 2) (μ := normalizedIntervalMeasure.prod normalizedIntervalMeasure) ℝ
        (deterministicTubeRenewalSourceSquareExtension
          (deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi p hTheta hPsi)) =
    (memLp_deterministicTubeRenewalThreeBlockRowValue Theta Psi p hTheta hPsi).toLp
      (fun xy : ℝ × ℝ ↦
        deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1 xy.2)
  apply Lp.ext
  have hrow :
      (fun xy : ℝ × ℝ ↦
        deterministicTubeRenewalSourceSquareExtension
          (deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi p hTheta hPsi) xy) =ᵐ[
            normalizedIntervalMeasure.prod normalizedIntervalMeasure]
        (fun xy ↦ deterministicTubeRenewalThreeBlockRowValue
          Theta Psi p xy.1 xy.2) := by
    filter_upwards [ae_normalizedIntervalMeasure_prod_mem_sourceSquare] with xy hxy
    simp [deterministicTubeRenewalSourceSquareExtension,
      deterministicTubeRenewalThreeBlockRowSourceMap,
      deterministicTubeRenewalSourceSquareClamp,
      Set.projIcc_of_mem, hxy.1, hxy.2]
  filter_upwards [
    BoundedContinuousFunction.coeFn_toLp (p := 2)
      (μ := normalizedIntervalMeasure.prod normalizedIntervalMeasure) (𝕜 := ℝ)
      (deterministicTubeRenewalSourceSquareExtension
        (deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi p hTheta hPsi)),
    (memLp_deterministicTubeRenewalThreeBlockRowValue
      Theta Psi p hTheta hPsi).coeFn_toLp,
    hrow] with xy hlp hmem hrow
  change _ = deterministicTubeRenewalSourceSquareExtension
    (deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi p hTheta hPsi) xy at hlp
  change _ = deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1 xy.2 at hmem
  rw [hlp, hmem]
  exact hrow

/-- The Hilbert-valued row is continuous as its initialized phase and weight
row vary. This supplies the strong-measurability bridge for row concentration. -/
theorem continuous_deterministicTubeRenewalThreeBlockRowL2
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    Continuous (fun p : ℝ × (Fin r → ℝ) ↦
      deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi) := by
  have hsource := continuous_deterministicTubeRenewalThreeBlockRowSourceMap
    Theta Psi hTheta hPsi
  have hcont := deterministicTubeRenewalSourceSquareToL2CLM.continuous.comp hsource
  exact hcont.congr fun p ↦
    deterministicTubeRenewalSourceSquareToL2_eq_rowL2 Theta Psi p hTheta hPsi

/-- Any measurable phase/weight row gives a measurable Hilbert-valued
three-block row. -/
theorem measurable_deterministicTubeRenewalThreeBlockRowL2_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (Theta Psi : ℝ → Fin r → ℝ) (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    [BorelSpace (ℝ × (Fin r → ℝ))]
    (p : Ω → ℝ × (Fin r → ℝ)) (hp : Measurable p) :
    Measurable (fun ω ↦
      deterministicTubeRenewalThreeBlockRowL2 Theta Psi (p ω) hTheta hPsi) :=
  (continuous_deterministicTubeRenewalThreeBlockRowL2 Theta Psi hTheta hPsi).measurable.comp hp

/-- The actual initialized outer phase/weight row induces a measurable
Hilbert-valued old--new feature row. -/
theorem measurable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowL2
    {n r : ℕ} (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      deterministicTubeRenewalThreeBlockRowL2 Theta Psi
        (initializationOuterFeatureRowPair n r k z) hTheta hPsi) := by
  apply measurable_deterministicTubeRenewalThreeBlockRowL2_of_measurable
    Theta Psi hTheta hPsi
  exact (measurable_pi_apply _).prodMk
    (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)

/-- The compact-source row is Bochner integrable under the actual initialized
law. Its norm is dominated by a constant plus the already-integrable outer-row
energy. -/
theorem integrable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowSourceMap
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    Integrable
      (fun z : InitializationCoordinate n r → ℝ ↦
        deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi
          (initializationOuterFeatureRowPair n r k z) hTheta hPsi)
      (initializationProbabilitySpace n r) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ ∑ i : Fin r, z (.outerWeight k i) ^ 2
  have henergy : Integrable energy μ := by
    simpa [energy, μ] using
      initializationOuterWeightRowEnergy_integrable_pow n r hr k 1
  have hp : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initializationOuterFeatureRowPair n r k z) := by
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)
  let row : (InitializationCoordinate n r → ℝ) →
      C(deterministicTubeRenewalSourceSquare, deterministicTubeRenewalFiber r) :=
    fun z ↦ deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi
      (initializationOuterFeatureRowPair n r k z) hTheta hPsi
  have hrow_meas : Measurable row := by
    exact (continuous_deterministicTubeRenewalThreeBlockRowSourceMap
      Theta Psi hTheta hPsi).measurable.comp hp
  have hrow_aemeas : AEStronglyMeasurable row μ := hrow_meas.aestronglyMeasurable
  have hnorm_weight (z : InitializationCoordinate n r → ℝ) :
      ‖(WithLp.toLp 2 (fun i : Fin r ↦ z (.outerWeight k i)) :
        EuclideanSpace ℝ (Fin r))‖ ≤ 1 + energy z := by
    let w : EuclideanSpace ℝ (Fin r) :=
      WithLp.toLp 2 (fun i : Fin r ↦ z (.outerWeight k i))
    have hsum : energy z = ‖w‖ ^ 2 := by
      dsimp [energy, w]
      exact (EuclideanSpace.real_norm_sq_eq
        (w : EuclideanSpace ℝ (Fin r))).symm
    have henergy_nonneg : 0 ≤ energy z :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hnorm_nonneg : 0 ≤ ‖w‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖w‖ - (1 / 2 : ℝ))]
  have hnorm_row (z : InitializationCoordinate n r → ℝ) :
      ‖row z‖ ≤ 3 + 2 * energy z := by
    have hsup : ‖row z‖ ≤ 1 + 2 *
        ‖(WithLp.toLp 2 (fun i : Fin r ↦ z (.outerWeight k i)) :
          EuclideanSpace ℝ (Fin r))‖ := by
      apply (ContinuousMap.norm_le (row z) (by positivity)).mpr
      intro xy
      exact norm_deterministicTubeRenewalThreeBlockRowValue_le
        Theta Psi (initializationOuterFeatureRowPair n r k z) xy.1.1 xy.2.1
    have hweight := hnorm_weight z
    dsimp [row]
    linarith
  have hmajor : Integrable (fun z ↦ (3 : ℝ) + 2 * energy z) μ := by
    have hconst : Integrable (fun _ : InitializationCoordinate n r → ℝ ↦ (3 : ℝ)) μ :=
      integrable_const _
    simpa [mul_add] using hconst.add (henergy.const_mul 2)
  exact hmajor.mono' hrow_aemeas (Filter.Eventually.of_forall hnorm_row)

/-- The exact old--new population row, assembled from the sine covariance and
the two weighted Gaussian cross-kernels. -/
def deterministicTubeRenewalThreeBlockPopulationValue {r : ℕ}
    (a b : Fin r → ℝ) : deterministicTubeRenewalFiber r :=
  deterministicTubeRenewalDirectSumValue
    (Real.exp (-((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) / 2)
    (postKickMixedCurvePopulationWeightedCosSinVector r a b)
    (postKickMixedCurvePopulationWeightedCosSinVector r b a)

/-- The three Gaussian population blocks together inherit the manuscript's
`n⁻²¹` old--new renewal envelope from the exact scalar and vector formulas. -/
theorem norm_deterministicTubeRenewalThreeBlockPopulationValue_le_renewal_envelope
    {n r : ℕ} (hn : 1 ≤ n) (a b : Fin r → ℝ)
    (hprefactor : (outerWeightVariance r : ℝ) *
      Real.sqrt (∑ i, (a i - b i) ^ 2) / 2 ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤
      216 * ((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2)) :
    ‖deterministicTubeRenewalThreeBlockPopulationValue a b‖ ≤
      3 * Real.exp (-21 * Real.log n) := by
  let raw : ℝ := (outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hnreal
  have hprefactorScalar : (1 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have htail := renewal_population_exponential_prefactor_le hn
    (prefactor := (1 / 2 : ℝ)) (exponent := 216 * raw) hprefactorScalar
    (by simpa [raw] using hmargin)
  have hscalar : |Real.exp (-raw) / 2| ≤ Real.exp (-21 * Real.log n) := by
    have hexp : -(216 * raw) / 216 = -raw := by ring
    rw [hexp] at htail
    rw [abs_of_nonneg (by positivity)]
    calc
      Real.exp (-raw) / 2 = (1 / 2 : ℝ) * Real.exp (-raw) := by ring
      _ ≤ Real.exp (-21 * Real.log n) := by simpa using htail
  have hsquares : ∑ i, (b i - a i) ^ 2 = ∑ i, (a i - b i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsquaresHalf : ∑ i, (a i - b i) ^ 2 / 2 =
      ∑ i, (b i - a i) ^ 2 / 2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmargin' : 5000 * Real.log n ≤
      216 * ((outerWeightVariance r : ℝ) * ∑ i, (b i - a i) ^ 2 / 2) := by
    calc
      5000 * Real.log n ≤
          216 * ((outerWeightVariance r : ℝ) * ∑ i, (a i - b i) ^ 2 / 2) := hmargin
      _ = 216 * ((outerWeightVariance r : ℝ) * ∑ i, (b i - a i) ^ 2 / 2) := by
        congr 2
  have hprefactor' : (outerWeightVariance r : ℝ) *
      Real.sqrt (∑ i, (b i - a i) ^ 2) / 2 ≤ (n : ℝ) ^ 2 := by
    simpa only [hsquares] using hprefactor
  have hleft := norm_postKickMixedCurvePopulationWeightedCosSinVector_le_renewal_envelope
    hn a b hprefactor hmargin
  have hright := norm_postKickMixedCurvePopulationWeightedCosSinVector_le_renewal_envelope
    hn b a hprefactor' hmargin'
  unfold deterministicTubeRenewalThreeBlockPopulationValue
  calc
    _ ≤ |Real.exp (-raw) / 2| +
        ‖(WithLp.toLp 2
          (postKickMixedCurvePopulationWeightedCosSinVector r a b) :
            EuclideanSpace ℝ (Fin r))‖ +
        ‖(WithLp.toLp 2
          (postKickMixedCurvePopulationWeightedCosSinVector r b a) :
            EuclideanSpace ℝ (Fin r))‖ :=
      norm_deterministicTubeRenewalDirectSumValue_le_abs_add _ _ _
    _ ≤ Real.exp (-21 * Real.log n) +
        Real.exp (-21 * Real.log n) + Real.exp (-21 * Real.log n) := by
      gcongr
    _ = 3 * Real.exp (-21 * Real.log n) := by ring

/-- The continuous source-square field of exact old--new population rows. -/
def deterministicTubeRenewalThreeBlockPopulationSourceMap {r : ℕ}
    (Theta Psi : ℝ → Fin r → ℝ) (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    C(deterministicTubeRenewalSourceSquare, deterministicTubeRenewalFiber r) where
  toFun xy := deterministicTubeRenewalThreeBlockPopulationValue
    (Theta xy.1.1) (Psi xy.2.1)
  continuous_toFun := by
    unfold deterministicTubeRenewalThreeBlockPopulationValue
      deterministicTubeRenewalDirectSumValue
    refine (PiLp.continuous_toLp (2 : ℝ≥0∞)
      (fun _ : Fin 1 ⊕ (Fin r ⊕ Fin r) ↦ ℝ)).comp ?_
    apply continuous_pi
    intro q
    rcases q with q | q
    · fin_cases q
      simp
      fun_prop
    · rcases q with q | q
      · simp [postKickMixedCurvePopulationWeightedCosSinVector]
        fun_prop
      · simp [postKickMixedCurvePopulationWeightedCosSinVector]
        fun_prop

/-- Evaluating the Bochner mean of the compact-source row is the same as
integrating its pointwise row under the initialized row-pair law. -/
private theorem integral_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowSourceMap_eval
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (xy : deterministicTubeRenewalSourceSquare) :
    (∫ z, deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi
        (initializationOuterFeatureRowPair n r k z) hTheta hPsi
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))) xy =
      ∫ p, deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1.1 xy.2.1
        ∂((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (initializationOuterFeatureRowPair n r k)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let row : (InitializationCoordinate n r → ℝ) →
      C(deterministicTubeRenewalSourceSquare, deterministicTubeRenewalFiber r) :=
    fun z ↦ deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi
      (initializationOuterFeatureRowPair n r k z) hTheta hPsi
  have hrow_int :=
    integrable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowSourceMap
      hr k Theta Psi hTheta hPsi
  have hp : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initializationOuterFeatureRowPair n r k z) := by
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)
  have hf : AEStronglyMeasurable
      (fun p : ℝ × (Fin r → ℝ) ↦
        deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1.1 xy.2.1)
      (Measure.map (initializationOuterFeatureRowPair n r k) μ) := by
    apply Measurable.aestronglyMeasurable
    unfold deterministicTubeRenewalThreeBlockRowValue
      deterministicTubeRenewalDirectSumValue
    refine (PiLp.continuous_toLp (2 : ℝ≥0∞)
      (fun _ : Fin 1 ⊕ (Fin r ⊕ Fin r) ↦ ℝ)).measurable.comp ?_
    apply measurable_pi_lambda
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
  have hmap :
      ∫ p, deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1.1 xy.2.1
        ∂Measure.map (initializationOuterFeatureRowPair n r k) μ =
      ∫ z, deterministicTubeRenewalThreeBlockRowValue Theta Psi
        (initializationOuterFeatureRowPair n r k z) xy.1.1 xy.2.1 ∂μ :=
    MeasureTheory.integral_map hp.aemeasurable hf
  calc
    (∫ z, row z ∂μ) xy =
        ∫ z, (ContinuousMap.evalCLM (R := ℝ) xy) (row z) ∂μ := by
          exact ((ContinuousMap.evalCLM (R := ℝ) xy).integral_comp_comm hrow_int).symm
    _ = ∫ z, deterministicTubeRenewalThreeBlockRowValue Theta Psi
          (initializationOuterFeatureRowPair n r k z) xy.1.1 xy.2.1 ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        rfl
    _ = ∫ p, deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1.1 xy.2.1
          ∂Measure.map (initializationOuterFeatureRowPair n r k) μ := hmap.symm

/-- The pointwise Bochner mean of the three-block source row is the exact
Gaussian population row from Step 1 of `lem: deterministic tube renewal`. -/
theorem integral_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowSourceMap_eq_population
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (hsep : ∀ xy : deterministicTubeRenewalSourceSquare,
      0 < ∑ i, (Theta xy.1.1 i - Psi xy.2.1 i) ^ 2) :
    (∫ z, deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi
        (initializationOuterFeatureRowPair n r k z) hTheta hPsi
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))) =
      deterministicTubeRenewalThreeBlockPopulationSourceMap Theta Psi hTheta hPsi := by
  apply ContinuousMap.ext
  intro xy
  rw [integral_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowSourceMap_eval
    hr k Theta Psi hTheta hPsi xy]
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure (ℝ × (Fin r → ℝ)) :=
    μ.map (initializationOuterFeatureRowPair n r k)
  let f : (ℝ × (Fin r → ℝ)) → deterministicTubeRenewalFiber r :=
    fun p ↦ deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1.1 xy.2.1
  have hp : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initializationOuterFeatureRowPair n r k z) := by
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)
  have hf : AEStronglyMeasurable f ν := by
    apply Measurable.aestronglyMeasurable
    dsimp [f]
    unfold deterministicTubeRenewalThreeBlockRowValue
      deterministicTubeRenewalDirectSumValue
    refine (PiLp.continuous_toLp (2 : ℝ≥0∞)
      (fun _ : Fin 1 ⊕ (Fin r ⊕ Fin r) ↦ ℝ)).measurable.comp ?_
    apply measurable_pi_lambda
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
  have hsource_row_integrable :=
    integrable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowSourceMap
      hr k Theta Psi hTheta hPsi
  have hrow_integrable : Integrable f ν := by
    apply (integrable_map_measure hf hp.aemeasurable).2
    have hcomp := (ContinuousMap.evalCLM (R := ℝ) xy).integrable_comp
      hsource_row_integrable
    simpa [f, μ, Function.comp_def, deterministicTubeRenewalThreeBlockRowSourceMap] using hcomp
  ext q
  let coord : deterministicTubeRenewalFiber r →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞)
      (fun _ : Fin 1 ⊕ (Fin r ⊕ Fin r) ↦ ℝ) q
  have hcoord := coord.integral_comp_comm hrow_integrable
  change coord (∫ p, f p ∂ν) = coord
    (deterministicTubeRenewalThreeBlockPopulationValue
      (Theta xy.1.1) (Psi xy.2.1))
  rw [← hcoord]
  rcases q with q | q
  · fin_cases q
    have hscalar := integral_outerFeatureRowPair_sine_affine_covariance_eq_gaussian
      k (Theta xy.1.1) (Psi xy.2.1)
    simpa [coord, f, ν, μ, deterministicTubeRenewalThreeBlockRowValue,
      deterministicTubeRenewalThreeBlockPopulationValue,
      deterministicTubeRenewalDirectSumValue] using hscalar
  · rcases q with q | q
    · have hleft := integral_outerFeatureRowPair_weighted_cos_sin_affine_covariance_eq_gaussian
        k (Theta xy.1.1) (Psi xy.2.1) q (hsep xy)
      simpa [coord, f, ν, μ, deterministicTubeRenewalThreeBlockRowValue,
        deterministicTubeRenewalThreeBlockPopulationValue,
        deterministicTubeRenewalDirectSumValue,
        postKickMixedCurvePopulationWeightedCosSinVector] using hleft
    · let a := Theta xy.1.1
      let b := Psi xy.2.1
      have hright := integral_outerFeatureRowPair_weighted_sin_cos_affine_covariance_eq_gaussian
        k a b q (hsep xy)
      have hsquares : ∑ i, (b i - a i) ^ 2 / 2 =
          ∑ i, (a i - b i) ^ 2 / 2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      calc
        ∫ p, Real.sin (p.1 + ∑ i, p.2 i * a i) * p.2 q *
            Real.cos (p.1 + ∑ i, p.2 i * b i) ∂ν =
          ∫ p, Real.sin (p.1 + ∑ i, p.2 i * a i) *
            Real.cos (p.1 + ∑ i, p.2 i * b i) * p.2 q ∂ν := by
              apply integral_congr_ae
              filter_upwards with p
              ring
        _ = ((outerWeightVariance r : ℝ) * (a q - b q) / 2) *
            Real.exp (-((outerWeightVariance r : ℝ) *
              ∑ i, (a i - b i) ^ 2 / 2)) := by
                simpa [a, b, ν, μ] using hright
        _ = -((outerWeightVariance r : ℝ) * (b q - a q) / 2) *
            Real.exp (-((outerWeightVariance r : ℝ) *
              ∑ i, (b i - a i) ^ 2 / 2)) := by
                rw [← hsquares]
                ring

/-- The Bochner mean of the actual initialized `L²(I²)` row is the image of
the explicit Gaussian population row. -/
theorem integral_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowL2_eq_population
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (hsep : ∀ xy : deterministicTubeRenewalSourceSquare,
      0 < ∑ i, (Theta xy.1.1 i - Psi xy.2.1 i) ^ 2) :
    (∫ z, deterministicTubeRenewalThreeBlockRowL2 Theta Psi
        (initializationOuterFeatureRowPair n r k z) hTheta hPsi
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))) =
      deterministicTubeRenewalSourceSquareToL2CLM
        (deterministicTubeRenewalThreeBlockPopulationSourceMap Theta Psi hTheta hPsi) := by
  have hrow_integrable :=
    integrable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowSourceMap
      hr k Theta Psi hTheta hPsi
  have hmean :=
    integral_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowSourceMap_eq_population
      hr k Theta Psi hTheta hPsi hsep
  calc
    (∫ z, deterministicTubeRenewalThreeBlockRowL2 Theta Psi
        (initializationOuterFeatureRowPair n r k z) hTheta hPsi
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))) =
      ∫ z, deterministicTubeRenewalSourceSquareToL2CLM
        (deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi
          (initializationOuterFeatureRowPair n r k z) hTheta hPsi)
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
          apply integral_congr_ae
          filter_upwards with z
          exact (deterministicTubeRenewalSourceSquareToL2_eq_rowL2
            Theta Psi (initializationOuterFeatureRowPair n r k z) hTheta hPsi).symm
    _ = deterministicTubeRenewalSourceSquareToL2CLM
          (∫ z, deterministicTubeRenewalThreeBlockRowSourceMap Theta Psi
            (initializationOuterFeatureRowPair n r k z) hTheta hPsi
            ∂(initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ))) :=
        deterministicTubeRenewalSourceSquareToL2CLM.integral_comp_comm hrow_integrable
    _ = deterministicTubeRenewalSourceSquareToL2CLM
          (deterministicTubeRenewalThreeBlockPopulationSourceMap Theta Psi hTheta hPsi) :=
        congrArg deterministicTubeRenewalSourceSquareToL2CLM hmean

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
    _ = C := by simp [C, hC]

/-- Uniform-coordinate perturbations of the two deterministic curves give an
explicit Lipschitz bound for the full three-block row in `L²(I²)`. -/
theorem norm_deterministicTubeRenewalThreeBlockRowL2_sub_le
    {r : ℕ} (Theta Theta' Psi Psi' : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ))
    (hTheta : Continuous Theta) (hTheta' : Continuous Theta')
    (hPsi : Continuous Psi) (hPsi' : Continuous Psi')
    {deltaTheta deltaPsi : ℝ} (hdeltaTheta : 0 ≤ deltaTheta)
    (hdeltaPsi : 0 ≤ deltaPsi)
    (hThetaClose : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |Theta x i - Theta' x i| ≤ deltaTheta)
    (hPsiClose : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |Psi y i - Psi' y i| ≤ deltaPsi) :
    ‖deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi -
        deterministicTubeRenewalThreeBlockRowL2 Theta' Psi' p hTheta' hPsi'‖ ≤
      (r : ℝ) * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖ *
        (1 + 2 * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖) *
          (deltaTheta + deltaPsi) := by
  let μ := normalizedIntervalMeasure.prod normalizedIntervalMeasure
  let f : ℝ × ℝ → deterministicTubeRenewalFiber r := fun xy ↦
    deterministicTubeRenewalThreeBlockRowValue Theta Psi p xy.1 xy.2 -
      deterministicTubeRenewalThreeBlockRowValue Theta' Psi' p xy.1 xy.2
  let C := (r : ℝ) * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖ *
    (1 + 2 * ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖) *
      (deltaTheta + deltaPsi)
  have hC : 0 ≤ C := by positivity
  have hmem₁ := memLp_deterministicTubeRenewalThreeBlockRowValue
    Theta Psi p hTheta hPsi
  have hmem₂ := memLp_deterministicTubeRenewalThreeBlockRowValue
    Theta' Psi' p hTheta' hPsi'
  have hfcont : Continuous f := by
    dsimp [f]
    exact (continuous_deterministicTubeRenewalThreeBlockRowValue
      Theta Psi p hTheta hPsi).sub
      (continuous_deterministicTubeRenewalThreeBlockRowValue
        Theta' Psi' p hTheta' hPsi')
  have hmem : MemLp f 2 μ := by
    apply MemLp.of_bound hfcont.aestronglyMeasurable C
    filter_upwards [ae_normalizedIntervalMeasure_prod_mem_sourceSquare] with xy hxy
    dsimp [f, μ]
    exact norm_deterministicTubeRenewalThreeBlockRowValue_sub_le
      Theta Theta' Psi Psi' p hdeltaTheta hdeltaPsi
      (hThetaClose xy.1 hxy.1) (hPsiClose xy.2 hxy.2)
  have hrow :
      deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi -
        deterministicTubeRenewalThreeBlockRowL2 Theta' Psi' p hTheta' hPsi' =
      hmem.toLp f := by
    change hmem₁.toLp _ - hmem₂.toLp _ = hmem.toLp _
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hmem₁.toLp _)
      (hmem₂.toLp _), hmem₁.coeFn_toLp, hmem₂.coeFn_toLp,
      hmem.coeFn_toLp] with xy hsub h₁ h₂ h₃
    rw [hsub, Pi.sub_apply, h₁, h₂, h₃]
  rw [hrow, Lp.norm_toLp]
  have hbound : eLpNorm f 2 μ ≤ μ Set.univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal C := by
    apply eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := μ) (f := f) (C := C)
    filter_upwards [ae_normalizedIntervalMeasure_prod_mem_sourceSquare] with xy hxy
    dsimp [f, C, μ]
    exact norm_deterministicTubeRenewalThreeBlockRowValue_sub_le
      Theta Theta' Psi Psi' p hdeltaTheta hdeltaPsi
      (hThetaClose xy.1 hxy.1) (hPsiClose xy.2 hxy.2)
  calc
    ENNReal.toReal (eLpNorm f 2 μ) ≤
        ENNReal.toReal (μ Set.univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal C) :=
      ENNReal.toReal_mono (by simp) hbound
    _ = C := by simp [C, hC, μ]

/-- Center one actual initialized three-block row by its Bochner mean in
`L²(I²)`. -/
noncomputable def deterministicTubeRenewalThreeBlockRowL2Centered
    {n r : ℕ} (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (z : InitializationCoordinate n r → ℝ) :
    deterministicTubeRenewalHilbertSchmidtSpace r :=
  deterministicTubeRenewalThreeBlockRowL2 Theta Psi
      (initializationOuterFeatureRowPair n r k z) hTheta hPsi -
    ∫ z', deterministicTubeRenewalThreeBlockRowL2 Theta Psi
      (initializationOuterFeatureRowPair n r k z') hTheta hPsi
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))

/-- The actual centered Hilbert row has a rank-uniform exponential norm moment.
This is the row-specific bridge from the exact outer-weight chi-square
transform to the abstract Hilbert--Bernstein scaffold. -/
theorem integrable_exp_norm_deterministicTubeRenewalThreeBlockRowL2Centered
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    Integrable
        (fun z ↦ deterministicTubeRenewalThreeBlockRowL2Centered
          k Theta Psi hTheta hPsi z)
        (initializationProbabilitySpace n r) ∧
      (∫ z, deterministicTubeRenewalThreeBlockRowL2Centered
          k Theta Psi hTheta hPsi z
          ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))) =
        0 ∧
      Integrable
        (fun z ↦ Real.exp ((1 / 8 : ℝ) *
          ‖deterministicTubeRenewalThreeBlockRowL2Centered
            k Theta Psi hTheta hPsi z‖))
        (initializationProbabilitySpace n r) ∧
      ∫ z, Real.exp ((1 / 8 : ℝ) *
        ‖deterministicTubeRenewalThreeBlockRowL2Centered
          k Theta Psi hTheta hPsi z‖)
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) ≤
        2 * Real.exp (7 / 4) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ ∑ i : Fin r, z (.outerWeight k i) ^ 2
  let row : (InitializationCoordinate n r → ℝ) →
      deterministicTubeRenewalHilbertSchmidtSpace r :=
    fun z ↦ deterministicTubeRenewalThreeBlockRowL2 Theta Psi
      (initializationOuterFeatureRowPair n r k z) hTheta hPsi
  let mean : deterministicTubeRenewalHilbertSchmidtSpace r := ∫ z, row z ∂μ
  let centered : (InitializationCoordinate n r → ℝ) →
      deterministicTubeRenewalHilbertSchmidtSpace r := fun z ↦ row z - mean
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have henergy : Integrable energy μ := by
    simpa [energy, μ] using
      initializationOuterWeightRowEnergy_integrable_pow n r hr k 1
  have henergyExpInt : Integrable (fun z ↦ Real.exp (energy z / 2)) μ := by
    have hvar : (1 : ℝ) * (outerWeightVariance r : ℝ) < 1 := by
      rw [outerWeightVariance_coe]
      have hrone : (1 : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
      have hden : 0 < 3 * (r : ℝ) := by positivity
      rw [one_mul, div_lt_iff₀ hden]
      nlinarith
    simpa [energy, μ] using
      initializationOuterWeightRowEnergy_integrable_exp_div_two n r k 1 hvar
  have henergyExpBound : ∫ z, Real.exp (energy z / 2) ∂μ ≤ 2 := by
    simpa [energy, μ] using
      initializationOuterWeightRowEnergy_integral_exp_half_le_two n r hr k
  have henergyNonneg (z : InitializationCoordinate n r → ℝ) : 0 ≤ energy z :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hrowMeas : Measurable row := by
    exact measurable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowL2
      k Theta Psi hTheta hPsi
  have hnormRow (z : InitializationCoordinate n r → ℝ) :
      ‖row z‖ ≤ 3 + 2 * energy z := by
    let weights : Fin r → ℝ := initializationOuterWeightRowVector n r k z
    let w : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 weights
    have henergyEq : energy z = ‖w‖ ^ 2 := by
      simpa [energy, w, weights, initializationOuterWeightRowVector] using
        (EuclideanSpace.real_norm_sq_eq w).symm
    have hweight : ‖w‖ ≤ 1 + energy z := by
      have hw := norm_nonneg w
      nlinarith [sq_nonneg (‖w‖ - (1 / 2 : ℝ)), henergyEq, henergyNonneg z]
    have hrow := norm_deterministicTubeRenewalThreeBlockRowL2_le
      Theta Psi (initializationOuterFeatureRowPair n r k z) hTheta hPsi
    have hrow' : ‖row z‖ ≤ 1 + 2 * ‖w‖ := by
      simpa [row, initializationOuterFeatureRowPair, weights, w] using hrow
    linarith
  have hmajor : Integrable (fun z ↦ (3 : ℝ) + 2 * energy z) μ := by
    have hconst : Integrable (fun _ : InitializationCoordinate n r → ℝ ↦ (3 : ℝ)) μ :=
      integrable_const _
    simpa [mul_add] using hconst.add (henergy.const_mul 2)
  have hrowInt : Integrable row μ :=
    hmajor.mono' hrowMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ hnormRow z)
  have hcenterEq : centered = fun z ↦ row z - ∫ z, row z ∂μ := by
    funext z
    rfl
  have hcenterInt : Integrable centered μ := by
    rw [hcenterEq]
    exact hrowInt.sub (integrable_const _)
  have hcenterMean : ∫ z, centered z ∂μ = 0 := by
    rw [hcenterEq, integral_sub hrowInt (integrable_const _)]
    simp [μ]
  have henergyMean : ∫ z, energy z ∂μ ≤ 4 := by
    have h := initializationOuterWeightRowEnergy_integral_pow_le_factorial_mul_pow
      n r hr k 1
    norm_num [energy, μ] at h ⊢
    exact h
  have hmajorMean : ∫ z, (3 + 2 * energy z) ∂μ ≤ 11 := by
    have heq : ∫ z, (3 + 2 * energy z) ∂μ =
        3 + 2 * ∫ z, energy z ∂μ := by
      rw [integral_add (integrable_const _) (henergy.const_mul 2),
        integral_const_mul, integral_const]
      simp [μ]
    rw [heq]
    linarith
  have hmeanNorm : ‖mean‖ ≤ 11 := by
    calc
      ‖mean‖ ≤ ∫ z, ‖row z‖ ∂μ := norm_integral_le_integral_norm row
      _ ≤ ∫ z, (3 + 2 * energy z) ∂μ :=
        integral_mono_ae hrowInt.norm hmajor
          (Filter.Eventually.of_forall fun z ↦ hnormRow z)
      _ ≤ 11 := hmajorMean
  have hcenterNorm (z : InitializationCoordinate n r → ℝ) :
      ‖centered z‖ ≤ 14 + 2 * energy z := by
    have h := norm_sub_le (row z) mean
    dsimp [centered]
    linarith [hnormRow z, hmeanNorm]
  have hcenterMeas : Measurable centered :=
    hrowMeas.sub measurable_const
  have hexpMeas : Measurable (fun z ↦ Real.exp ((1 / 8 : ℝ) * ‖centered z‖)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_norm.measurable.comp hcenterMeas))
  have hexpMajor : Integrable
      (fun z ↦ Real.exp (7 / 4) * Real.exp (energy z / 2)) μ :=
    henergyExpInt.const_mul (Real.exp (7 / 4))
  have hexpPoint (z : InitializationCoordinate n r → ℝ) :
      Real.exp ((1 / 8 : ℝ) * ‖centered z‖) ≤
        Real.exp (7 / 4) * Real.exp (energy z / 2) := by
    calc
      Real.exp ((1 / 8 : ℝ) * ‖centered z‖) ≤
          Real.exp (7 / 4 + energy z / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hcenterNorm z, henergyNonneg z])
      _ = Real.exp (7 / 4) * Real.exp (energy z / 2) := by rw [Real.exp_add]
  have hexpInt : Integrable
      (fun z ↦ Real.exp ((1 / 8 : ℝ) * ‖centered z‖)) μ := by
    apply hexpMajor.mono' hexpMeas.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hexpPoint z
  have hexpBound : ∫ z, Real.exp ((1 / 8 : ℝ) * ‖centered z‖) ∂μ ≤
      2 * Real.exp (7 / 4) := by
    calc
      ∫ z, Real.exp ((1 / 8 : ℝ) * ‖centered z‖) ∂μ ≤
          ∫ z, Real.exp (7 / 4) * Real.exp (energy z / 2) ∂μ :=
        integral_mono hexpInt hexpMajor hexpPoint
      _ = Real.exp (7 / 4) * ∫ z, Real.exp (energy z / 2) ∂μ := by
        rw [integral_const_mul]
      _ ≤ 2 * Real.exp (7 / 4) := by
        calc
          Real.exp (7 / 4) * ∫ z, Real.exp (energy z / 2) ∂μ ≤
              Real.exp (7 / 4) * 2 :=
            mul_le_mul_of_nonneg_left henergyExpBound (Real.exp_pos _).le
          _ = 2 * Real.exp (7 / 4) := by ring
  simpa [μ, centered, row, mean, deterministicTubeRenewalThreeBlockRowL2Centered] using
    And.intro hcenterInt (And.intro hcenterMean (And.intro hexpInt hexpBound))

/-- The exact second-moment scale of a centered Hilbert row is uniformly
bounded by eight. This retains the variance term instead of replacing it by
the much larger constant obtained from the exponential-moment conversion. -/
theorem integral_norm_sq_deterministicTubeRenewalThreeBlockRowL2Centered_le_eight
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    ∫ z, ‖deterministicTubeRenewalThreeBlockRowL2Centered
        k Theta Psi hTheta hPsi z‖ ^ 2
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) ≤ 8 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ ∑ i : Fin r, z (.outerWeight k i) ^ 2
  let row : (InitializationCoordinate n r → ℝ) →
      deterministicTubeRenewalHilbertSchmidtSpace r := fun z ↦
    deterministicTubeRenewalThreeBlockRowL2 Theta Psi
      (initializationOuterFeatureRowPair n r k z) hTheta hPsi
  let mean : deterministicTubeRenewalHilbertSchmidtSpace r := ∫ z, row z ∂μ
  let centered : (InitializationCoordinate n r → ℝ) →
      deterministicTubeRenewalHilbertSchmidtSpace r := fun z ↦ row z - mean
  have henergy : Integrable energy μ := by
    simpa [energy, μ] using initializationOuterWeightRowEnergy_integrable_pow n r hr k 1
  have henergyMean : ∫ z, energy z ∂μ = 1 / 3 := by
    simpa [energy, μ] using initializationOuterWeightRowEnergy_integral_eq_third n r hr k
  have henergyNonneg (z : InitializationCoordinate n r → ℝ) : 0 ≤ energy z :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hrowMeas : Measurable row := by
    exact measurable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowL2
      k Theta Psi hTheta hPsi
  have hrowSqBound (z : InitializationCoordinate n r → ℝ) :
      ‖row z‖ ^ 2 ≤ 1 + 2 * energy z := by
    simpa [row, energy, initializationOuterFeatureRowPair, initializationOuterWeightRowVector] using
      norm_sq_deterministicTubeRenewalThreeBlockRowL2_le Theta Psi
        (initializationOuterFeatureRowPair n r k z) hTheta hPsi
  have hrowNormBound (z : InitializationCoordinate n r → ℝ) :
      ‖row z‖ ≤ 1 + energy z := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      ‖row z‖ ^ 2 ≤ 1 + 2 * energy z := hrowSqBound z
      _ ≤ (1 + energy z) ^ 2 := by nlinarith [sq_nonneg (energy z)]
  have hrowMajor : Integrable (fun z ↦ 1 + energy z) μ := by
    simpa [add_comm] using (integrable_const (1 : ℝ)).add henergy
  have hrowInt : Integrable row μ :=
    hrowMajor.mono' hrowMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ hrowNormBound z)
  have hmeanNorm : ‖mean‖ ≤ 4 / 3 := by
    calc
      ‖mean‖ ≤ ∫ z, ‖row z‖ ∂μ := norm_integral_le_integral_norm row
      _ ≤ ∫ z, 1 + energy z ∂μ :=
        integral_mono_ae hrowInt.norm hrowMajor
          (Filter.Eventually.of_forall fun z ↦ hrowNormBound z)
      _ = 4 / 3 := by
        rw [integral_add (integrable_const _) henergy, henergyMean]
        norm_num [μ]
  have hrowSqMajor : Integrable (fun z ↦ 1 + 2 * energy z) μ := by
    simpa [mul_add] using (integrable_const (1 : ℝ)).add (henergy.const_mul 2)
  have hrowSqInt : Integrable (fun z ↦ ‖row z‖ ^ 2) μ := by
    apply hrowSqMajor.mono' (hrowMeas.norm.pow_const 2).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hrowSqBound z
  have hrawSecond : ∫ z, ‖row z‖ ^ 2 ∂μ ≤ 5 / 3 := by
    calc
      ∫ z, ‖row z‖ ^ 2 ∂μ ≤ ∫ z, 1 + 2 * energy z ∂μ :=
        integral_mono_ae hrowSqInt hrowSqMajor
          (Filter.Eventually.of_forall fun z ↦ hrowSqBound z)
      _ = 5 / 3 := by
        rw [integral_add (integrable_const _) (henergy.const_mul 2), integral_const_mul,
          henergyMean]
        norm_num [μ]
  have hcenterMeas : Measurable centered := hrowMeas.sub measurable_const
  have hcenterSqMajor : Integrable
      (fun z ↦ 2 * ‖row z‖ ^ 2 + 2 * ‖mean‖ ^ 2) μ :=
    (hrowSqInt.const_mul 2).add (integrable_const _)
  have hcenterSqBound (z : InitializationCoordinate n r → ℝ) :
      ‖centered z‖ ^ 2 ≤ 2 * ‖row z‖ ^ 2 + 2 * ‖mean‖ ^ 2 := by
    have htriangle : ‖centered z‖ ≤ ‖row z‖ + ‖mean‖ := by
      simpa [centered] using norm_sub_le (row z) mean
    have hsumNonneg : 0 ≤ ‖row z‖ + ‖mean‖ := by positivity
    have hsquares :=
      (sq_le_sq₀ (norm_nonneg _) hsumNonneg).mpr htriangle
    nlinarith [sq_nonneg (‖row z‖ - ‖mean‖), hsquares]
  have hcenterSqInt : Integrable (fun z ↦ ‖centered z‖ ^ 2) μ := by
    apply hcenterSqMajor.mono' (hcenterMeas.norm.pow_const 2).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hcenterSqBound z
  have hcenterSecond :
      ∫ z, ‖centered z‖ ^ 2 ∂μ ≤
        2 * (∫ z, ‖row z‖ ^ 2 ∂μ) + 2 * ‖mean‖ ^ 2 := by
    calc
      ∫ z, ‖centered z‖ ^ 2 ∂μ ≤
          ∫ z, 2 * ‖row z‖ ^ 2 + 2 * ‖mean‖ ^ 2 ∂μ :=
        integral_mono_ae hcenterSqInt hcenterSqMajor
          (Filter.Eventually.of_forall fun z ↦ hcenterSqBound z)
      _ = 2 * (∫ z, ‖row z‖ ^ 2 ∂μ) + 2 * ‖mean‖ ^ 2 := by
        rw [integral_add (hrowSqInt.const_mul 2) (integrable_const _), integral_const_mul]
        simp [μ]
  have hmeanNonneg : 0 ≤ ‖mean‖ := norm_nonneg _
  have hmeanSq : ‖mean‖ ^ 2 ≤ (4 / 3) ^ 2 :=
    (sq_le_sq₀ hmeanNonneg (by norm_num)).mpr hmeanNorm
  have hresult : ∫ z, ‖centered z‖ ^ 2 ∂μ ≤ 2 * (5 / 3) + 2 * (4 / 3) ^ 2 :=
    hcenterSecond.trans (add_le_add (mul_le_mul_of_nonneg_left hrawSecond (by norm_num))
      (mul_le_mul_of_nonneg_left hmeanSq (by norm_num)))
  simpa [μ, centered, deterministicTubeRenewalThreeBlockRowL2Centered] using
    hresult.trans (by norm_num : (2 : ℝ) * (5 / 3) + 2 * (4 / 3) ^ 2 ≤ 8)

/-- All centered row moments satisfy a Bernstein ledger with the sharp
second-moment proxy eight. The fixed exponential tail controls orders `p ≥ 3`;
the separate second-moment estimate supplies the variance term. -/
theorem integrable_norm_pow_and_integral_deterministicTubeRenewalThreeBlockRowL2Centered_le
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    ∀ p, 2 ≤ p →
      Integrable
          (fun z ↦ ‖deterministicTubeRenewalThreeBlockRowL2Centered
            k Theta Psi hTheta hPsi z‖ ^ p)
          (initializationProbabilitySpace n r) ∧
        ∫ z, ‖deterministicTubeRenewalThreeBlockRowL2Centered
            k Theta Psi hTheta hPsi z‖ ^ p
          ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) ≤
            (p.factorial : ℝ) * 8 * (4096 : ℝ) ^ (p - 2) / 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let centered : (InitializationCoordinate n r → ℝ) →
      deterministicTubeRenewalHilbertSchmidtSpace r :=
    deterministicTubeRenewalThreeBlockRowL2Centered k Theta Psi hTheta hPsi
  let K : ℝ := 2 * Real.exp (7 / 4)
  have htail := integrable_exp_norm_deterministicTubeRenewalThreeBlockRowL2Centered
    hr k Theta Psi hTheta hPsi
  have hcenterMeas : Measurable centered := by
    dsimp [centered, deterministicTubeRenewalThreeBlockRowL2Centered]
    exact measurable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowL2
      k Theta Psi hTheta hPsi |>.sub measurable_const
  have hexpData (p : ℕ) :
      Integrable (fun z ↦ ‖centered z‖ ^ p) μ ∧
        ∫ z, ‖centered z‖ ^ p ∂μ ≤ (p.factorial : ℝ) * 8 ^ p * K := by
    have h := integrable_norm_pow_and_integral_le_of_exp_norm μ centered p
      (t := 1 / 8) (K := K) (by norm_num) hcenterMeas.aestronglyMeasurable
      htail.2.2.1 htail.2.2.2
    simpa [K] using h
  have hexpUpper : Real.exp (7 / 4) < 15 := by
    have h := Real.exp_lt_two_add_div_two_sub
      (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num : (7 / 4 : ℝ) < 2)
    norm_num at h
    exact h
  have hK : K ≤ 32 := by
    dsimp [K]
    nlinarith [hexpUpper]
  have hbase : K * (8 : ℝ) ^ 3 ≤ 4 * (4096 : ℝ) := by
    calc
      K * (8 : ℝ) ^ 3 ≤ 32 * 8 ^ 3 :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 4 * (4096 : ℝ) := by norm_num
  have hL : (8 : ℝ) ≤ 4096 := by norm_num
  intro p hp
  by_cases hp2 : p = 2
  · subst p
    refine ⟨(hexpData 2).1, ?_⟩
    have hsecond :=
      integral_norm_sq_deterministicTubeRenewalThreeBlockRowL2Centered_le_eight
        hr k Theta Psi hTheta hPsi
    simpa [μ, centered, deterministicTubeRenewalThreeBlockRowL2Centered] using hsecond
  · have hp3 : 3 ≤ p := by omega
    have hcoeff : K * (8 : ℝ) ^ p ≤ 4 * (4096 : ℝ) ^ (p - 2) := by
      let q : ℕ := p - 3
      have hpq : p = q + 3 := by dsimp [q]; omega
      have hpow : (8 : ℝ) ^ q ≤ (4096 : ℝ) ^ q :=
        pow_le_pow_left₀ (by norm_num) hL q
      calc
        K * (8 : ℝ) ^ p = (K * 8 ^ 3) * 8 ^ q := by rw [hpq, pow_add]; ring
        _ ≤ (4 * (4096 : ℝ)) * 8 ^ q :=
          mul_le_mul_of_nonneg_right hbase (pow_nonneg (by norm_num) _)
        _ ≤ (4 * (4096 : ℝ)) * (4096 : ℝ) ^ q :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 4 * (4096 : ℝ) ^ (p - 2) := by
          rw [show p - 2 = q + 1 by omega, pow_succ]
          ring
    refine ⟨(hexpData p).1, ?_⟩
    calc
      ∫ z, ‖centered z‖ ^ p ∂μ ≤ (p.factorial : ℝ) * 8 ^ p * K :=
        (hexpData p).2
      _ ≤ (p.factorial : ℝ) * (4 * (4096 : ℝ) ^ (p - 2)) :=
        calc
          _ = (p.factorial : ℝ) * (K * (8 : ℝ) ^ p) := by ring
          _ ≤ (p.factorial : ℝ) * (4 * (4096 : ℝ) ^ (p - 2)) :=
            mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ = (p.factorial : ℝ) * 8 * (4096 : ℝ) ^ (p - 2) / 2 := by ring

/-- Uniform one-step Hilbert cosh-MGF bound for the actual centered renewal
row. It is ready to instantiate the finite-product iteration scaffold. -/
theorem integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2Centered_le
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (x : deterministicTubeRenewalHilbertSchmidtSpace r) :
    Integrable
        (fun z ↦ Real.cosh ((1 / 16 : ℝ) *
          ‖x + deterministicTubeRenewalThreeBlockRowL2Centered
            k Theta Psi hTheta hPsi z‖))
        (initializationProbabilitySpace n r) ∧
    ∫ z, Real.cosh ((1 / 16 : ℝ) *
        ‖x + deterministicTubeRenewalThreeBlockRowL2Centered
          k Theta Psi hTheta hPsi z‖)
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) ≤
        Real.cosh ((1 / 16 : ℝ) * ‖x‖) * Real.exp (Real.exp (7 / 4)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let centered : (InitializationCoordinate n r → ℝ) →
      deterministicTubeRenewalHilbertSchmidtSpace r :=
    deterministicTubeRenewalThreeBlockRowL2Centered k Theta Psi hTheta hPsi
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hcenter :=
    integrable_exp_norm_deterministicTubeRenewalThreeBlockRowL2Centered
      hr k Theta Psi hTheta hPsi
  have hcenterMeas : Measurable centered := by
    dsimp [centered, deterministicTubeRenewalThreeBlockRowL2Centered]
    exact measurable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowL2
      k Theta Psi hTheta hPsi |>.sub measurable_const
  have hstep := integrable_and_integral_cosh_norm_add_le_of_exp_norm_bound
    μ centered x (2 * Real.exp (7 / 4)) (by positivity) hcenterMeas
    hcenter.1 hcenter.2.1 hcenter.2.2.1 hcenter.2.2.2
  have hconstant : (2 * Real.exp (7 / 4)) / 2 = Real.exp (7 / 4) := by ring
  rw [hconstant] at hstep
  simpa [μ, centered, deterministicTubeRenewalThreeBlockRowL2Centered] using hstep

/-- Bernstein-form one-step MGF for the actual centered renewal row at an
arbitrary admissible tilt. The quadratic dependence on the tilt is essential
for obtaining concentration at the paper's `n^(-1/2)` scale. -/
theorem integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2Centered_le_of_lt
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) {t : ℝ}
    (ht : 0 ≤ t) (htL : t * 8 < 1)
    (x : deterministicTubeRenewalHilbertSchmidtSpace r) :
    Integrable
        (fun z ↦ Real.cosh (t *
          ‖x + deterministicTubeRenewalThreeBlockRowL2Centered
            k Theta Psi hTheta hPsi z‖))
        (initializationProbabilitySpace n r) ∧
      ∫ z, Real.cosh (t *
          ‖x + deterministicTubeRenewalThreeBlockRowL2Centered
            k Theta Psi hTheta hPsi z‖)
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) ≤
        Real.cosh (t * ‖x‖) *
          Real.exp ((128 * (2 * Real.exp (7 / 4))) * t ^ 2 /
            (2 * (1 - t * 8))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let centered : (InitializationCoordinate n r → ℝ) →
      deterministicTubeRenewalHilbertSchmidtSpace r :=
    deterministicTubeRenewalThreeBlockRowL2Centered k Theta Psi hTheta hPsi
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hcenter :=
    integrable_exp_norm_deterministicTubeRenewalThreeBlockRowL2Centered
      hr k Theta Psi hTheta hPsi
  have hcenterMeas : Measurable centered := by
    dsimp [centered, deterministicTubeRenewalThreeBlockRowL2Centered]
    exact measurable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowL2
      k Theta Psi hTheta hPsi |>.sub measurable_const
  have hstep := integrable_and_integral_cosh_norm_add_le_of_exp_norm_bound_of_lt
    μ centered x (t := t) (K := 2 * Real.exp (7 / 4)) ht htL (by positivity)
    hcenterMeas hcenter.1 hcenter.2.1 hcenter.2.2.1 hcenter.2.2.2
  simpa [μ, centered, deterministicTubeRenewalThreeBlockRowL2Centered] using hstep

/-- A sharper Bernstein MGF for the actual renewal row, using its direct
second-moment bound and all-order moment ledger instead of the coarse
exponential-moment conversion. -/
theorem integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2Centered_le_of_moments
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) {t : ℝ}
    (ht : 0 ≤ t) (ht₈ : t ≤ (1 / 8 : ℝ)) (htL : t * 4096 < 1)
    (x : deterministicTubeRenewalHilbertSchmidtSpace r) :
    Integrable
        (fun z ↦ Real.cosh (t *
          ‖x + deterministicTubeRenewalThreeBlockRowL2Centered
            k Theta Psi hTheta hPsi z‖))
        (initializationProbabilitySpace n r) ∧
      ∫ z, Real.cosh (t *
          ‖x + deterministicTubeRenewalThreeBlockRowL2Centered
            k Theta Psi hTheta hPsi z‖)
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) ≤
        Real.cosh (t * ‖x‖) * Real.exp (8 * t ^ 2 / (2 * (1 - t * 4096))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let centered : (InitializationCoordinate n r → ℝ) →
      deterministicTubeRenewalHilbertSchmidtSpace r :=
    deterministicTubeRenewalThreeBlockRowL2Centered k Theta Psi hTheta hPsi
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hcenter := integrable_exp_norm_deterministicTubeRenewalThreeBlockRowL2Centered
    hr k Theta Psi hTheta hPsi
  have hcenterMeas : Measurable centered := by
    dsimp [centered, deterministicTubeRenewalThreeBlockRowL2Centered]
    exact measurable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowL2
      k Theta Psi hTheta hPsi |>.sub measurable_const
  have hmoment := integrable_norm_pow_and_integral_deterministicTubeRenewalThreeBlockRowL2Centered_le
    hr k Theta Psi hTheta hPsi
  have hstep :=
    integrable_and_integral_cosh_norm_add_le_of_exp_norm_and_moment_bound_of_lt
      μ centered x (t := t) (sigmaSquared := 8) (L := 4096)
      ht ht₈ htL (by norm_num) (by norm_num) hcenterMeas
      hcenter.1 hcenter.2.1 hcenter.2.2.1 hmoment
  simpa [μ, centered, deterministicTubeRenewalThreeBlockRowL2Centered] using hstep

/-- Center a phase/weight pair's Hilbert row by the explicit Gaussian
population row. Under chord separation this agrees with centering by its
initialized-law mean. -/
def deterministicTubeRenewalThreeBlockRowL2PairCentered
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (p : ℝ × (Fin r → ℝ)) : deterministicTubeRenewalHilbertSchmidtSpace r :=
  deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi -
    deterministicTubeRenewalSourceSquareToL2CLM
      (deterministicTubeRenewalThreeBlockPopulationSourceMap
        Theta Psi hTheta hPsi)

/-- The one-step Hilbert cosh-MGF bound transfers from the initialized
environment to the actual complete-row law. The only analytic side condition
is the same positive chord separation used to identify the population mean. -/
theorem integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2PairCentered_le
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) {t : ℝ}
    (ht : 0 ≤ t) (htL : t * 8 < 1)
    (hsep : ∀ xy : deterministicTubeRenewalSourceSquare,
      0 < ∑ i, (Theta xy.1.1 i - Psi xy.2.1 i) ^ 2)
    (x : deterministicTubeRenewalHilbertSchmidtSpace r) :
    Integrable
        (fun p ↦ Real.cosh (t *
          ‖x + deterministicTubeRenewalThreeBlockRowL2PairCentered
            Theta Psi hTheta hPsi p‖))
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (initializationOuterFeatureRowPair n r k)) ∧
      ∫ p, Real.cosh (t *
        ‖x + deterministicTubeRenewalThreeBlockRowL2PairCentered
          Theta Psi hTheta hPsi p‖)
        ∂((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (initializationOuterFeatureRowPair n r k)) ≤
        Real.cosh (t * ‖x‖) *
          Real.exp ((128 * (2 * Real.exp (7 / 4))) * t ^ 2 /
            (2 * (1 - t * 8))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let pair : (InitializationCoordinate n r → ℝ) → ℝ × (Fin r → ℝ) :=
    initializationOuterFeatureRowPair n r k
  let ν : Measure (ℝ × (Fin r → ℝ)) := μ.map pair
  let f : (ℝ × (Fin r → ℝ)) → ℝ := fun p ↦
    Real.cosh (t *
      ‖x + deterministicTubeRenewalThreeBlockRowL2PairCentered
        Theta Psi hTheta hPsi p‖)
  have hpair : Measurable pair := by
    dsimp [pair]
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)
  have hcenter : Measurable
      (deterministicTubeRenewalThreeBlockRowL2PairCentered
        Theta Psi hTheta hPsi) := by
    exact (continuous_deterministicTubeRenewalThreeBlockRowL2
      Theta Psi hTheta hPsi).measurable.sub measurable_const
  have hf : Measurable f := by
    dsimp [f]
    exact Real.continuous_cosh.measurable.comp
      (measurable_const.mul
        (continuous_norm.measurable.comp
          (measurable_const.add hcenter)))
  have hmean :=
    integral_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowL2_eq_population
      hr k Theta Psi hTheta hPsi hsep
  have hcenterComp (z : InitializationCoordinate n r → ℝ) :
      deterministicTubeRenewalThreeBlockRowL2PairCentered
          Theta Psi hTheta hPsi (pair z) =
        deterministicTubeRenewalThreeBlockRowL2Centered
          k Theta Psi hTheta hPsi z := by
    dsimp [deterministicTubeRenewalThreeBlockRowL2PairCentered,
      deterministicTubeRenewalThreeBlockRowL2Centered, pair]
    rw [← hmean]
  have hstep :=
    integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2Centered_le_of_lt
      hr k Theta Psi hTheta hPsi ht htL x
  have hcompInt : Integrable (fun z ↦ f (pair z)) μ := by
    have hcompEq : (fun z ↦ f (pair z)) = fun z ↦
        Real.cosh (t *
          ‖x + deterministicTubeRenewalThreeBlockRowL2Centered
            k Theta Psi hTheta hPsi z‖) := by
      funext z
      simp only [f]
      rw [← hcenterComp z]
    rw [hcompEq]
    simpa [μ] using hstep.1
  have htargetInt : Integrable f ν := by
    apply (integrable_map_measure hf.aestronglyMeasurable hpair.aemeasurable).2
    simpa [ν, Function.comp_def] using hcompInt
  have hmap : ∫ p, f p ∂ν = ∫ z, f (pair z) ∂μ :=
    MeasureTheory.integral_map hpair.aemeasurable hf.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · simpa [f, ν, μ, pair] using htargetInt
  · calc
      ∫ p, f p ∂ν = ∫ z, f (pair z) ∂μ := hmap
      _ = ∫ z, Real.cosh (t *
            ‖x + deterministicTubeRenewalThreeBlockRowL2Centered
              k Theta Psi hTheta hPsi z‖) ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          rw [← hcenterComp z]
      _ ≤ Real.cosh (t * ‖x‖) *
            Real.exp ((128 * (2 * Real.exp (7 / 4))) * t ^ 2 /
              (2 * (1 - t * 8))) := by
          simpa [μ] using hstep.2

/-- Finite-product Hilbert concentration for the independent complete
phase/weight rows, centered at their exact Gaussian population fields. This
is the paper's `lem: Bern` estimate for one fixed separated tube point. -/
theorem hilbertBernstein_coshNormSum_deterministicTubeRenewalRowPair_pi_bound
    {n r : ℕ} (hr : r ≠ 0) (Theta Psi : ℝ → Fin r → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (htL : t * 8 < 1)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (hsep : ∀ xy : deterministicTubeRenewalSourceSquare,
      0 < ∑ i, (Theta xy.1.1 i - Psi xy.2.1 i) ^ 2) :
    let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    let Y : Fin n → (ℝ × (Fin r → ℝ)) → deterministicTubeRenewalHilbertSchmidtSpace r :=
      fun k p ↦ deterministicTubeRenewalThreeBlockRowL2PairCentered
        Theta Psi hTheta hPsi p
    Integrable (hilbertBernsteinCoshNormSum t Y) (Measure.pi μ) ∧
      ∫ ω, hilbertBernsteinCoshNormSum t Y ω ∂(Measure.pi μ) ≤
        ∏ _ : Fin n,
          Real.exp ((128 * (2 * Real.exp (7 / 4))) * t ^ 2 /
            (2 * (1 - t * 8))) := by
  dsimp
  let source : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    source.map (initializationOuterFeatureRowPair n r k)
  let Y : Fin n → (ℝ × (Fin r → ℝ)) → deterministicTubeRenewalHilbertSchmidtSpace r :=
    fun k p ↦ deterministicTubeRenewalThreeBlockRowL2PairCentered
      Theta Psi hTheta hPsi p
  let c : Fin n → ℝ := fun _ ↦
    Real.exp ((128 * (2 * Real.exp (7 / 4))) * t ^ 2 /
      (2 * (1 - t * 8)))
  have hsource : IsProbabilityMeasure source := by
    dsimp [source]
    infer_instance
  have hμ : ∀ k, IsProbabilityMeasure (μ k) := by
    intro k
    exact Measure.isProbabilityMeasure_map
      (initialization_outerFeatureRowPair_hasLaw n r k).aemeasurable
  have hY : ∀ k, Measurable (Y k) := by
    intro k
    dsimp [Y]
    exact (continuous_deterministicTubeRenewalThreeBlockRowL2
      Theta Psi hTheta hPsi).measurable.sub measurable_const
  have hc : ∀ k, 0 ≤ c k := by
    intro k
    dsimp [c]
    positivity
  have hstepInt : ∀ k x, Integrable
      (fun p ↦ Real.cosh (t * ‖x + Y k p‖)) (μ k) := by
    intro k x
    simpa [Y, μ, source] using
      (integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2PairCentered_le
        hr k Theta Psi hTheta hPsi ht htL hsep x).1
  have hstep : ∀ k x,
      ∫ p, Real.cosh (t * ‖x + Y k p‖) ∂(μ k) ≤
        c k * Real.cosh (t * ‖x‖) := by
    intro k x
    have h :=
      (integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2PairCentered_le
        hr k Theta Psi hTheta hPsi ht htL hsep x).2
    simpa [Y, μ, source, c, mul_comm] using h
  exact hilbertBernstein_coshNormSum_pi_integrable_and_bound
    n μ Y c t hμ ht hY hc hstepInt hstep

/-- The fixed-curve Hilbert MGF bound holds under the actual initialized
outer-row array law, by reusing its proved finite-product row-pair law. -/
theorem integrable_and_integral_coshNormSum_deterministicTubeRenewalRowPair_initialization_bound
    {n r : ℕ} (hr : r ≠ 0) (Theta Psi : ℝ → Fin r → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (htL : t * 8 < 1)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (hsep : ∀ xy : deterministicTubeRenewalSourceSquare,
      0 < ∑ i, (Theta xy.1.1 i - Psi xy.2.1 i) ^ 2) :
    let Y : Fin n → (ℝ × (Fin r → ℝ)) → deterministicTubeRenewalHilbertSchmidtSpace r :=
      fun k p ↦ deterministicTubeRenewalThreeBlockRowL2PairCentered
        Theta Psi hTheta hPsi p
    Integrable (hilbertBernsteinCoshNormSum t Y)
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureMatrix n r)) ∧
      ∫ rows, hilbertBernsteinCoshNormSum t Y rows
        ∂((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (initializationOuterFeatureMatrix n r)) ≤
        Real.exp (((n : ℝ) * (128 * (2 * Real.exp (7 / 4))) * t ^ 2) /
          (2 * (1 - t * 8))) := by
  dsimp
  rw [initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
  obtain ⟨hIntegrable, hBound⟩ :=
    hilbertBernstein_coshNormSum_deterministicTubeRenewalRowPair_pi_bound
      hr Theta Psi ht htL hTheta hPsi hsep
  refine ⟨hIntegrable, ?_⟩
  calc
    ∫ rows, hilbertBernsteinCoshNormSum t
        (fun k p ↦ deterministicTubeRenewalThreeBlockRowL2PairCentered
          Theta Psi hTheta hPsi p) rows
        ∂(Measure.pi fun k ↦
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).map
              (initializationOuterFeatureRowPair n r k)) ≤
      ∏ _ : Fin n,
        Real.exp ((128 * (2 * Real.exp (7 / 4))) * t ^ 2 /
          (2 * (1 - t * 8))) := hBound
    _ = Real.exp (((n : ℝ) * (128 * (2 * Real.exp (7 / 4))) * t ^ 2) /
        (2 * (1 - t * 8))) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- Fixed-curve Bernstein tail for the actual initialized outer-row array.
This is the one-net-point probability estimate used in Step 2 of
`lem: deterministic tube renewal`. -/
theorem measureReal_norm_ge_le_deterministicTubeRenewalRowPair
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (hsep : ∀ xy : deterministicTubeRenewalSourceSquare,
      0 < ∑ i, (Theta xy.1.1 i - Psi xy.2.1 i) ^ 2)
    (x : ℝ) (hx : 0 < x) :
    let ν : Measure (Fin n → ℝ × (Fin r → ℝ)) :=
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureMatrix n r)
    let Y : Fin n → (ℝ × (Fin r → ℝ)) → deterministicTubeRenewalHilbertSchmidtSpace r :=
      fun k p ↦ deterministicTubeRenewalThreeBlockRowL2PairCentered
        Theta Psi hTheta hPsi p
    let S : (Fin n → ℝ × (Fin r → ℝ)) → deterministicTubeRenewalHilbertSchmidtSpace r :=
      fun rows ↦ ∑ k, Y k (rows k)
    ν.real {rows | hilbertBernsteinRadius
      ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤ ‖S rows‖} ≤
      2 * Real.exp (-x) := by
  dsimp
  let ν : Measure (Fin n → ℝ × (Fin r → ℝ)) :=
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureMatrix n r)
  let Y : Fin n → (ℝ × (Fin r → ℝ)) → deterministicTubeRenewalHilbertSchmidtSpace r :=
    fun k p ↦ deterministicTubeRenewalThreeBlockRowL2PairCentered
      Theta Psi hTheta hPsi p
  let S : (Fin n → ℝ × (Fin r → ℝ)) → deterministicTubeRenewalHilbertSchmidtSpace r :=
    fun rows ↦ ∑ k, Y k (rows k)
  let sigmaSquared : ℝ := (n : ℝ) * (128 * (2 * Real.exp (7 / 4)))
  let u : ℝ := hilbertBernsteinRadius sigmaSquared 8 x
  let t : ℝ := hilbertBernsteinTilt sigmaSquared 8 x
  have hν : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map
      (measurable_initializationOuterFeatureMatrix n r).aemeasurable
  have hsigma : 0 < sigmaSquared := by
    dsimp [sigmaSquared]
    exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (by positivity)
  have hu : 0 < u := by
    dsimp [u, hilbertBernsteinRadius]
    positivity
  have hden : 0 < sigmaSquared + 8 * u := by positivity
  have ht : 0 < t := by
    dsimp [t, hilbertBernsteinTilt]
    exact div_pos hu hden
  have htL : t * 8 < 1 := by
    have hteq : t = u / (sigmaSquared + 8 * u) := by rfl
    rw [hteq, div_mul_eq_mul_div]
    apply (div_lt_one hden).2
    linarith [hsigma]
  have hrow :=
    integrable_and_integral_coshNormSum_deterministicTubeRenewalRowPair_initialization_bound
      (n := n) hr Theta Psi ht.le htL hTheta hPsi hsep
  have hCosh : Integrable (fun rows ↦ Real.cosh (t * ‖S rows‖)) ν := by
    change Integrable (hilbertBernsteinCoshNormSum t Y) ν
    exact hrow.1
  have hMgf :
      ∫ rows, Real.cosh (t * ‖S rows‖) ∂ν ≤
        Real.exp (sigmaSquared * t ^ 2 / (2 * (1 - t * 8))) := by
    change (∫ rows, hilbertBernsteinCoshNormSum t Y rows ∂ν) ≤
      Real.exp (sigmaSquared * t ^ 2 / (2 * (1 - t * 8)))
    simpa [sigmaSquared, mul_assoc] using hrow.2
  simpa [S, Y, sigmaSquared] using
    measureReal_norm_ge_le_of_cosh_mgf_bernstein ν S hsigma (by norm_num) hx
      hCosh hMgf

/-- A finite deterministic family of separated curve pairs pays only the
union-bound factor over the fixed-curve Hilbert tail. This is the concentration
step used before selecting an adaptive curve from a deterministic net. -/
theorem measureReal_iUnion_norm_ge_le_deterministicTubeRenewalRowPair
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (hn : n ≠ 0) (hr : r ≠ 0)
    (Theta Psi : ι → ℝ → Fin r → ℝ)
    (hTheta : ∀ i, Continuous (Theta i)) (hPsi : ∀ i, Continuous (Psi i))
    (hsep : ∀ i, ∀ xy : deterministicTubeRenewalSourceSquare,
      0 < ∑ j, (Theta i xy.1.1 j - Psi i xy.2.1 j) ^ 2)
    (x : ℝ) (hx : 0 < x) :
    let ν : Measure (Fin n → ℝ × (Fin r → ℝ)) :=
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureMatrix n r)
    ν.real (⋃ i, {rows | hilbertBernsteinRadius
      ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤
        ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairCentered
          (Theta i) (Psi i) (hTheta i) (hPsi i) (rows k)‖}) ≤
      Fintype.card ι * (2 * Real.exp (-x)) := by
  dsimp
  let ν : Measure (Fin n → ℝ × (Fin r → ℝ)) :=
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureMatrix n r)
  calc
    ν.real (⋃ i, {rows | hilbertBernsteinRadius
        ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤
          ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairCentered
            (Theta i) (Psi i) (hTheta i) (hPsi i) (rows k)‖}) ≤
      ∑ i, ν.real {rows | hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤
            ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairCentered
              (Theta i) (Psi i) (hTheta i) (hPsi i) (rows k)‖} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, 2 * Real.exp (-x) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [ν] using
        measureReal_norm_ge_le_deterministicTubeRenewalRowPair
          (n := n) (r := r) hn hr (Theta i) (Psi i) (hTheta i) (hPsi i)
            (hsep i) x hx
    _ = Fintype.card ι * (2 * Real.exp (-x)) := by simp

/-- The exact Bochner mean of a fixed curve's row under its complete phase
and weight law. Unlike the explicit Gaussian formula, this definition needs
no chord-separation hypothesis. -/
noncomputable def deterministicTubeRenewalThreeBlockRowL2PairMean
    {n r : ℕ} (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    deterministicTubeRenewalHilbertSchmidtSpace r :=
  ∫ z, deterministicTubeRenewalThreeBlockRowL2 Theta Psi
    (initializationOuterFeatureRowPair n r k z) hTheta hPsi
    ∂(initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))

private theorem opNorm_deterministicTubeRenewalSourceSquareToL2CLM_le_one
    {r : ℕ} :
    ‖deterministicTubeRenewalSourceSquareToL2CLM (r := r)‖ ≤ 1 := by
  let μ := normalizedIntervalMeasure.prod normalizedIntervalMeasure
  let fiber := deterministicTubeRenewalFiber r
  have : IsProbabilityMeasure μ := by infer_instance
  let iso := ContinuousMap.linearIsometryBoundedOfCompact
    deterministicTubeRenewalSourceSquare fiber ℝ
  have hmeasure : measureUnivNNReal μ = 1 := by
    simp [measureUnivNNReal]
  have hLp :
      ‖(BoundedContinuousFunction.toLp 2 μ ℝ :
        (ℝ × ℝ →ᵇ fiber) →L[ℝ] Lp fiber 2 μ)‖ ≤ 1 := by
    simpa [μ, hmeasure] using
      (BoundedContinuousFunction.toLp_norm_le
        (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ))
  have hclamp :
      ‖BoundedContinuousFunction.compContinuousCLM fiber ℝ
        deterministicTubeRenewalSourceSquareClamp‖ ≤ 1 :=
    BoundedContinuousFunction.norm_compContinuousCLM_le_one _
  have hiso : ‖iso.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
    exact iso.toLinearIsometry.norm_toContinuousLinearMap_le
  have hext : ‖deterministicTubeRenewalSourceSquareExtensionCLM (r := r)‖ ≤ 1 := by
    dsimp only [deterministicTubeRenewalSourceSquareExtensionCLM]
    calc
      _ ≤ ‖BoundedContinuousFunction.compContinuousCLM fiber ℝ
          deterministicTubeRenewalSourceSquareClamp‖ *
          ‖iso.toContinuousLinearEquiv.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 := by
        exact (mul_le_mul hclamp hiso (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [deterministicTubeRenewalSourceSquareToL2CLM]
  calc
    _ ≤ ‖(BoundedContinuousFunction.toLp 2 μ ℝ :
        (ℝ × ℝ →ᵇ fiber) →L[ℝ] Lp fiber 2 μ)‖ *
        ‖deterministicTubeRenewalSourceSquareExtensionCLM (r := r)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 := by
      exact (mul_le_mul hLp hext
        (norm_nonneg (deterministicTubeRenewalSourceSquareExtensionCLM (r := r)))
        (by norm_num : 0 ≤ (1 : ℝ))).trans_eq (by ring)

/-- Under the renewal separation margin, the exact initialized row mean is
the three-block Gaussian population field and has Hilbert norm at most
`3 * n⁻²¹`. -/
theorem norm_deterministicTubeRenewalThreeBlockRowL2PairMean_le_renewal_envelope
    {n r : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0) (k : Fin n)
    (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (hsep : ∀ xy : deterministicTubeRenewalSourceSquare,
      0 < ∑ i, (Theta xy.1.1 i - Psi xy.2.1 i) ^ 2)
    (hprefactor : ∀ xy : deterministicTubeRenewalSourceSquare,
      (outerWeightVariance r : ℝ) *
        Real.sqrt (∑ i, (Theta xy.1.1 i - Psi xy.2.1 i) ^ 2) / 2 ≤ (n : ℝ) ^ 2)
    (hmargin : ∀ xy : deterministicTubeRenewalSourceSquare,
      5000 * Real.log n ≤
        216 * ((outerWeightVariance r : ℝ) *
          ∑ i, (Theta xy.1.1 i - Psi xy.2.1 i) ^ 2 / 2)) :
    ‖deterministicTubeRenewalThreeBlockRowL2PairMean
        k Theta Psi hTheta hPsi‖ ≤ 3 * Real.exp (-21 * Real.log n) := by
  let population := deterministicTubeRenewalThreeBlockPopulationSourceMap
    Theta Psi hTheta hPsi
  have hpopulation : ‖population‖ ≤ 3 * Real.exp (-21 * Real.log n) := by
    apply (ContinuousMap.norm_le population (by positivity)).2
    intro xy
    exact norm_deterministicTubeRenewalThreeBlockPopulationValue_le_renewal_envelope
      hn (Theta xy.1.1) (Psi xy.2.1) (hprefactor xy) (hmargin xy)
  have hmean :
      deterministicTubeRenewalThreeBlockRowL2PairMean
          k Theta Psi hTheta hPsi =
        deterministicTubeRenewalSourceSquareToL2CLM population := by
    simpa [population, deterministicTubeRenewalThreeBlockRowL2PairMean] using
      integral_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowL2_eq_population
        hr k Theta Psi hTheta hPsi hsep
  rw [hmean]
  calc
    ‖deterministicTubeRenewalSourceSquareToL2CLM population‖ ≤
        ‖deterministicTubeRenewalSourceSquareToL2CLM‖ * ‖population‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (3 * Real.exp (-21 * Real.log n)) :=
      mul_le_mul (opNorm_deterministicTubeRenewalSourceSquareToL2CLM_le_one)
        hpopulation (norm_nonneg _) (by positivity)
    _ = 3 * Real.exp (-21 * Real.log n) := by ring

/-- Center a deterministic phase/weight row by its actual initialized-law
mean, so the concentration input applies even to net centers with zero chord. -/
noncomputable def deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
    {n r : ℕ} (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (p : ℝ × (Fin r → ℝ)) : deterministicTubeRenewalHilbertSchmidtSpace r :=
  deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi -
    deterministicTubeRenewalThreeBlockRowL2PairMean
      k Theta Psi hTheta hPsi

/-- The initialized-law mean moves at most thirteen row scales under a
uniform coordinate perturbation of the two curves. The estimate uses only
the first moment of outer-row energy and holds even for zero-chord net centers. -/
theorem norm_deterministicTubeRenewalThreeBlockRowL2PairMean_sub_le
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n)
    (Theta Theta' Psi Psi' : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hTheta' : Continuous Theta')
    (hPsi : Continuous Psi) (hPsi' : Continuous Psi')
    {deltaTheta deltaPsi : ℝ} (hdeltaTheta : 0 ≤ deltaTheta)
    (hdeltaPsi : 0 ≤ deltaPsi)
    (hThetaClose : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |Theta x i - Theta' x i| ≤ deltaTheta)
    (hPsiClose : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |Psi y i - Psi' y i| ≤ deltaPsi) :
    ‖deterministicTubeRenewalThreeBlockRowL2PairMean
        k Theta Psi hTheta hPsi -
      deterministicTubeRenewalThreeBlockRowL2PairMean
        k Theta' Psi' hTheta' hPsi'‖ ≤
      13 * (r : ℝ) * (deltaTheta + deltaPsi) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ :=
    fun z ↦ ∑ i : Fin r, z (.outerWeight k i)
        ^ 2
  let L := (r : ℝ) * (deltaTheta + deltaPsi)
  let F : (InitializationCoordinate n r → ℝ) →
      deterministicTubeRenewalHilbertSchmidtSpace r :=
    fun z ↦ deterministicTubeRenewalThreeBlockRowL2 Theta Psi
      (initializationOuterFeatureRowPair n r k z) hTheta hPsi
  let G : (InitializationCoordinate n r → ℝ) →
      deterministicTubeRenewalHilbertSchmidtSpace r :=
    fun z ↦ deterministicTubeRenewalThreeBlockRowL2 Theta' Psi'
      (initializationOuterFeatureRowPair n r k z) hTheta' hPsi'
  let weights : (InitializationCoordinate n r → ℝ) → Fin r → ℝ :=
    fun z ↦ initializationOuterWeightRowVector n r k z
  let w : (InitializationCoordinate n r → ℝ) → EuclideanSpace ℝ (Fin r) :=
    fun z ↦ WithLp.toLp 2 (weights z)
  have hL : 0 ≤ L := by positivity
  have henergy : Integrable energy μ := by
    simpa [energy, μ] using
      initializationOuterWeightRowEnergy_integrable_pow n r hr k 1
  have henergyMean : ∫ z, energy z ∂μ ≤ 4 := by
    have h := initializationOuterWeightRowEnergy_integral_pow_le_factorial_mul_pow
      n r hr k 1
    norm_num [energy, μ] at h ⊢
    exact h
  have hFsource :=
    integrable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowSourceMap
      hr k Theta Psi hTheta hPsi
  have hGsource :=
    integrable_initializationOuterFeatureRowPair_deterministicTubeRenewalThreeBlockRowSourceMap
      hr k Theta' Psi' hTheta' hPsi'
  have hFint : Integrable F μ := by
    have hcomp := deterministicTubeRenewalSourceSquareToL2CLM.integrable_comp hFsource
    refine hcomp.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    exact deterministicTubeRenewalSourceSquareToL2_eq_rowL2
      Theta Psi (initializationOuterFeatureRowPair n r k z) hTheta hPsi
  have hGint : Integrable G μ := by
    have hcomp := deterministicTubeRenewalSourceSquareToL2CLM.integrable_comp hGsource
    refine hcomp.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    exact deterministicTubeRenewalSourceSquareToL2_eq_rowL2
      Theta' Psi' (initializationOuterFeatureRowPair n r k z) hTheta' hPsi'
  have hmeanDiff :
      deterministicTubeRenewalThreeBlockRowL2PairMean
          k Theta Psi hTheta hPsi -
        deterministicTubeRenewalThreeBlockRowL2PairMean
          k Theta' Psi' hTheta' hPsi' =
        ∫ z, F z - G z ∂μ := by
    change (∫ z, F z ∂μ) - (∫ z, G z ∂μ) = _
    exact (integral_sub hFint hGint).symm
  have henergyEq (z : InitializationCoordinate n r → ℝ) :
      energy z = ‖w z‖ ^ 2 := by
    simpa [energy, w, weights, initializationOuterWeightRowVector] using
      (EuclideanSpace.real_norm_sq_eq (w z)).symm
  have hweight (z : InitializationCoordinate n r → ℝ) :
      ‖w z‖ ≤ 1 + energy z := by
    have hw := norm_nonneg (w z)
    nlinarith [sq_nonneg (‖w z‖ - (1 / 2 : ℝ)), henergyEq z]
  have hpoint (z : InitializationCoordinate n r → ℝ) :
      ‖F z - G z‖ ≤ L + 3 * L * energy z := by
    have hcoef : ‖w z‖ * (1 + 2 * ‖w z‖) ≤ 1 + 3 * energy z := by
      calc
        ‖w z‖ * (1 + 2 * ‖w z‖) = ‖w z‖ + 2 * ‖w z‖ ^ 2 := by ring
        _ = ‖w z‖ + 2 * energy z := by rw [← henergyEq z]
        _ ≤ 1 + energy z + 2 * energy z :=
          by simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_right (hweight z) (2 * energy z)
        _ = 1 + 3 * energy z := by ring
    have hrow := norm_deterministicTubeRenewalThreeBlockRowL2_sub_le
      Theta Theta' Psi Psi' (initializationOuterFeatureRowPair n r k z)
      hTheta hTheta' hPsi hPsi' hdeltaTheta hdeltaPsi hThetaClose hPsiClose
    calc
      ‖F z - G z‖ ≤
          (r : ℝ) * ‖w z‖ * (1 + 2 * ‖w z‖) *
            (deltaTheta + deltaPsi) := by
              simpa [F, G, w, weights, initializationOuterFeatureRowPair] using hrow
      _ = L * (‖w z‖ * (1 + 2 * ‖w z‖)) := by dsimp [L]; ring
      _ ≤ L * (1 + 3 * energy z) :=
        mul_le_mul_of_nonneg_left hcoef hL
      _ = L + 3 * L * energy z := by ring
  have hmajor : Integrable (fun z ↦ L + 3 * L * energy z) μ := by
    have hconst : Integrable (fun _ : InitializationCoordinate n r → ℝ ↦ L) μ :=
      integrable_const _
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hconst.add (henergy.const_mul (3 * L))
  have hmajorMean : ∫ z, (L + 3 * L * energy z) ∂μ ≤ 13 * L := by
    have hEq : ∫ z, (L + 3 * L * energy z) ∂μ =
        L + 3 * L * ∫ z, energy z ∂μ := by
      have hscale : ∫ z, (3 * L) * energy z ∂μ =
          (3 * L) * ∫ z, energy z ∂μ := integral_const_mul (3 * L) energy
      calc
        _ = ∫ z, L ∂μ + ∫ z, (3 * L) * energy z ∂μ := by
          rw [integral_add (integrable_const _) (henergy.const_mul (3 * L))]
        _ = L + 3 * L * ∫ z, energy z ∂μ := by
          rw [integral_const, hscale]
          simp [μ]
    rw [hEq]
    calc
      L + 3 * L * ∫ z, energy z ∂μ ≤ L + 3 * L * 4 := by
        simpa [add_comm] using add_le_add_left
          (mul_le_mul_of_nonneg_left henergyMean
            (show 0 ≤ 3 * L by positivity)) L
      _ = 13 * L := by ring
  have hdiffInt : Integrable (fun z ↦ F z - G z) μ := hFint.sub hGint
  rw [hmeanDiff]
  calc
    ‖∫ z, F z - G z ∂μ‖ ≤ ∫ z, ‖F z - G z‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, (L + 3 * L * energy z) ∂μ :=
      integral_mono_ae hdiffInt.norm hmajor
        (Filter.Eventually.of_forall hpoint)
    _ ≤ 13 * L := hmajorMean
    _ = 13 * (r : ℝ) * (deltaTheta + deltaPsi) := by dsimp [L]; ring

/-- Any row whose weight-vector norm is at most one has an actual-mean-centered
Lipschitz constant sixteen times the row scale. -/
theorem norm_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_sub_le_of_weight_norm
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n)
    (Theta Theta' Psi Psi' : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hTheta' : Continuous Theta')
    (hPsi : Continuous Psi) (hPsi' : Continuous Psi')
    {deltaTheta deltaPsi : ℝ} (hdeltaTheta : 0 ≤ deltaTheta)
    (hdeltaPsi : 0 ≤ deltaPsi)
    (hThetaClose : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |Theta x i - Theta' x i| ≤ deltaTheta)
    (hPsiClose : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |Psi y i - Psi' y i| ≤ deltaPsi)
    (p : ℝ × (Fin r → ℝ))
    (hweight : ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖ ≤ 1) :
    ‖deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k Theta Psi hTheta hPsi p -
      deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k Theta' Psi' hTheta' hPsi' p‖ ≤
      16 * (r : ℝ) * (deltaTheta + deltaPsi) := by
  let w : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 p.2
  let L := (r : ℝ) * (deltaTheta + deltaPsi)
  have hL : 0 ≤ L := by positivity
  have hsample :
      ‖deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi -
        deterministicTubeRenewalThreeBlockRowL2 Theta' Psi' p hTheta' hPsi'‖ ≤ 3 * L := by
    have hrow := norm_deterministicTubeRenewalThreeBlockRowL2_sub_le
      Theta Theta' Psi Psi' p hTheta hTheta' hPsi hPsi' hdeltaTheta hdeltaPsi
      hThetaClose hPsiClose
    have hcoef : ‖w‖ * (1 + 2 * ‖w‖) ≤ 3 := by
      have hsq : ‖w‖ ^ 2 ≤ 1 := by
        nlinarith [hweight, norm_nonneg w]
      nlinarith [hweight, hsq]
    calc
      _ ≤ (r : ℝ) * ‖w‖ * (1 + 2 * ‖w‖) *
          (deltaTheta + deltaPsi) := by simpa [w] using hrow
      _ = L * (‖w‖ * (1 + 2 * ‖w‖)) := by dsimp [L]; ring
      _ ≤ L * 3 := mul_le_mul_of_nonneg_left hcoef hL
      _ = 3 * L := by ring
  have hmean :
      ‖deterministicTubeRenewalThreeBlockRowL2PairMean k Theta Psi hTheta hPsi -
        deterministicTubeRenewalThreeBlockRowL2PairMean k Theta' Psi' hTheta' hPsi'‖ ≤
        13 * L := by
    simpa [L, mul_assoc] using
      norm_deterministicTubeRenewalThreeBlockRowL2PairMean_sub_le
        (n := n) (r := r) hr k Theta Theta' Psi Psi' hTheta hTheta' hPsi hPsi'
        hdeltaTheta hdeltaPsi hThetaClose hPsiClose
  change ‖(deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi -
      deterministicTubeRenewalThreeBlockRowL2PairMean k Theta Psi hTheta hPsi) -
    (deterministicTubeRenewalThreeBlockRowL2 Theta' Psi' p hTheta' hPsi' -
      deterministicTubeRenewalThreeBlockRowL2PairMean k Theta' Psi' hTheta' hPsi')‖ ≤ _
  calc
    _ = ‖(deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi -
        deterministicTubeRenewalThreeBlockRowL2 Theta' Psi' p hTheta' hPsi') -
        (deterministicTubeRenewalThreeBlockRowL2PairMean k Theta Psi hTheta hPsi -
          deterministicTubeRenewalThreeBlockRowL2PairMean k Theta' Psi' hTheta' hPsi')‖ := by
            congr 1
            abel
    _ ≤ ‖deterministicTubeRenewalThreeBlockRowL2 Theta Psi p hTheta hPsi -
        deterministicTubeRenewalThreeBlockRowL2 Theta' Psi' p hTheta' hPsi'‖ +
        ‖deterministicTubeRenewalThreeBlockRowL2PairMean k Theta Psi hTheta hPsi -
          deterministicTubeRenewalThreeBlockRowL2PairMean k Theta' Psi' hTheta' hPsi'‖ :=
        norm_sub_le _ _
    _ ≤ 3 * L + 13 * L := add_le_add hsample hmean
    _ = 16 * (r : ℝ) * (deltaTheta + deltaPsi) := by dsimp [L]; ring

/-- The initialized row-energy good event supplies the weight-norm hypothesis
for the deterministic centered-row interpolation bound. -/
theorem norm_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_sub_le_of_goodEvent
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n)
    (Theta Theta' Psi Psi' : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hTheta' : Continuous Theta')
    (hPsi : Continuous Psi) (hPsi' : Continuous Psi')
    {deltaTheta deltaPsi : ℝ} (hdeltaTheta : 0 ≤ deltaTheta)
    (hdeltaPsi : 0 ≤ deltaPsi)
    (hThetaClose : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |Theta x i - Theta' x i| ≤ deltaTheta)
    (hPsiClose : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |Psi y i - Psi' y i| ≤ deltaPsi)
    (z : InitializationCoordinate n r → ℝ)
    (hgood : z ∈ initializationOuterRowFourthConcreteGoodEvent n r) :
    ‖deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k Theta Psi hTheta hPsi (initializationOuterFeatureRowPair n r k z) -
      deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k Theta' Psi' hTheta' hPsi' (initializationOuterFeatureRowPair n r k z)‖ ≤
      16 * (r : ℝ) * (deltaTheta + deltaPsi) := by
  let p := initializationOuterFeatureRowPair n r k z
  have hnormSq :
      ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖ ^ 2 =
        ∑ i : Fin r, z (.outerWeight k i) ^ 2 := by
    simpa [p, initializationOuterFeatureRowPair, initializationOuterWeightRowVector] using
      EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))
  have hweight : ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))‖ ^ 2 ≤ 1 := by
      rw [hnormSq]
      exact hgood.1 k
    nlinarith [hsq, norm_nonneg (WithLp.toLp 2 p.2 : EuclideanSpace ℝ (Fin r))]
  exact norm_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_sub_le_of_weight_norm
    hr k Theta Theta' Psi Psi' hTheta hTheta' hPsi hPsi' hdeltaTheta hdeltaPsi
    hThetaClose hPsiClose p hweight

/-- The actual-mean-centered row transfers the one-step Bernstein MGF to the
complete phase/weight pair law without requiring chord separation. -/
theorem integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_le
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) {t : ℝ}
    (ht : 0 ≤ t) (htL : t * 8 < 1)
    (x : deterministicTubeRenewalHilbertSchmidtSpace r) :
    let ν : Measure (ℝ × (Fin r → ℝ)) :=
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    Integrable
        (fun p ↦ Real.cosh (t *
          ‖x + deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
            k Theta Psi hTheta hPsi p‖)) ν ∧
      ∫ p, Real.cosh (t *
        ‖x + deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
          k Theta Psi hTheta hPsi p‖) ∂ν ≤
        Real.cosh (t * ‖x‖) *
          Real.exp ((128 * (2 * Real.exp (7 / 4))) * t ^ 2 /
            (2 * (1 - t * 8))) := by
  dsimp
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let pair : (InitializationCoordinate n r → ℝ) → ℝ × (Fin r → ℝ) :=
    initializationOuterFeatureRowPair n r k
  let ν : Measure (ℝ × (Fin r → ℝ)) := μ.map pair
  let centered : (ℝ × (Fin r → ℝ)) →
      deterministicTubeRenewalHilbertSchmidtSpace r :=
    deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
      k Theta Psi hTheta hPsi
  let f : (ℝ × (Fin r → ℝ)) → ℝ := fun p ↦
    Real.cosh (t * ‖x + centered p‖)
  have hpair : Measurable pair := by
    dsimp [pair]
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)
  have hcenter : Measurable centered := by
    dsimp [centered, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered]
    exact (continuous_deterministicTubeRenewalThreeBlockRowL2
      Theta Psi hTheta hPsi).measurable.sub measurable_const
  have hf : Measurable f := by
    dsimp [f]
    exact Real.continuous_cosh.measurable.comp
      (measurable_const.mul
        (continuous_norm.measurable.comp (measurable_const.add hcenter)))
  have hcenterComp (z : InitializationCoordinate n r → ℝ) :
      centered (pair z) = deterministicTubeRenewalThreeBlockRowL2Centered
        k Theta Psi hTheta hPsi z := by
    simp [centered, pair, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered,
      deterministicTubeRenewalThreeBlockRowL2PairMean,
      deterministicTubeRenewalThreeBlockRowL2Centered]
  have hstep :=
    integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2Centered_le_of_lt
      hr k Theta Psi hTheta hPsi ht htL x
  have hcompInt : Integrable (fun z ↦ f (pair z)) μ := by
    have hcompEq : (fun z ↦ f (pair z)) = fun z ↦
        Real.cosh (t * ‖x + deterministicTubeRenewalThreeBlockRowL2Centered
          k Theta Psi hTheta hPsi z‖) := by
      funext z
      simp only [f]
      rw [← hcenterComp z]
    rw [hcompEq]
    simpa [μ] using hstep.1
  have htargetInt : Integrable f ν := by
    apply (integrable_map_measure hf.aestronglyMeasurable hpair.aemeasurable).2
    simpa [ν, Function.comp_def] using hcompInt
  have hmap : ∫ p, f p ∂ν = ∫ z, f (pair z) ∂μ :=
    MeasureTheory.integral_map hpair.aemeasurable hf.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · simpa [f, ν, centered] using htargetInt
  · calc
      (∫ p, f p ∂ν) = ∫ z, f (pair z) ∂μ := hmap
      _ = ∫ z, Real.cosh (t * ‖x +
          deterministicTubeRenewalThreeBlockRowL2Centered
            k Theta Psi hTheta hPsi z‖) ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [f]
        rw [hcenterComp]
      _ ≤ Real.cosh (t * ‖x‖) *
          Real.exp ((128 * (2 * Real.exp (7 / 4))) * t ^ 2 /
            (2 * (1 - t * 8))) := by
        simpa [μ] using hstep.2

/-- The sharper actual-mean-centered MGF transferred to the complete
phase/weight pair law. -/
theorem integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_le_of_moments
    {n r : ℕ} (hr : r ≠ 0) (k : Fin n) (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) {t : ℝ}
    (ht : 0 ≤ t) (ht₈ : t ≤ (1 / 8 : ℝ)) (htL : t * 4096 < 1)
    (x : deterministicTubeRenewalHilbertSchmidtSpace r) :
    let ν : Measure (ℝ × (Fin r → ℝ)) :=
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    Integrable
        (fun p ↦ Real.cosh (t *
          ‖x + deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
            k Theta Psi hTheta hPsi p‖)) ν ∧
      ∫ p, Real.cosh (t *
        ‖x + deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
          k Theta Psi hTheta hPsi p‖) ∂ν ≤
        Real.cosh (t * ‖x‖) * Real.exp (8 * t ^ 2 / (2 * (1 - t * 4096))) := by
  dsimp
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let pair : (InitializationCoordinate n r → ℝ) → ℝ × (Fin r → ℝ) :=
    initializationOuterFeatureRowPair n r k
  let ν : Measure (ℝ × (Fin r → ℝ)) := μ.map pair
  let centered : (ℝ × (Fin r → ℝ)) →
      deterministicTubeRenewalHilbertSchmidtSpace r :=
    deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
      k Theta Psi hTheta hPsi
  let f : (ℝ × (Fin r → ℝ)) → ℝ := fun p ↦
    Real.cosh (t * ‖x + centered p‖)
  have hpair : Measurable pair := by
    dsimp [pair]
    exact (measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)
  have hcenter : Measurable centered := by
    dsimp [centered, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered]
    exact (continuous_deterministicTubeRenewalThreeBlockRowL2
      Theta Psi hTheta hPsi).measurable.sub measurable_const
  have hf : Measurable f := by
    dsimp [f]
    exact Real.continuous_cosh.measurable.comp
      (measurable_const.mul
        (continuous_norm.measurable.comp (measurable_const.add hcenter)))
  have hcenterComp (z : InitializationCoordinate n r → ℝ) :
      centered (pair z) = deterministicTubeRenewalThreeBlockRowL2Centered
        k Theta Psi hTheta hPsi z := by
    simp [centered, pair, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered,
      deterministicTubeRenewalThreeBlockRowL2PairMean,
      deterministicTubeRenewalThreeBlockRowL2Centered]
  have hstep :=
    integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2Centered_le_of_moments
      hr k Theta Psi hTheta hPsi ht ht₈ htL x
  have hcompInt : Integrable (fun z ↦ f (pair z)) μ := by
    have hcompEq : (fun z ↦ f (pair z)) = fun z ↦
        Real.cosh (t * ‖x + deterministicTubeRenewalThreeBlockRowL2Centered
          k Theta Psi hTheta hPsi z‖) := by
      funext z
      simp only [f]
      rw [← hcenterComp z]
    rw [hcompEq]
    simpa [μ] using hstep.1
  have htargetInt : Integrable f ν := by
    apply (integrable_map_measure hf.aestronglyMeasurable hpair.aemeasurable).2
    simpa [ν, Function.comp_def] using hcompInt
  have hmap : ∫ p, f p ∂ν = ∫ z, f (pair z) ∂μ :=
    MeasureTheory.integral_map hpair.aemeasurable hf.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · simpa [f, ν, centered] using htargetInt
  · calc
      (∫ p, f p ∂ν) = ∫ z, f (pair z) ∂μ := hmap
      _ = ∫ z, Real.cosh (t * ‖x +
          deterministicTubeRenewalThreeBlockRowL2Centered
            k Theta Psi hTheta hPsi z‖) ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [f]
        rw [hcenterComp]
      _ ≤ Real.cosh (t * ‖x‖) *
          Real.exp (8 * t ^ 2 / (2 * (1 - t * 4096))) := by
        simpa [μ] using hstep.2

/-- Finite-product iteration for actual-mean-centered renewal rows. This
version is independent of all chord-separation assumptions. -/
theorem hilbertBernstein_coshNormSum_deterministicTubeRenewalRowPairMeanCentered_pi_bound
    {n r : ℕ} (hr : r ≠ 0) (Theta Psi : ℝ → Fin r → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (htL : t * 8 < 1)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    let Y : Fin n → (ℝ × (Fin r → ℝ)) →
        deterministicTubeRenewalHilbertSchmidtSpace r :=
      fun k p ↦ deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k Theta Psi hTheta hPsi p
    Integrable (hilbertBernsteinCoshNormSum t Y) (Measure.pi μ) ∧
      ∫ rows, hilbertBernsteinCoshNormSum t Y rows ∂(Measure.pi μ) ≤
        ∏ _ : Fin n,
          Real.exp ((128 * (2 * Real.exp (7 / 4))) * t ^ 2 /
            (2 * (1 - t * 8))) := by
  dsimp
  let source : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    source.map (initializationOuterFeatureRowPair n r k)
  let Y : Fin n → (ℝ × (Fin r → ℝ)) →
      deterministicTubeRenewalHilbertSchmidtSpace r := fun k p ↦
    deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
      k Theta Psi hTheta hPsi p
  let c : Fin n → ℝ := fun _ ↦
    Real.exp ((128 * (2 * Real.exp (7 / 4))) * t ^ 2 /
      (2 * (1 - t * 8)))
  have hsource : IsProbabilityMeasure source := by
    dsimp [source]
    infer_instance
  have hμ : ∀ k, IsProbabilityMeasure (μ k) := by
    intro k
    exact Measure.isProbabilityMeasure_map
      (initialization_outerFeatureRowPair_hasLaw n r k).aemeasurable
  have hY : ∀ k, Measurable (Y k) := by
    intro k
    dsimp [Y]
    exact (continuous_deterministicTubeRenewalThreeBlockRowL2
      Theta Psi hTheta hPsi).measurable.sub measurable_const
  have hc : ∀ k, 0 ≤ c k := by
    intro k
    dsimp [c]
    positivity
  have hstepInt : ∀ k x, Integrable
      (fun p ↦ Real.cosh (t * ‖x + Y k p‖)) (μ k) := by
    intro k x
    simpa [Y, μ, source] using
      (integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_le
        hr k Theta Psi hTheta hPsi ht htL x).1
  have hstep : ∀ k x,
      ∫ p, Real.cosh (t * ‖x + Y k p‖) ∂(μ k) ≤
        c k * Real.cosh (t * ‖x‖) := by
    intro k x
    have h :=
      (integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_le
        hr k Theta Psi hTheta hPsi ht htL x).2
    simpa [Y, μ, source, c, mul_comm] using h
  exact hilbertBernstein_coshNormSum_pi_integrable_and_bound
    n μ Y c t hμ ht hY hc hstepInt hstep

/-- The sharp row moment ledger iterates over all independent rows, retaining
variance eight and Bernstein scale 4096 in each factor. -/
theorem hilbertBernstein_coshNormSum_deterministicTubeRenewalRowPairMeanCentered_pi_bound_of_moments
    {n r : ℕ} (hr : r ≠ 0) (Theta Psi : ℝ → Fin r → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht₈ : t ≤ (1 / 8 : ℝ)) (htL : t * 4096 < 1)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi) :
    let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    let Y : Fin n → (ℝ × (Fin r → ℝ)) →
        deterministicTubeRenewalHilbertSchmidtSpace r :=
      fun k p ↦ deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k Theta Psi hTheta hPsi p
    Integrable (hilbertBernsteinCoshNormSum t Y) (Measure.pi μ) ∧
      ∫ rows, hilbertBernsteinCoshNormSum t Y rows ∂(Measure.pi μ) ≤
        ∏ _ : Fin n, Real.exp (8 * t ^ 2 / (2 * (1 - t * 4096))) := by
  dsimp
  let source : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    source.map (initializationOuterFeatureRowPair n r k)
  let Y : Fin n → (ℝ × (Fin r → ℝ)) →
      deterministicTubeRenewalHilbertSchmidtSpace r := fun k p ↦
    deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
      k Theta Psi hTheta hPsi p
  let c : Fin n → ℝ := fun _ ↦
    Real.exp (8 * t ^ 2 / (2 * (1 - t * 4096)))
  have hsource : IsProbabilityMeasure source := by
    dsimp [source]
    infer_instance
  have hμ : ∀ k, IsProbabilityMeasure (μ k) := by
    intro k
    exact Measure.isProbabilityMeasure_map
      (initialization_outerFeatureRowPair_hasLaw n r k).aemeasurable
  have hY : ∀ k, Measurable (Y k) := by
    intro k
    dsimp [Y]
    exact (continuous_deterministicTubeRenewalThreeBlockRowL2
      Theta Psi hTheta hPsi).measurable.sub measurable_const
  have hc : ∀ k, 0 ≤ c k := by
    intro k
    dsimp [c]
    positivity
  have hstepInt : ∀ k x, Integrable
      (fun p ↦ Real.cosh (t * ‖x + Y k p‖)) (μ k) := by
    intro k x
    simpa [Y, μ, source] using
      (integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_le_of_moments
        hr k Theta Psi hTheta hPsi ht ht₈ htL x).1
  have hstep : ∀ k x,
      ∫ p, Real.cosh (t * ‖x + Y k p‖) ∂(μ k) ≤
        c k * Real.cosh (t * ‖x‖) := by
    intro k x
    have h :=
      (integrable_and_integral_cosh_norm_add_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_le_of_moments
        hr k Theta Psi hTheta hPsi ht ht₈ htL x).2
    simpa [Y, μ, source, c, mul_comm] using h
  exact hilbertBernstein_coshNormSum_pi_integrable_and_bound
    n μ Y c t hμ ht hY hc hstepInt hstep

/-- Chernoff tail for the complete finite product of actual-mean-centered
renewal rows; every deterministic curve pair is allowed. -/
theorem measureReal_norm_ge_le_deterministicTubeRenewalRowPairMeanCentered_pi
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (x : ℝ) (hx : 0 < x) :
    let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    let Y : Fin n → (ℝ × (Fin r → ℝ)) →
        deterministicTubeRenewalHilbertSchmidtSpace r :=
      fun k p ↦ deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k Theta Psi hTheta hPsi p
    let S : (Fin n → ℝ × (Fin r → ℝ)) →
        deterministicTubeRenewalHilbertSchmidtSpace r :=
      fun rows ↦ ∑ k, Y k (rows k)
    (Measure.pi μ).real {rows | hilbertBernsteinRadius
      ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤ ‖S rows‖} ≤
        2 * Real.exp (-x) := by
  dsimp
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)
  let Y : Fin n → (ℝ × (Fin r → ℝ)) →
      deterministicTubeRenewalHilbertSchmidtSpace r := fun k p ↦
    deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
      k Theta Psi hTheta hPsi p
  let S : (Fin n → ℝ × (Fin r → ℝ)) →
      deterministicTubeRenewalHilbertSchmidtSpace r := fun rows ↦
    ∑ k, Y k (rows k)
  let _ : ∀ k : Fin n, IsProbabilityMeasure (μ k) := fun k ↦
    Measure.isProbabilityMeasure_map
      (initialization_outerFeatureRowPair_hasLaw n r k).aemeasurable
  let sigmaSquared : ℝ := (n : ℝ) * (128 * (2 * Real.exp (7 / 4)))
  let t : ℝ := hilbertBernsteinTilt sigmaSquared 8 x
  have hsigma : 0 < sigmaSquared := by
    dsimp [sigmaSquared]
    exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (by positivity)
  have hu : 0 < hilbertBernsteinRadius sigmaSquared 8 x := by
    dsimp [hilbertBernsteinRadius]
    positivity
  have hden : 0 < sigmaSquared + 8 * hilbertBernsteinRadius sigmaSquared 8 x :=
    by positivity
  have ht : 0 < t := by
    dsimp [t, hilbertBernsteinTilt]
    exact div_pos hu hden
  have htL : t * 8 < 1 := by
    dsimp [t, hilbertBernsteinTilt]
    rw [div_mul_eq_mul_div]
    apply (div_lt_one hden).2
    linarith [hsigma]
  have hrow :=
    hilbertBernstein_coshNormSum_deterministicTubeRenewalRowPairMeanCentered_pi_bound
      (n := n) (r := r) hr Theta Psi ht.le htL hTheta hPsi
  have hCosh : Integrable (fun rows ↦ Real.cosh (t * ‖S rows‖)) (Measure.pi μ) := by
    change Integrable (hilbertBernsteinCoshNormSum t Y) (Measure.pi μ)
    exact hrow.1
  have hMgf :
      ∫ rows, Real.cosh (t * ‖S rows‖) ∂(Measure.pi μ) ≤
        Real.exp (sigmaSquared * t ^ 2 / (2 * (1 - t * 8))) := by
    change (∫ rows, hilbertBernsteinCoshNormSum t Y rows ∂(Measure.pi μ)) ≤ _
    calc
      ∫ rows, hilbertBernsteinCoshNormSum t Y rows ∂(Measure.pi μ) ≤
          ∏ _ : Fin n,
            Real.exp ((128 * (2 * Real.exp (7 / 4))) * t ^ 2 /
              (2 * (1 - t * 8))) := by simpa [Y] using hrow.2
      _ = Real.exp (sigmaSquared * t ^ 2 / (2 * (1 - t * 8))) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [sigmaSquared]
        ring
  simpa [S, Y, sigmaSquared] using
    measureReal_norm_ge_le_of_cosh_mgf_bernstein (Measure.pi μ) S hsigma
      (by norm_num) hx hCosh hMgf

/-- The sharp row-variance Bernstein tail for the finite product law. -/
theorem measureReal_norm_ge_le_deterministicTubeRenewalRowPairMeanCentered_pi_of_moments
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (x : ℝ) (hx : 0 < x) :
    let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    let Y : Fin n → (ℝ × (Fin r → ℝ)) →
        deterministicTubeRenewalHilbertSchmidtSpace r :=
      fun k p ↦ deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k Theta Psi hTheta hPsi p
    let S : (Fin n → ℝ × (Fin r → ℝ)) →
        deterministicTubeRenewalHilbertSchmidtSpace r :=
      fun rows ↦ ∑ k, Y k (rows k)
    (Measure.pi μ).real {rows | hilbertBernsteinRadius
      ((n : ℝ) * 8) 4096 x ≤ ‖S rows‖} ≤ 2 * Real.exp (-x) := by
  dsimp
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)
  let Y : Fin n → (ℝ × (Fin r → ℝ)) →
      deterministicTubeRenewalHilbertSchmidtSpace r := fun k p ↦
    deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
      k Theta Psi hTheta hPsi p
  let S : (Fin n → ℝ × (Fin r → ℝ)) →
      deterministicTubeRenewalHilbertSchmidtSpace r := fun rows ↦
    ∑ k, Y k (rows k)
  letI : ∀ k : Fin n, IsProbabilityMeasure (μ k) := fun k ↦
    Measure.isProbabilityMeasure_map
      (initialization_outerFeatureRowPair_hasLaw n r k).aemeasurable
  let sigmaSquared : ℝ := (n : ℝ) * 8
  let t : ℝ := hilbertBernsteinTilt sigmaSquared 4096 x
  have hsigma : 0 < sigmaSquared := by
    dsimp [sigmaSquared]
    exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (by norm_num)
  have hu : 0 < hilbertBernsteinRadius sigmaSquared 4096 x := by
    dsimp [hilbertBernsteinRadius]
    positivity
  have hden : 0 < sigmaSquared + 4096 * hilbertBernsteinRadius sigmaSquared 4096 x :=
    by positivity
  have ht : 0 < t := by
    dsimp [t, hilbertBernsteinTilt]
    exact div_pos hu hden
  have ht₈ : t ≤ (1 / 8 : ℝ) := by
    dsimp [t, hilbertBernsteinTilt]
    apply (div_le_iff₀ hden).2
    dsimp [sigmaSquared]
    nlinarith [hu]
  have htL : t * 4096 < 1 := by
    dsimp [t, hilbertBernsteinTilt]
    rw [div_mul_eq_mul_div]
    apply (div_lt_one hden).2
    dsimp [sigmaSquared]
    nlinarith [hsigma]
  have hrow :=
    hilbertBernstein_coshNormSum_deterministicTubeRenewalRowPairMeanCentered_pi_bound_of_moments
      (n := n) (r := r) hr Theta Psi ht.le ht₈ htL hTheta hPsi
  have hCosh : Integrable (fun rows ↦ Real.cosh (t * ‖S rows‖)) (Measure.pi μ) := by
    change Integrable (hilbertBernsteinCoshNormSum t Y) (Measure.pi μ)
    exact hrow.1
  have hMgf :
      ∫ rows, Real.cosh (t * ‖S rows‖) ∂(Measure.pi μ) ≤
        Real.exp (sigmaSquared * t ^ 2 / (2 * (1 - t * 4096))) := by
    change (∫ rows, hilbertBernsteinCoshNormSum t Y rows ∂(Measure.pi μ)) ≤ _
    calc
      ∫ rows, hilbertBernsteinCoshNormSum t Y rows ∂(Measure.pi μ) ≤
          ∏ _ : Fin n, Real.exp (8 * t ^ 2 / (2 * (1 - t * 4096))) := by
        simpa [Y] using hrow.2
      _ = Real.exp (sigmaSquared * t ^ 2 / (2 * (1 - t * 4096))) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [sigmaSquared]
        ring
  simpa [S, Y, sigmaSquared] using
    measureReal_norm_ge_le_of_cosh_mgf_bernstein (Measure.pi μ) S hsigma
      (by norm_num) hx hCosh hMgf

/-- A finite deterministic family of arbitrary curves pays only the union
factor over the actual-mean-centered Hilbert tails under the product row law. -/
theorem measureReal_iUnion_norm_ge_le_deterministicTubeRenewalRowPairMeanCentered_pi
    {n r : ℕ} {ι : Type*} [Fintype ι]
    (hn : n ≠ 0) (hr : r ≠ 0)
    (Theta Psi : ι → ℝ → Fin r → ℝ)
    (hTheta : ∀ i, Continuous (Theta i)) (hPsi : ∀ i, Continuous (Psi i))
    (x : ℝ) (hx : 0 < x) :
    let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    (Measure.pi μ).real (⋃ i, {rows | hilbertBernsteinRadius
      ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤
        ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
          k (Theta i) (Psi i) (hTheta i) (hPsi i) (rows k)‖}) ≤
      Fintype.card ι * (2 * Real.exp (-x)) := by
  dsimp
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)
  calc
    (Measure.pi μ).real (⋃ i, {rows | hilbertBernsteinRadius
        ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤
          ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
            k (Theta i) (Psi i) (hTheta i) (hPsi i) (rows k)‖}) ≤
      ∑ i, (Measure.pi μ).real {rows | hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤
            ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
              k (Theta i) (Psi i) (hTheta i) (hPsi i) (rows k)‖} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, 2 * Real.exp (-x) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [μ] using
        measureReal_norm_ge_le_deterministicTubeRenewalRowPairMeanCentered_pi
          (n := n) (r := r) hn hr (Theta i) (Psi i) (hTheta i) (hPsi i) x hx
    _ = Fintype.card ι * (2 * Real.exp (-x)) := by simp

end

end MMNNTrain
