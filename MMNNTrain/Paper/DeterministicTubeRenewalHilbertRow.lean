import MMNNTrain.Paper.DeterministicTubeRenewal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.ProjIcc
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

private abbrev deterministicTubeRenewalSourceSquare :=
  Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1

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
private def deterministicTubeRenewalThreeBlockRowSourceMap {r : ℕ}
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

private noncomputable def deterministicTubeRenewalSourceSquareToL2CLM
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
