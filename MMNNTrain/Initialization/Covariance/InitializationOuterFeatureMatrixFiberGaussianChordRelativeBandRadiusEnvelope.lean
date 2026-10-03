import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordConditionalLowTailUniform

/-!
Deterministic finite-rank envelopes for the relative Gaussian-chord band.

The conditional mean is a finite product.  This file first records its scalar
form, separating the only finite-rank logarithmic comparison needed to remove
the common-block radius exception.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

private theorem inv_sqrt_pow_le_exp_of_log_lower
    (r : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (hlog : b ≤ Real.log (1 + a)) :
    (Real.sqrt (1 + a))⁻¹ ^ r ≤ Real.exp (-(r : ℝ) * b / 2) := by
  have hbase : 0 < 1 + a := by linarith
  have hsqrt : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.2 hbase
  have hleft : 0 < (Real.sqrt (1 + a))⁻¹ ^ r := by positivity
  rw [← Real.log_le_iff_le_exp hleft]
  rw [Real.log_pow, Real.log_inv, Real.log_sqrt hbase.le]
  norm_num
  have hcoefficient : -(r : ℝ) / 2 ≤ 0 := by
    have hrnonneg : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  calc
    -((r : ℝ) * (Real.log (1 + a) / 2)) =
        (-(r : ℝ) / 2) * Real.log (1 + a) := by ring
    _ ≤ (-(r : ℝ) / 2) * b :=
      mul_le_mul_of_nonpos_left hlog hcoefficient
    _ = -((r : ℝ) * b) / 2 := by ring

private theorem exp_le_inv_sqrt_pow_of_log_upper
    (r : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (hlog : Real.log (1 + a) ≤ b) :
    Real.exp (-(r : ℝ) * b / 2) ≤ (Real.sqrt (1 + a))⁻¹ ^ r := by
  have hbase : 0 < 1 + a := by linarith
  have hleft : 0 < (Real.sqrt (1 + a))⁻¹ ^ r := by positivity
  rw [← Real.log_le_log_iff (Real.exp_pos _) hleft]
  rw [Real.log_exp, Real.log_pow, Real.log_inv, Real.log_sqrt hbase.le]
  norm_num
  have hcoefficient : -(r : ℝ) / 2 ≤ 0 := by
    have hrnonneg : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  calc
    -((r : ℝ) * b) / 2 = (-(r : ℝ) / 2) * b := by ring
    _ ≤ (-(r : ℝ) / 2) * Real.log (1 + a) :=
      mul_le_mul_of_nonpos_left hlog hcoefficient
    _ = -((r : ℝ) * (Real.log (1 + a) / 2)) := by ring

theorem uniformFixedBlockGaussianChordConditionalMean_eq_scalar
    {n r : ℕ} (hr : 0 < r) (x y : ℝ) (u : UniformFixedBlock n) :
    uniformFixedBlockGaussianChordConditionalMean n r x y u =
      (Real.sqrt (1 + uniformFixedBlockGaussianChordRowVariance n x y u /
        (3 * (r : ℝ))))⁻¹ ^ r / 2 := by
  have hrreal : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  unfold uniformFixedBlockGaussianChordConditionalMean
  rw [outerWeightVariance_coe]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 3
  field_simp

theorem uniformFixedBlockGaussianChordRelativeBandLowerEndpoint_eq_scalar
    {n r : ℕ} (hr : 0 < r) (x y delta : ℝ) (u : UniformFixedBlock n) :
    uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u =
      Real.exp (-((1 + delta) * uniformFixedBlockGaussianChordRowVariance n x y u / 6)) / 2 := by
  have hrreal : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  unfold uniformFixedBlockGaussianChordRelativeBandLowerEndpoint
    uniformFixedBlockGaussianChordHighTailLevel
  rw [outerWeightVariance_coe]
  congr 3
  field_simp
  ring

theorem uniformFixedBlockGaussianChordRelativeBandUpperEndpoint_eq_scalar
    {n r : ℕ} (hr : 0 < r) (x y delta : ℝ) (u : UniformFixedBlock n) :
    uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u =
      Real.exp (-((1 - delta) * uniformFixedBlockGaussianChordRowVariance n x y u / 6)) / 2 := by
  have hrreal : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  unfold uniformFixedBlockGaussianChordRelativeBandUpperEndpoint
    uniformFixedBlockGaussianChordHighTailLevel
  rw [outerWeightVariance_coe]
  congr 3
  field_simp
  ring

theorem uniformFixedBlockGaussianChordRelativeBandLowerEndpoint_le_conditionalMean
    {n r : ℕ} (hr : 0 < r) (x y delta : ℝ) (hdelta : 0 ≤ delta)
    (u : UniformFixedBlock n) :
    uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u ≤
      uniformFixedBlockGaussianChordConditionalMean n r x y u := by
  let V := uniformFixedBlockGaussianChordRowVariance n x y u
  let a : ℝ := V / (3 * (r : ℝ))
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact uniformFixedBlockGaussianChordRowVariance_nonneg n x y u
  have hrreal : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have ha : 0 ≤ a := by
    dsimp only [a]
    positivity
  have hlog : Real.log (1 + a) ≤ a := by
    have hbase : 0 < 1 + a := by linarith
    calc
      Real.log (1 + a) ≤ 1 + a - 1 := Real.log_le_sub_one_of_pos hbase
      _ = a := by ring
  have hmean : Real.exp (-(r : ℝ) * a / 2) ≤
      (Real.sqrt (1 + a))⁻¹ ^ r :=
    exp_le_inv_sqrt_pow_of_log_upper r a a ha hlog
  have hlower :=
    uniformFixedBlockGaussianChordRelativeBandLowerEndpoint_eq_scalar hr x y delta u
  have hmeanScalar := uniformFixedBlockGaussianChordConditionalMean_eq_scalar hr x y u
  calc
    uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u =
        Real.exp (-((1 + delta) * V / 6)) / 2 := by simpa only [V] using hlower
    _ ≤ Real.exp (-V / 6) / 2 := by
      gcongr
      nlinarith [mul_nonneg hdelta hV]
    _ = Real.exp (-(r : ℝ) * a / 2) / 2 := by
      dsimp only [a]
      congr 2
      field_simp
      ring
    _ ≤ (Real.sqrt (1 + a))⁻¹ ^ r / 2 :=
      div_le_div_of_nonneg_right hmean (by norm_num)
    _ = uniformFixedBlockGaussianChordConditionalMean n r x y u := by
      symm
      simpa only [V, a] using hmeanScalar

theorem uniformFixedBlockGaussianChordConditionalMean_le_relativeBandUpperEndpoint
    {n r : ℕ} (hr : 0 < r) (x y delta : ℝ)
    (u : UniformFixedBlock n)
    (hrelative : uniformFixedBlockGaussianChordRowVariance n x y u /
      (6 * (r : ℝ) + uniformFixedBlockGaussianChordRowVariance n x y u) ≤ delta) :
    uniformFixedBlockGaussianChordConditionalMean n r x y u ≤
      uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u := by
  let V := uniformFixedBlockGaussianChordRowVariance n x y u
  let a : ℝ := V / (3 * (r : ℝ))
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact uniformFixedBlockGaussianChordRowVariance_nonneg n x y u
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hden : 0 < 6 * (r : ℝ) + V := by positivity
  have ha : 0 ≤ a := by
    dsimp only [a]
    positivity
  have hlog : 2 * a / (a + 2) ≤ Real.log (1 + a) :=
    Real.le_log_one_add_of_nonneg ha
  have hmean : (Real.sqrt (1 + a))⁻¹ ^ r ≤
      Real.exp (-(r : ℝ) * (2 * a / (a + 2)) / 2) :=
    inv_sqrt_pow_le_exp_of_log_lower r a (2 * a / (a + 2)) ha hlog
  have hrelative' : V / (6 * (r : ℝ) + V) ≤ delta := by
    simpa only [V] using hrelative
  have hrelativeMul : V ≤ delta * (6 * (r : ℝ) + V) :=
    (div_le_iff₀ hden).mp hrelative'
  have hrelativeSq : V * V ≤ delta * (6 * (r : ℝ) + V) * V :=
    mul_le_mul_of_nonneg_right hrelativeMul hV
  have hratio : (1 - delta) * V / 6 ≤ (r : ℝ) * V / (6 * (r : ℝ) + V) := by
    rw [le_div_iff₀ hden]
    nlinarith
  have hscalar :
      -((r : ℝ) * (2 * a / (a + 2)) / 2) =
        -((r : ℝ) * V / (6 * (r : ℝ) + V)) := by
    dsimp only [a]
    field_simp
    ring
  have hexponent : -((r : ℝ) * (2 * a / (a + 2)) / 2) ≤
      -((1 - delta) * V / 6) := by
    rw [hscalar]
    linarith
  have hupper :=
    uniformFixedBlockGaussianChordRelativeBandUpperEndpoint_eq_scalar hr x y delta u
  have hmeanScalar := uniformFixedBlockGaussianChordConditionalMean_eq_scalar hr x y u
  calc
    uniformFixedBlockGaussianChordConditionalMean n r x y u =
        (Real.sqrt (1 + a))⁻¹ ^ r / 2 := by
      simpa only [V, a] using hmeanScalar
    _ ≤ Real.exp (-(r : ℝ) * (2 * a / (a + 2)) / 2) / 2 :=
      div_le_div_of_nonneg_right hmean (by norm_num)
    _ ≤ Real.exp (-((1 - delta) * V / 6)) / 2 := by
      apply div_le_div_of_nonneg_right
      apply Real.exp_le_exp.mpr
      calc
        -(r : ℝ) * (2 * a / (a + 2)) / 2 =
            -((r : ℝ) * (2 * a / (a + 2)) / 2) := by ring
        _ ≤ -((1 - delta) * V / 6) := hexponent
      norm_num
    _ = uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u := by
      symm
      simpa only [V] using hupper

private theorem rowVariance_relative_fraction_le_two_div_nine_rank_add_two
    (r : ℕ) (hr : 0 < r) (V : ℝ) (hV : 0 ≤ V) (hV_le : V ≤ 4 / 3) :
    V / (6 * (r : ℝ) + V) ≤ 2 / (9 * (r : ℝ) + 2) := by
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hden : 0 < 6 * (r : ℝ) + V := by positivity
  have hden' : 0 < 9 * (r : ℝ) + 2 := by positivity
  rw [div_le_div_iff₀ hden hden']
  have hscaled : (r : ℝ) * V ≤ (r : ℝ) * (4 / 3) :=
    mul_le_mul_of_nonneg_left hV_le hrreal.le
  nlinarith

theorem uniformFixedBlockGaussianChordRelativeBandEndpointWidth_le_two_mul_delta_div_nine
    {n r : ℕ} (hr : 0 < r) (x y delta : ℝ) (hdelta : 0 ≤ delta)
    (hdelta_lt_one : delta < 1) (u : UniformFixedBlock n)
    (hV_le : uniformFixedBlockGaussianChordRowVariance n x y u ≤ 4 / 3) :
    uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u -
        uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u ≤
      2 * delta / 9 := by
  let V := uniformFixedBlockGaussianChordRowVariance n x y u
  let E : ℝ := -((1 - delta) * V / 6)
  let t : ℝ := delta * V / 3
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact uniformFixedBlockGaussianChordRowVariance_nonneg n x y u
  have hV_le' : V ≤ 4 / 3 := by simpa only [V] using hV_le
  have hE : E ≤ 0 := by
    dsimp only [E]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - delta) hV]
  have ht : 0 ≤ t := by
    dsimp only [t]
    positivity
  have hfactor : Real.exp E / 2 ≤ (1 : ℝ) / 2 :=
    div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr hE) (by norm_num)
  have hdiff : 1 - Real.exp (-t) ≤ t := by
    have h := Real.one_sub_le_exp_neg t
    linarith
  have hproduct : Real.exp E / 2 * (1 - Real.exp (-t)) ≤ (1 : ℝ) / 2 * t := by
    calc
      Real.exp E / 2 * (1 - Real.exp (-t)) ≤ Real.exp E / 2 * t :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ ≤ (1 : ℝ) / 2 * t := mul_le_mul_of_nonneg_right hfactor ht
  have hdeltaV : delta * V ≤ delta * (4 / 3) :=
    mul_le_mul_of_nonneg_left hV_le' hdelta
  have hupper :=
    uniformFixedBlockGaussianChordRelativeBandUpperEndpoint_eq_scalar hr x y delta u
  have hlower :=
    uniformFixedBlockGaussianChordRelativeBandLowerEndpoint_eq_scalar hr x y delta u
  calc
    uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u -
        uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u =
        Real.exp E / 2 * (1 - Real.exp (-t)) := by
      rw [hupper, hlower]
      have hexponent : -((1 + delta) * V / 6) = E + -t := by
        dsimp only [E, t]
        ring
      rw [hexponent, Real.exp_add]
      ring
    _ ≤ (1 : ℝ) / 2 * t := hproduct
    _ ≤ 2 * delta / 9 := by
      dsimp only [t]
      nlinarith

theorem uniformFixedBlockGaussianChordRelativeBandRadius_le_two_mul_delta_div_nine
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r) (x y delta : ℝ) (hdelta : 0 ≤ delta)
    (hdelta_lt_one : delta < 1) (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta)
    (u : UniformFixedBlock n) :
    uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta u ≤ 2 * delta / 9 := by
  let V := uniformFixedBlockGaussianChordRowVariance n x y u
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact uniformFixedBlockGaussianChordRowVariance_nonneg n x y u
  have hV_le : V ≤ 4 / 3 := by
    dsimp only [V, uniformFixedBlockGaussianChordRowVariance]
    exact uniformFixedBlockHiddenChordVarianceProxy_le_four_div_three x y u hn
  have hrelative : V / (6 * (r : ℝ) + V) ≤ delta :=
    (rowVariance_relative_fraction_le_two_div_nine_rank_add_two r hr V hV hV_le).trans
      hdelta_rank
  have hlower :=
    uniformFixedBlockGaussianChordRelativeBandLowerEndpoint_le_conditionalMean
      hr x y delta hdelta u
  have hupper := uniformFixedBlockGaussianChordConditionalMean_le_relativeBandUpperEndpoint
    hr x y delta u (by simpa only [V] using hrelative)
  have hwidth :=
    uniformFixedBlockGaussianChordRelativeBandEndpointWidth_le_two_mul_delta_div_nine
      hr x y delta hdelta hdelta_lt_one u (by simpa only [V] using hV_le)
  unfold uniformFixedBlockGaussianChordRelativeBandRadius
  calc
    max
        (uniformFixedBlockGaussianChordConditionalMean n r x y u -
          uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u)
        (uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u -
          uniformFixedBlockGaussianChordConditionalMean n r x y u) ≤
        uniformFixedBlockGaussianChordRelativeBandUpperEndpoint n r x y delta u -
          uniformFixedBlockGaussianChordRelativeBandLowerEndpoint n r x y delta u :=
      max_le (by linarith) (by linarith)
    _ ≤ 2 * delta / 9 := hwidth

theorem initializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusTailEvent_eq_empty
    {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r) (x y delta epsilon : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (hepsilon : 2 * delta / 9 ≤ epsilon) :
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusTailEvent
      n r x y delta epsilon = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  change 0 < (Real.toNNReal ((trainableVariance n : ℝ) *
      initializationUniformFixedBlockHiddenChordProfile n r x y z) : ℝ) ∧
      epsilon < uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta
        (initializationUniformFixedBlock n r z) at hz
  have hradius := uniformFixedBlockGaussianChordRelativeBandRadius_le_two_mul_delta_div_nine
    hn hr x y delta hdelta hdelta_lt_one hdelta_rank (initializationUniformFixedBlock n r z)
  exact (not_lt_of_ge (hradius.trans hepsilon)) hz.2

theorem initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_referenceTail_le_of_rank
    {n r : ℕ} (k : Fin n) (hr : 0 < r) (x y delta eta : ℝ)
    (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | 2 * delta / 9 +
        initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y eta <
        |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|} ≤
      uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta +
        2 * Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance 0 4)) := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Fin.pos_iff_nonempty.mpr ⟨k⟩)
  have hempty :=
    initializationOuterFeatureMatrixFiberGaussianChordRelativeBandRadiusTailEvent_eq_empty
      hn hr x y delta (2 * delta / 9) hdelta hdelta_lt_one hdelta_rank le_rfl
  have htail :=
    initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_referenceTail_le
      k hr x y delta (2 * delta / 9) eta hdelta hdelta_lt_one (by positivity) heta
  simpa only [hempty, measureReal_empty, zero_add] using htail

end

end MMNNTrain
