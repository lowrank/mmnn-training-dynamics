import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterWeightRowParametricLinearTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterWeightRowVarianceEnvelope

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

private theorem hasSubgaussianMGF_of_variance_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c v : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (hcv : c ≤ v) :
    HasSubgaussianMGF X v μ := by
  constructor
  · exact hX.integrable_exp_mul
  · intro t
    calc
      mgf X μ t ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) := hX.mgf_le t
      _ ≤ Real.exp ((v : ℝ) * t ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have hcvReal : (c : ℝ) ≤ (v : ℝ) := by exact_mod_cast hcv
        nlinarith [sq_nonneg t]

private theorem hasSubgaussianMGF_absTail_measure_le_of_variance_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c v : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (hcv : c ≤ v)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
  have hXv := hasSubgaussianMGF_of_variance_le hX hcv
  have hpos : μ.real {ω | ε ≤ X ω} ≤
      Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := hXv.measure_ge_le hε
  have hneg : μ.real {ω | ε ≤ -X ω} ≤
      Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
    simpa only [Pi.neg_apply] using hXv.neg.measure_ge_le hε
  have hset : {ω | ε ≤ |X ω|} =
      {ω | ε ≤ X ω} ∪ {ω | ε ≤ -X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  calc
    μ.real ({ω | ε ≤ X ω} ∪ {ω | ε ≤ -X ω}) ≤
        μ.real {ω | ε ≤ X ω} + μ.real {ω | ε ≤ -X ω} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (v : ℝ))) +
        Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by ring

private theorem measureReal_complex_norm_tail_of_re_im_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : Ω → ℂ) (v : ℝ≥0)
    (hre : HasSubgaussianMGF (fun ω => (X ω).re) v μ)
    (him : HasSubgaussianMGF (fun ω => (X ω).im) v μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ‖X ω‖} ≤
      4 * Real.exp (-(ε / 2) ^ 2 / (2 * (v : ℝ))) := by
  let u : Ω → ℝ := fun ω => (X ω).re
  let w : Ω → ℝ := fun ω => (X ω).im
  have hu : μ.real {ω | ε / 2 ≤ |u ω|} ≤
      2 * Real.exp (-(ε / 2) ^ 2 / (2 * (v : ℝ))) :=
    hasSubgaussianMGF_absTail_measure_le_of_variance_le hre le_rfl (by positivity)
  have hw : μ.real {ω | ε / 2 ≤ |w ω|} ≤
      2 * Real.exp (-(ε / 2) ^ 2 / (2 * (v : ℝ))) :=
    hasSubgaussianMGF_absTail_measure_le_of_variance_le him le_rfl (by positivity)
  have hsubset : {ω | ε ≤ ‖X ω‖} ⊆
      {ω | ε / 2 ≤ |u ω|} ∪ {ω | ε / 2 ≤ |w ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_contra h
    push Not at h
    have hnorm : ‖X ω‖ ≤ |u ω| + |w ω| :=
      Complex.norm_le_abs_re_add_abs_im _
    have hlt : |u ω| + |w ω| < ε := by
      nlinarith [h.1, h.2]
    exact (not_lt_of_ge hω) (lt_of_le_of_lt hnorm hlt)
  calc
    μ.real {ω | ε ≤ ‖X ω‖} ≤
        μ.real ({ω | ε / 2 ≤ |u ω|} ∪ {ω | ε / 2 ≤ |w ω|}) :=
      measureReal_mono hsubset
    _ ≤ μ.real {ω | ε / 2 ≤ |u ω|} +
        μ.real {ω | ε / 2 ≤ |w ω|} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(ε / 2) ^ 2 / (2 * (v : ℝ))) +
        2 * Real.exp (-(ε / 2) ^ 2 / (2 * (v : ℝ))) := by
      gcongr
    _ = 4 * Real.exp (-(ε / 2) ^ 2 / (2 * (v : ℝ))) := by ring

theorem initializationComplexOuterWeightRowParametricLinearConditionalKernel_norm_tail_measure_le_of_norm_le
    (n r : ℕ) (k : Fin n)
    (a : ((Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ) → Fin r → ℂ)
    (ha : Measurable a)
    (e : (Finset.univ \ initializationOuterWeightRowCoordinates n r k :
      Finset (InitializationCoordinate n r)) → ℝ)
    (hr : r ≠ 0) {H : ℝ} (hH : 0 < H) (hcoeff : ∀ i, ‖a e i‖ ≤ H)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationComplexOuterWeightRowParametricLinearConditionalKernel n r k a e).real
      {x | ε ≤ ‖x‖} ≤
      4 * Real.exp (-(ε / 2) ^ 2 / (2 * (H ^ 2 / 3))) := by
  let v : ℝ≥0 := ⟨H ^ 2 / 3, by positivity⟩
  have hvre : complexOuterWeightRowRealVarianceProxy r (a e) ≤ v := by
    change (complexOuterWeightRowRealVarianceProxy r (a e) : ℝ) ≤ H ^ 2 / 3
    exact complexOuterWeightRowRealVarianceProxy_le_sq_div_three r (a e) hr hcoeff
  have hvim : complexOuterWeightRowImagVarianceProxy r (a e) ≤ v := by
    change (complexOuterWeightRowImagVarianceProxy r (a e) : ℝ) ≤ H ^ 2 / 3
    exact complexOuterWeightRowImagVarianceProxy_le_sq_div_three r (a e) hr hcoeff
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hfinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  let X : (InitializationCoordinate n r → ℝ) → ℂ := fun z =>
    complexOuterWeightRowLinearFunctional r (a e)
      (initializationOuterWeightRowVector n r k z)
  have hre : HasSubgaussianMGF (fun z => (X z).re) v μ := by
    apply hasSubgaussianMGF_of_variance_le
    · change HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
        (complexOuterWeightRowLinearFunctional r (a e)
          (initializationOuterWeightRowVector n r k z)).re)
        (complexOuterWeightRowRealVarianceProxy r (a e))
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
      rw [show (fun z : InitializationCoordinate n r → ℝ =>
          (complexOuterWeightRowLinearFunctional r (a e)
            (initializationOuterWeightRowVector n r k z)).re) =
          (fun z => ∑ i, (a e i).re * z (.outerWeight k i)) by
        funext z
        rw [re_complexOuterWeightRowLinearFunctional]
        rfl]
      exact initialization_outerWeight_row_weighted_hasSubgaussianMGF n r k
        (fun i => (a e i).re)
    · exact hvre
  have him : HasSubgaussianMGF (fun z => (X z).im) v μ := by
    apply hasSubgaussianMGF_of_variance_le
    · change HasSubgaussianMGF (fun z : InitializationCoordinate n r → ℝ =>
        (complexOuterWeightRowLinearFunctional r (a e)
          (initializationOuterWeightRowVector n r k z)).im)
        (complexOuterWeightRowImagVarianceProxy r (a e))
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))
      rw [show (fun z : InitializationCoordinate n r → ℝ =>
          (complexOuterWeightRowLinearFunctional r (a e)
            (initializationOuterWeightRowVector n r k z)).im) =
          (fun z => ∑ i, (a e i).im * z (.outerWeight k i)) by
        funext z
        rw [im_complexOuterWeightRowLinearFunctional]
        rfl]
      exact initialization_outerWeight_row_weighted_hasSubgaussianMGF n r k
        (fun i => (a e i).im)
    · exact hvim
  have htail : μ.real {z | ε ≤ ‖X z‖} ≤
      4 * Real.exp (-(ε / 2) ^ 2 / (2 * (v : ℝ))) :=
    @measureReal_complex_norm_tail_of_re_im_hasSubgaussianMGF _ _ μ hfinite
      X v hre him ε hε
  rw [initializationComplexOuterWeightRowParametricLinearConditionalKernel_apply
    n r k a ha e]
  rw [map_measureReal_apply]
  · change μ.real
      ((fun z : InitializationCoordinate n r → ℝ =>
        complexOuterWeightRowLinearFunctional r (a e)
          (initializationOuterWeightRowVector n r k z)) ⁻¹' {x | ε ≤ ‖x‖}) ≤ _
    rw [show (fun z : InitializationCoordinate n r → ℝ =>
        complexOuterWeightRowLinearFunctional r (a e)
          (initializationOuterWeightRowVector n r k z)) ⁻¹' {x | ε ≤ ‖x‖} =
        {z | ε ≤ ‖X z‖} by rfl]
    dsimp [v] at htail
    exact htail
  · exact (measurable_complexOuterWeightRowLinearFunctional r (a e)).comp
      (by
        unfold initializationOuterWeightRowVector
        exact measurable_pi_lambda _ fun i => measurable_pi_apply _)
  · exact measurableSet_le measurable_const continuous_norm.measurable

end

end MMNNTrain
