import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenVarianceEnvelope

/-!
The deterministic complex-disk variance envelope inserted into the tail of one
centred hidden coordinate at one fixed point.  This file is deliberately
pointwise: it supplies neither a net nor a circle supremum, and it makes no
outer-layer or transport assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- A sub-Gaussian MGF bound remains valid after increasing its variance
parameter.  Keeping this elementary monotonicity local avoids a separate
zero-variance branch when a strictly positive deterministic envelope is
available. -/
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
        have hcvReal : (c : ℝ) ≤ (v : ℝ) := by
          exact_mod_cast hcv
        nlinarith [sq_nonneg t]

/-- A two-sided tail can use any nonnegative variance upper bound for its
sub-Gaussian MGF. -/
private theorem hasSubgaussianMGF_absTail_measure_le_of_variance_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c v : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (hcv : c ≤ v)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
  have hXv : HasSubgaussianMGF X v μ :=
    hasSubgaussianMGF_of_variance_le hX hcv
  have hpos : μ.real {ω | ε ≤ X ω} ≤
      Real.exp (-ε ^ 2 / (2 * (v : ℝ))) :=
    hXv.measure_ge_le hε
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

/-- At one deterministic complex point in a bounded disk, the norm of the
centered initialized hidden coordinate has the common disk-envelope Gaussian
tail.  The deterministic cap controls real and imaginary row proxies
separately; no discretization or uniform complex-domain claim is made. -/
theorem initialization_centeredComplexHiddenCoordinate_norm_tail_measure_le_exp_two_mul_div_three
    {n r : ℕ} (fixed : FixedParameters n r) (i : Fin r) (ζ : ℂ) (hn : n ≠ 0)
    {R Ω : ℝ} (hΩ : 0 ≤ Ω) (hζ : ‖ζ‖ ≤ R)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ Ω)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖} ≤
      4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (Real.exp (2 * Ω * R) / 3))) := by
  let v : ℝ≥0 := ⟨Real.exp (2 * Ω * R) / 3, by positivity⟩
  have hvre : complexHiddenRealVarianceProxy fixed ζ ≤ v := by
    change (complexHiddenRealVarianceProxy fixed ζ : ℝ) ≤
      Real.exp (2 * Ω * R) / 3
    exact complexHiddenRealVarianceProxy_le_exp_two_mul_div_three
      fixed ζ hn hΩ hζ hfrequency
  have hvim : complexHiddenImagVarianceProxy fixed ζ ≤ v := by
    change (complexHiddenImagVarianceProxy fixed ζ : ℝ) ≤
      Real.exp (2 * Ω * R) / 3
    exact complexHiddenImagVarianceProxy_le_exp_two_mul_div_three
      fixed ζ hn hΩ hζ hfrequency
  let u : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    (initializationCenteredComplexHiddenCoordinate fixed i ζ z).re
  let w : (InitializationCoordinate n r → ℝ) → ℝ := fun z =>
    (initializationCenteredComplexHiddenCoordinate fixed i ζ z).im
  have hre :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε / 2 ≤ |u z|} ≤
        2 * Real.exp (-(ε / 2) ^ 2 / (2 * (v : ℝ))) := by
    exact hasSubgaussianMGF_absTail_measure_le_of_variance_le
      (initialization_centeredComplexHiddenCoordinate_re_hasSubgaussianMGF fixed i ζ)
      hvre (by positivity)
  have him :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε / 2 ≤ |w z|} ≤
        2 * Real.exp (-(ε / 2) ^ 2 / (2 * (v : ℝ))) := by
    exact hasSubgaussianMGF_absTail_measure_le_of_variance_le
      (initialization_centeredComplexHiddenCoordinate_im_hasSubgaussianMGF fixed i ζ)
      hvim (by positivity)
  have hsubset : {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖} ⊆
      {z | ε / 2 ≤ |u z|} ∪ {z | ε / 2 ≤ |w z|} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_contra h
    push Not at h
    have hnorm : ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖ ≤
        |u z| + |w z| :=
      Complex.norm_le_abs_re_add_abs_im _
    have hlt : |u z| + |w z| < ε := by
      nlinarith [h.1, h.2]
    exact (not_lt_of_ge hz) (lt_of_le_of_lt hnorm hlt)
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ ‖initializationCenteredComplexHiddenCoordinate fixed i ζ z‖} ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        ({z | ε / 2 ≤ |u z|} ∪ {z | ε / 2 ≤ |w z|}) :=
      measureReal_mono hsubset
    _ ≤ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real {z | ε / 2 ≤ |u z|} +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real {z | ε / 2 ≤ |w z|} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(ε / 2) ^ 2 / (2 * (v : ℝ))) +
      2 * Real.exp (-(ε / 2) ^ 2 / (2 * (v : ℝ))) := by
      gcongr
    _ = 4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (Real.exp (2 * Ω * R) / 3))) := by
      change 2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (Real.exp (2 * Ω * R) / 3))) +
        2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (Real.exp (2 * Ω * R) / 3))) =
        4 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (Real.exp (2 * Ω * R) / 3)))
      ring

end

end MMNNTrain
