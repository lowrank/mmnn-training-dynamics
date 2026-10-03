import MMNNTrain.Scaffold.Probability.Conditioning.ConditionalKernelTailIntegration
import MMNNTrain.Initialization.Compression.Taylor.InitializationHiddenZeroTaylorGaussianTail
import MMNNTrain.Initialization.EntryEvent.InitializationTrainableTails
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedHiddenTaylorConditionalTailTransport

/-!
An unconditional one-row tail at zeroth source-rescaled hidden Taylor order.

The hidden bias is separated from the row-linear part.  The latter is
transported through the existing uniform-fixed-block conditional kernel at
order zero, where its sine coefficients have a uniform variance envelope.
This file deliberately stops at one row: it makes no all-row union, outer
composition, or dynamics claim.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- The zeroth-order hidden-weight-row proxy is at most `1 / 3`, independently
of the fixed block, at nonzero input width. -/
theorem sourceRescaledHiddenTaylorVarianceProxy_zero_le_one_div_three
    {n r : ℕ} (fixed : FixedParameters n r) (hn : n ≠ 0) :
    (sourceRescaledHiddenTaylorVarianceProxy fixed 0 : ℝ) ≤ 1 / 3 := by
  rw [coe_sourceRescaledHiddenTaylorVarianceProxy, trainableVariance_coe]
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : ∑ j, sourceRescaledInnerTaylorLinearCoefficient fixed 0 j ^ 2 ≤ n := by
    calc
      ∑ j, sourceRescaledInnerTaylorLinearCoefficient fixed 0 j ^ 2 ≤
          ∑ _j : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro j _
        rw [sourceRescaledInnerTaylorLinearCoefficient, pow_zero, one_mul,
          iteratedDeriv_zero, sq_le_one_iff_abs_le_one]
        exact Real.abs_sin_le_one _
      _ = n := by simp
  calc
    1 / (3 * (n : ℝ)) * ∑ j,
        sourceRescaledInnerTaylorLinearCoefficient fixed 0 j ^ 2 ≤
        1 / (3 * (n : ℝ)) * n := by
      gcongr
    _ = 1 / 3 := by field_simp

/-- A sub-Gaussian MGF remains valid after enlarging its nonnegative variance
proxy.  This local helper avoids a separate zero-variance branch. -/
private theorem hasSubgaussianMGF_of_coe_variance_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {v w : ℝ≥0} (h : HasSubgaussianMGF X v μ) (hvw : (v : ℝ) ≤ w) :
    HasSubgaussianMGF X w μ := by
  refine ⟨h.integrable_exp_mul, ?_⟩
  intro t
  calc
    mgf X μ t ≤ Real.exp ((v : ℝ) * t ^ 2 / 2) := h.mgf_le t
    _ ≤ Real.exp ((w : ℝ) * t ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      gcongr

/-- At every value of the uniform fixed block, the zero-order row-linear
conditional kernel is sub-Gaussian with the common proxy `1 / 3`. -/
private theorem uniformFixedBlockHiddenTaylorZeroConditionalKernel_hasSubgaussianMGF
    (n r : ℕ) (i : Fin r) (u : UniformFixedBlock n) (hn : n ≠ 0) :
    HasSubgaussianMGF id (1 / 3 : ℝ≥0)
      (uniformFixedBlockHiddenTaylorConditionalKernel n r i 0 u) := by
  rw [uniformFixedBlockHiddenTaylorConditionalKernel_apply]
  have hmeas : Measurable (fun z : InitializationCoordinate n r → ℝ =>
      uniformFixedBlockHiddenTaylorLinearFunctional n r u
        (initializationHiddenWeightRowVector n r i z) 0) := by
    exact (measurable_uniformFixedBlockHiddenTaylorLinearFunctional n r 0).comp
      (measurable_const.prodMk
        (measurable_pi_lambda _ fun j => measurable_pi_apply _))
  apply (HasSubgaussianMGF.id_map_iff hmeas.aemeasurable).mpr
  have hlinear := initialization_hiddenWeight_row_weighted_hasSubgaussianMGF n r i
    (sourceRescaledInnerTaylorLinearCoefficient
      (fixedParametersOfUniformFixedBlock (r := r) u) 0)
  have heq :
      (fun z : InitializationCoordinate n r → ℝ =>
        uniformFixedBlockHiddenTaylorLinearFunctional n r u
          (initializationHiddenWeightRowVector n r i z) 0) =
      (fun z => ∑ j,
        sourceRescaledInnerTaylorLinearCoefficient
          (fixedParametersOfUniformFixedBlock (r := r) u) 0 j *
          z (.hiddenWeight i j)) := by
    funext z
    unfold uniformFixedBlockHiddenTaylorLinearFunctional
      initializationHiddenWeightRowVector
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  exact hasSubgaussianMGF_of_coe_variance_le hlinear
    (sourceRescaledHiddenTaylorVarianceProxy_zero_le_one_div_three
      (fixedParametersOfUniformFixedBlock (r := r) u) hn)

/-- The exact two-sided conditional Gaussian tail of the zeroth-order
hidden-weight-row functional, with the uniform proxy `1 / 3`. -/
theorem uniformFixedBlockHiddenTaylorZeroConditionalKernel_absTail_measure_le
    (n r : ℕ) (i : Fin r) (u : UniformFixedBlock n) (hn : n ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (uniformFixedBlockHiddenTaylorConditionalKernel n r i 0 u).real
      {x | ε ≤ |x|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) := by
  have hmgf := uniformFixedBlockHiddenTaylorZeroConditionalKernel_hasSubgaussianMGF
    n r i u hn
  have hPos :
      (uniformFixedBlockHiddenTaylorConditionalKernel n r i 0 u).real
        {x | ε ≤ x} ≤
      Real.exp (-ε ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) := by
    simpa only [id_eq] using hmgf.measure_ge_le hε
  have hNeg :
      (uniformFixedBlockHiddenTaylorConditionalKernel n r i 0 u).real
        {x | ε ≤ -x} ≤
      Real.exp (-ε ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) := by
    simpa only [Pi.neg_apply, id_eq] using hmgf.neg.measure_ge_le hε
  have hset : {x : ℝ | ε ≤ |x|} = {x | ε ≤ x} ∪ {x | ε ≤ -x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  calc
    (uniformFixedBlockHiddenTaylorConditionalKernel n r i 0 u).real
        ({x | ε ≤ x} ∪ {x | ε ≤ -x}) ≤
        (uniformFixedBlockHiddenTaylorConditionalKernel n r i 0 u).real {x | ε ≤ x} +
          (uniformFixedBlockHiddenTaylorConditionalKernel n r i 0 u).real
            {x | ε ≤ -x} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) +
          Real.exp (-ε ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) := by ring

/-- The zero-order hidden-weight-row functional has the common unconditional
tail obtained by integrating its uniform-fixed-block conditional kernel. -/
theorem initialization_uniformFixedBlockHiddenTaylorZeroLinearFunctional_absTail_measure_le
    (n r : ℕ) (i : Fin r) (hn : n ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |uniformFixedBlockHiddenTaylorLinearFunctional n r
        (initializationUniformFixedBlock n r z)
        (initializationHiddenWeightRowVector n r i z) 0|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let κ := uniformFixedBlockHiddenTaylorConditionalKernel n r i 0
  let X := initializationUniformFixedBlock n r
  let Y := fun z : InitializationCoordinate n r → ℝ =>
    uniformFixedBlockHiddenTaylorLinearFunctional n r (X z)
      (initializationHiddenWeightRowVector n r i z) 0
  let c : ℝ≥0∞ := 2 * ENNReal.ofReal
    (Real.exp (-ε ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))))
  have hc : c ≠ ∞ := by
    unfold c
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hcReal : c.toReal =
      2 * Real.exp (-ε ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) := by
    simp [c, (Real.exp_pos _).le]
  letI : IsFiniteKernel κ := by
    dsimp [κ, uniformFixedBlockHiddenTaylorConditionalKernel]
    infer_instance
  letI : IsProbabilityMeasure (μ.map X) :=
    Measure.isProbabilityMeasure_map (measurable_initializationUniformFixedBlock n r).aemeasurable
  have hkernel : ∀ u, κ u {x | ε ≤ |x|} ≤ c := by
    intro u
    have htail := uniformFixedBlockHiddenTaylorZeroConditionalKernel_absTail_measure_le
      n r i u hn hε
    rw [Measure.real] at htail
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hc).mp
    rw [hcReal]
    exact htail
  have hintegrated := HasCondDistrib.measure_inter_preimage_le_mul_of_forall
    (initialization_uniformFixedBlockHiddenTaylorLinearFunctional_hasCondDistrib_kernel n r i 0)
    (A := Set.univ) (B := {x | ε ≤ |x|}) MeasurableSet.univ
    (measurableSet_le measurable_const continuous_abs.measurable) hkernel
  have hmeasure : μ {z | ε ≤ |Y z|} ≤ c := by
    calc
      μ {z | ε ≤ |Y z|} = μ {z | X z ∈ (Set.univ : Set (UniformFixedBlock n)) ∧
          Y z ∈ {x | ε ≤ |x|}} := by
        congr with z
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
      _ ≤ c * μ.map X Set.univ := hintegrated
      _ ≤ c * 1 := by gcongr; exact prob_le_one
      _ = c := by simp
  rw [Measure.real]
  calc
    (μ {z | ε ≤ |Y z|}).toReal ≤ c.toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) hc).mpr hmeasure
    _ = 2 * Real.exp (-ε ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) := hcReal

/-- The actual initialized zeroth source-rescaled hidden Taylor derivative
is the hidden bias plus the uniform-fixed-block row-linear functional. -/
theorem initialization_zeroSourceRescaledHiddenTaylorDerivative_eq_hiddenBias_add_uniformRow
    (n r : ℕ) (i : Fin r) (z : InitializationCoordinate n r → ℝ) :
    iteratedDerivWithin 0
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) (Icc 0 1) 0 =
      z (.hiddenBias i) +
        uniformFixedBlockHiddenTaylorLinearFunctional n r
          (initializationUniformFixedBlock n r z)
          (initializationHiddenWeightRowVector n r i z) 0 := by
  rw [iteratedDerivWithin_zero, sourceTaylorRescaled_hiddenCoordinate]
  rw [decodeInitialization_hiddenBias]
  unfold affineSineSum affineSine
    uniformFixedBlockHiddenTaylorLinearFunctional
    initializationUniformFixedBlock initializationHiddenWeightRowVector
    sourceRescaledInnerTaylorLinearCoefficient fixedParametersOfUniformFixedBlock
  simp only [pow_zero, one_mul, iteratedDeriv_zero]
  apply congrArg (z (.hiddenBias i) + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [decodeInitialization_hiddenWeight]
  simp only [decodeInitialization_innerFrequency, decodeInitialization_innerPhase]
  ring_nf

/-- Unconditional one-row zeroth Taylor tail.  It is obtained by a union
bound at `ε / 2` between the hidden bias and the uniform-fixed-block weighted
row functional. -/
theorem initialization_zeroSourceRescaledHiddenTaylorDerivative_absTail_measure_le
    (n r : ℕ) (i : Fin r) (hn : n ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |iteratedDerivWithin 0
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) (Icc 0 1) 0|} ≤
      2 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (trainableVariance n : ℝ))) +
      2 * Real.exp (-(ε / 2) ^ 2 /
        (2 * ((1 / 3 : ℝ≥0) : ℝ))) := by
  let L := fun z : InitializationCoordinate n r → ℝ =>
    uniformFixedBlockHiddenTaylorLinearFunctional n r
      (initializationUniformFixedBlock n r z)
      (initializationHiddenWeightRowVector n r i z) 0
  have hsplit :
      {z : InitializationCoordinate n r → ℝ | ε ≤ |z (.hiddenBias i) + L z|} ⊆
        {z | ε / 2 ≤ |z (.hiddenBias i)|} ∪ {z | ε / 2 ≤ |L z|} := by
    intro z hz
    by_contra hz'
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hz'
    have hbias : |z (.hiddenBias i)| < ε / 2 := lt_of_not_ge hz'.1
    have hrow : |L z| < ε / 2 := lt_of_not_ge hz'.2
    have hsum : |z (.hiddenBias i) + L z| < ε := by
      calc
        |z (.hiddenBias i) + L z| ≤ |z (.hiddenBias i)| + |L z| := abs_add_le _ _
        _ < ε := by linarith
    exact (not_lt_of_ge hz) hsum
  rw [show {z : InitializationCoordinate n r → ℝ | ε ≤
      |iteratedDerivWithin 0
        (sourceTaylorRescaled (hiddenCoordinate (decodeInitialization z).1
          (decodeInitialization z).2 i)) (Icc 0 1) 0|} =
      {z | ε ≤ |z (.hiddenBias i) + L z|} by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [initialization_zeroSourceRescaledHiddenTaylorDerivative_eq_hiddenBias_add_uniformRow]
      ]
  calc
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        {z | ε ≤ |z (.hiddenBias i) + L z|} ≤
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          ({z | ε / 2 ≤ |z (.hiddenBias i)|} ∪ {z | ε / 2 ≤ |L z|}) :=
      measureReal_mono hsplit
    _ ≤ (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε / 2 ≤ |z (.hiddenBias i)|} +
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          {z | ε / 2 ≤ |L z|} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * (trainableVariance n : ℝ))) +
        2 * Real.exp (-(ε / 2) ^ 2 /
          (2 * ((1 / 3 : ℝ≥0) : ℝ))) := by
      gcongr
      · exact initialization_hiddenBias_absTail_measure_le n r i
          (by linarith)
      · exact initialization_uniformFixedBlockHiddenTaylorZeroLinearFunctional_absTail_measure_le
          n r i hn (by linarith)

end

end MMNNTrain
