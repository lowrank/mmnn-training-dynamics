import MMNNTrain.ConditionalKernelTailIntegration
import MMNNTrain.InitializationHiddenWeightRowInnerFeatureChordConditionalGaussian

/-!
One-row fixed-point Gaussian tail for an initialized hidden-coordinate chord.

This is only the unconditional tail obtained from the exact conditional
hidden-weight-row Gaussian law.  The sine bound gives a uniform `4 / 3`
variance proxy at nonzero input width.  No lower chord estimate, shell event,
small-ball bound, finite union, or adaptive statement is included.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- Enlarging a sub-Gaussian variance proxy preserves the MGF estimate. -/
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

/-- A difference of two sine values has squared size at most four. -/
private theorem sin_sub_sin_sq_le_four (u v : ℝ) :
    (Real.sin u - Real.sin v) ^ 2 ≤ 4 := by
  have habs : |Real.sin u - Real.sin v| ≤ 2 := by
    calc
      |Real.sin u - Real.sin v| ≤ |Real.sin u| + |Real.sin v| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          (abs_add_le (Real.sin u) (-Real.sin v))
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have hsq : (Real.sin u - Real.sin v) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    exact sq_le_sq.mpr (by simpa using habs)
  norm_num at hsq ⊢
  exact hsq

/-- Each complementary-environment hidden-feature chord coefficient has
squared size at most four. -/
theorem hiddenWeightRowInnerFeatureChordCoefficient_sq_le_four
    (n r : ℕ) (i : Fin r) (x y : ℝ)
    (e : (Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) (j : Fin n) :
    hiddenWeightRowInnerFeatureChordCoefficient n r i x y e j ^ 2 ≤ 4 := by
  unfold hiddenWeightRowInnerFeatureChordCoefficient
    hiddenWeightRowEnvironmentInnerFeature
  exact sin_sub_sin_sq_le_four _ _

/-- The exact hidden-row sub-Gaussian proxy of a fixed hidden-coordinate
chord is at most `4 / 3` at nonzero input width. -/
theorem hiddenWeightRowInnerFeatureChordVarianceProxy_le_four_div_three
    {n r : ℕ} (i : Fin r) (x y : ℝ) (hn : n ≠ 0)
    (e : (Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) :
    (hiddenWeightRowLinearVarianceProxy n
      (hiddenWeightRowInnerFeatureChordCoefficient n r i x y e) : ℝ) ≤ 4 / 3 := by
  rw [show (hiddenWeightRowLinearVarianceProxy n
      (hiddenWeightRowInnerFeatureChordCoefficient n r i x y e) : ℝ) =
      (trainableVariance n : ℝ) * ∑ j,
        hiddenWeightRowInnerFeatureChordCoefficient n r i x y e j ^ 2 by
      unfold hiddenWeightRowLinearVarianceProxy
      simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring]
  rw [trainableVariance_coe]
  have hnReal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : ∑ j, hiddenWeightRowInnerFeatureChordCoefficient n r i x y e j ^ 2 ≤
      (n : ℝ) * 4 := by
    calc
      ∑ j, hiddenWeightRowInnerFeatureChordCoefficient n r i x y e j ^ 2 ≤
          ∑ _j : Fin n, (4 : ℝ) := by
        exact Finset.sum_le_sum fun j _ =>
          hiddenWeightRowInnerFeatureChordCoefficient_sq_le_four n r i x y e j
      _ = (n : ℝ) * 4 := by simp
  calc
    1 / (3 * (n : ℝ)) * ∑ j,
        hiddenWeightRowInnerFeatureChordCoefficient n r i x y e j ^ 2 ≤
        1 / (3 * (n : ℝ)) * ((n : ℝ) * 4) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 / 3 := by field_simp

/-- At each fixed complementary environment, the hidden-coordinate chord has
the common sub-Gaussian variance proxy `4 / 3`. -/
theorem initializationHiddenCoordinateChordConditionalKernel_hasSubgaussianMGF
    (n r : ℕ) (i : Fin r) (x y : ℝ) (hn : n ≠ 0)
    (e : (Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ) :
    HasSubgaussianMGF id (4 / 3 : ℝ≥0)
      (initializationHiddenWeightRowParametricLinearConditionalKernel n r i
        (hiddenWeightRowInnerFeatureChordCoefficient n r i x y) e) := by
  rw [initializationHiddenWeightRowParametricLinearConditionalKernel_apply n r i
    (hiddenWeightRowInnerFeatureChordCoefficient n r i x y)
    (measurable_hiddenWeightRowInnerFeatureChordCoefficient n r i x y) e]
  have hmeas : Measurable (fun z : InitializationCoordinate n r → ℝ =>
      hiddenWeightRowParametricLinearFunctional n
        (hiddenWeightRowInnerFeatureChordCoefficient n r i x y)
        (e, initializationHiddenWeightRowVector n r i z)) :=
    (measurable_hiddenWeightRowParametricLinearFunctional n
      (hiddenWeightRowInnerFeatureChordCoefficient n r i x y)
      (measurable_hiddenWeightRowInnerFeatureChordCoefficient n r i x y)).comp
      (measurable_const.prodMk
        (by
          unfold initializationHiddenWeightRowVector
          exact measurable_pi_lambda _ fun j => measurable_pi_apply _))
  apply (HasSubgaussianMGF.id_map_iff hmeas.aemeasurable).mpr
  have hlinear := initialization_hiddenWeight_row_weighted_hasSubgaussianMGF n r i
    (hiddenWeightRowInnerFeatureChordCoefficient n r i x y e)
  have hproxy := hiddenWeightRowInnerFeatureChordVarianceProxy_le_four_div_three
    i x y hn e
  have hbound := hasSubgaussianMGF_of_coe_variance_le
    (w := (4 / 3 : ℝ≥0)) hlinear (by simpa using hproxy)
  simpa only [hiddenWeightRowParametricLinearFunctional,
    initializationHiddenWeightRowVector] using hbound

/-- The exact conditional hidden-row kernel has the uniform two-sided
Gaussian tail with variance proxy `4 / 3`. -/
theorem initializationHiddenCoordinateChordConditionalKernel_absTail_measure_le
    (n r : ℕ) (i : Fin r) (x y : ℝ) (hn : n ≠ 0)
    (e : (Finset.univ \ initializationHiddenWeightRowCoordinates n r i :
      Finset (InitializationCoordinate n r)) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationHiddenWeightRowParametricLinearConditionalKernel n r i
      (hiddenWeightRowInnerFeatureChordCoefficient n r i x y) e).real
      {u | ε ≤ |u|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
  have hmgf := initializationHiddenCoordinateChordConditionalKernel_hasSubgaussianMGF
    n r i x y hn e
  have hPos :
      (initializationHiddenWeightRowParametricLinearConditionalKernel n r i
        (hiddenWeightRowInnerFeatureChordCoefficient n r i x y) e).real
        {u | ε ≤ u} ≤
      Real.exp (-ε ^ 2 / (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
    simpa only [id_eq] using hmgf.measure_ge_le hε
  have hNeg :
      (initializationHiddenWeightRowParametricLinearConditionalKernel n r i
        (hiddenWeightRowInnerFeatureChordCoefficient n r i x y) e).real
        {u | ε ≤ -u} ≤
      Real.exp (-ε ^ 2 / (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
    simpa only [Pi.neg_apply, id_eq] using hmgf.neg.measure_ge_le hε
  have hset : {u : ℝ | ε ≤ |u|} = {u | ε ≤ u} ∪ {u | ε ≤ -u} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  calc
    (initializationHiddenWeightRowParametricLinearConditionalKernel n r i
        (hiddenWeightRowInnerFeatureChordCoefficient n r i x y) e).real
        ({u | ε ≤ u} ∪ {u | ε ≤ -u}) ≤
        (initializationHiddenWeightRowParametricLinearConditionalKernel n r i
          (hiddenWeightRowInnerFeatureChordCoefficient n r i x y) e).real {u | ε ≤ u} +
          (initializationHiddenWeightRowParametricLinearConditionalKernel n r i
            (hiddenWeightRowInnerFeatureChordCoefficient n r i x y) e).real
              {u | ε ≤ -u} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * ((4 / 3 : ℝ≥0) : ℝ))) +
          Real.exp (-ε ^ 2 / (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
      gcongr
    _ = 2 * Real.exp (-ε ^ 2 / (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by ring

/-- At a fixed pair of source points, one initialized hidden-coordinate chord
obeys the unconditional two-sided Gaussian tail with proxy `4 / 3`. -/
theorem initialization_hiddenCoordinate_sub_absTail_measure_le
    (n r : ℕ) (i : Fin r) (x y : ℝ) (hn : n ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | ε ≤ |hiddenCoordinate (decodeInitialization z).1
        (decodeInitialization z).2 i x -
          hiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i y|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := hiddenWeightRowEnvironmentTuple n r i
  let Y := fun z : InitializationCoordinate n r → ℝ =>
    hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x -
      hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i y
  let c : ℝ≥0∞ := 2 * ENNReal.ofReal
    (Real.exp (-ε ^ 2 / (2 * ((4 / 3 : ℝ≥0) : ℝ))))
  have hc : c ≠ ∞ := by
    unfold c
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hcReal : c.toReal =
      2 * Real.exp (-ε ^ 2 / (2 * ((4 / 3 : ℝ≥0) : ℝ))) := by
    simp [c, (Real.exp_pos _).le]
  have hX : Measurable (hiddenWeightRowEnvironmentTuple n r i) := by
    unfold hiddenWeightRowEnvironmentTuple
    exact measurable_pi_lambda _ fun j =>
      measurable_pi_apply (j : InitializationCoordinate n r)
  let _ : IsFiniteKernel
      (initializationHiddenWeightRowParametricLinearConditionalKernel n r i
        (hiddenWeightRowInnerFeatureChordCoefficient n r i x y)) := by
    dsimp [initializationHiddenWeightRowParametricLinearConditionalKernel]
    infer_instance
  have hXuniv : μ.map X Set.univ = 1 := by
    rw [Measure.map_apply_of_aemeasurable
      (by simpa only [μ, X] using hX.aemeasurable) MeasurableSet.univ]
    simp
  have hkernel : ∀ e,
      initializationHiddenWeightRowParametricLinearConditionalKernel n r i
        (hiddenWeightRowInnerFeatureChordCoefficient n r i x y) e
          {u | ε ≤ |u|} ≤ c := by
    intro e
    have htail := initializationHiddenCoordinateChordConditionalKernel_absTail_measure_le
      n r i x y hn e hε
    rw [Measure.real] at htail
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hc).mp
    rw [hcReal]
    exact htail
  have hintegrated := HasCondDistrib.measure_inter_preimage_le_mul_of_forall
    (initialization_hiddenCoordinate_sub_hasCondDistrib_hiddenWeightRow n r i x y)
    (A := Set.univ) (B := {u | ε ≤ |u|}) MeasurableSet.univ
    (measurableSet_le measurable_const continuous_abs.measurable) hkernel
  have hmeasure : μ {z | ε ≤ |Y z|} ≤ c := by
    calc
      μ {z | ε ≤ |Y z|} = μ {z | X z ∈ (Set.univ : Set _ ) ∧
          Y z ∈ {u | ε ≤ |u|}} := by
        congr with z
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
      _ ≤ c * μ.map X Set.univ := hintegrated
      _ = c * 1 := by rw [hXuniv]
      _ = c := by simp
  rw [Measure.real]
  calc
    (μ {z | ε ≤ |Y z|}).toReal ≤ c.toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) hc).mpr hmeasure
    _ = 2 * Real.exp (-ε ^ 2 / (2 * ((4 / 3 : ℝ≥0) : ℝ))) := hcReal

end

end MMNNTrain
