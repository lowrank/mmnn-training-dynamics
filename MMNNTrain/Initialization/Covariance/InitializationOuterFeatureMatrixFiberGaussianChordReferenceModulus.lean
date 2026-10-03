import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordMesh

/-!
An explicit compactified-source modulus for the deterministic Gaussian-chord
reference.  It averages the existing row-energy modulus and charges only the
all-row energy exceptional set.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- A bounded integrand is stable under an almost-everywhere good-set bound,
with only the bad-set mass added to the deterministic error. -/
private theorem abs_integral_sub_le_of_ae_good
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ) (A : Set Ω) (hA : MeasurableSet A) (D : ℝ) (hD : 0 ≤ D)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hgood : ∀ᵐ z ∂μ, z ∉ A → |f z - g z| ≤ D)
    (hglobal : ∀ z, |f z - g z| ≤ 1) :
    |(∫ z, f z ∂μ) - ∫ z, g z ∂μ| ≤ D + μ.real A := by
  let h : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hh : Integrable h μ := by
    dsimp only [h]
    rw [integrable_indicator_iff hA]
    exact integrableOn_const
  have habs : Integrable (fun z ↦ |f z - g z|) μ := (hf.sub hg).abs
  have hright : Integrable (fun z ↦ D + h z) μ :=
    (integrable_const (μ := μ) D).add hh
  have hbound : ∀ᵐ z ∂μ, |f z - g z| ≤ D + h z := by
    filter_upwards [hgood] with z hz
    by_cases hAz : z ∈ A
    · rw [show h z = 1 by simp only [h, indicator_of_mem hAz]]
      linarith [hglobal z]
    · simp only [h, indicator_of_notMem hAz, add_zero]
      exact hz hAz
  calc
    |(∫ z, f z ∂μ) - ∫ z, g z ∂μ| = |∫ z, f z - g z ∂μ| := by
      rw [integral_sub hf hg]
    _ = ‖∫ z, f z - g z ∂μ‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∫ z, |f z - g z| ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, D + h z ∂μ := integral_mono_ae habs hright hbound
    _ = D + μ.real A := by
      rw [integral_add (integrable_const (μ := μ) D) hh]
      dsimp only [h]
      rw [integral_indicator_const 1 hA]
      simp

/-- On the compactified source square, the deterministic Gaussian-chord
reference inherits the row-energy modulus, plus the explicit energy-tail
charge from averaging over initialized environments. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordReference_modulus_of_rowEnergy
    {n r : ℕ} (hn : n ≠ 0) {tau : ℝ} (htau : 0 ≤ tau)
    {x y x' y' : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hx' : x' ∈ Icc (-1 : ℝ) 1) (hy' : y' ∈ Icc (-1 : ℝ) 1) :
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x' y'| ≤
      (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau *
          (|x - x'| + |y - y'|) +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let f : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    outerFeatureMatrixFiberGaussianChordKernel
      (outerFeatureMatrixEnvironmentTuple n r z) x y
  let g : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    outerFeatureMatrixFiberGaussianChordKernel
      (outerFeatureMatrixEnvironmentTuple n r z) x' y'
  let A : Set (InitializationCoordinate n r → ℝ) := allHiddenWeightRowEnergyTailEvent n r tau
  let D : ℝ := (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau *
    (|x - x'| + |y - y'|)
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hA : MeasurableSet A := by
    dsimp only [A, allHiddenWeightRowEnergyTailEvent]
    apply MeasurableSet.iUnion
    intro i
    rw [hiddenWeightRowEnergyTailEvent]
    apply measurableSet_le measurable_const
    apply Finset.measurable_sum
    intro j _
    exact (measurable_pi_apply _).pow_const 2
  have hfMeas : Measurable f := by
    dsimp only [f]
    unfold outerFeatureMatrixFiberGaussianChordKernel
      outerFeatureMatrixFiberHiddenCoordinateChord
      outerFeatureMatrixFiberHiddenCoordinate
      outerFeatureMatrixEnvironmentTuple
    fun_prop
  have hgMeas : Measurable g := by
    dsimp only [g]
    unfold outerFeatureMatrixFiberGaussianChordKernel
      outerFeatureMatrixFiberHiddenCoordinateChord
      outerFeatureMatrixFiberHiddenCoordinate
      outerFeatureMatrixEnvironmentTuple
    fun_prop
  have hf : Integrable f μ := by
    apply Integrable.of_mem_Icc 0 (1 / 2) hfMeas.aemeasurable
    filter_upwards with z
    exact ⟨outerFeatureMatrixFiberGaussianChordKernel_nonneg
      (outerFeatureMatrixEnvironmentTuple n r z) x y,
      outerFeatureMatrixFiberGaussianChordKernel_le_half
        (outerFeatureMatrixEnvironmentTuple n r z) x y⟩
  have hg : Integrable g μ := by
    apply Integrable.of_mem_Icc 0 (1 / 2) hgMeas.aemeasurable
    filter_upwards with z
    exact ⟨outerFeatureMatrixFiberGaussianChordKernel_nonneg
      (outerFeatureMatrixEnvironmentTuple n r z) x' y',
      outerFeatureMatrixFiberGaussianChordKernel_le_half
        (outerFeatureMatrixEnvironmentTuple n r z) x' y'⟩
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hgood : ∀ᵐ z ∂μ, z ∉ A → |f z - g z| ≤ D := by
    filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with z hfrequency hnotA
    have hfixedFrequency : ∀ j : Fin n, |(decodeInitialization z).1.innerFrequency j| ≤ 1 :=
      decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z hfrequency
    have henergy : ∀ i : Fin r,
        ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2 ≤ tau := by
      intro i
      have hrow : z ∉ hiddenWeightRowEnergyTailEvent n r i tau := by
        intro htail
        apply hnotA
        exact Set.mem_iUnion.mpr ⟨i, htail⟩
      change ¬ tau ≤ ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 at hrow
      have hlt : ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 < tau :=
        lt_of_not_ge hrow
      simpa only [decodeInitialization_hiddenWeight, sq_abs] using hlt.le
    simpa only [f, g, D] using
      initialization_outerFeatureMatrixFiberGaussianChordKernel_modulus_of_rowEnergy
        z htau hfixedFrequency henergy hx hy hx' hy'
  have hglobal (z : InitializationCoordinate n r → ℝ) : |f z - g z| ≤ 1 := by
    have hf0 := outerFeatureMatrixFiberGaussianChordKernel_nonneg
      (outerFeatureMatrixEnvironmentTuple n r z) x y
    have hfhalf := outerFeatureMatrixFiberGaussianChordKernel_le_half
      (outerFeatureMatrixEnvironmentTuple n r z) x y
    have hg0 := outerFeatureMatrixFiberGaussianChordKernel_nonneg
      (outerFeatureMatrixEnvironmentTuple n r z) x' y'
    have hghalf := outerFeatureMatrixFiberGaussianChordKernel_le_half
      (outerFeatureMatrixEnvironmentTuple n r z) x' y'
    change |f z - g z| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  have haverage : |(∫ z, f z ∂μ) - ∫ z, g z ∂μ| ≤ D + μ.real A :=
    abs_integral_sub_le_of_ae_good μ f g A hA D hD hf hg hgood hglobal
  have htail : μ.real A ≤ 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
    dsimp only [μ, A]
    exact initialization_allHiddenWeight_row_energy_tail_measureReal_le_two_mul_r_mul_n_mul_exp
      n r hn htau
  change |(∫ z, f z ∂μ) - ∫ z, g z ∂μ| ≤
    D + 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))
  exact haverage.trans (add_le_add le_rfl htail)

/-- Every compactified reference chord is close to an endpoint-grid reference
chord, with the averaged row-energy modulus and its explicit tail charge. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordReference_exists_mesh_close
    {n r N : ℕ} (hn : n ≠ 0) (hN : 0 < N) {tau : ℝ} (htau : 0 ≤ tau)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∃ q ∈ compactifiedChordEndpointGrid N,
      |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2| ≤
        (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N) +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
  obtain ⟨q, hq, hq1, hq2, hqdist⟩ := compactifiedChordEndpointGrid_covers hN x hx y hy
  refine ⟨q, hq, ?_⟩
  calc
    |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2| ≤
        (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau *
            (|x - q.1| + |y - q.2|) +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) :=
      initialization_outerFeatureMatrixFiberGaussianChordReference_modulus_of_rowEnergy
        hn htau hx hy hq1 hq2
    _ ≤ (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N) +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
      gcongr

end

end MMNNTrain
