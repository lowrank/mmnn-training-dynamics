import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetActualL2Synthesis

/-!
# Projected chart-L² covariance of the frozen chord jet

The actual normal projector acts on the finite output coordinate of each
chart-L² column. This gives an exact projected-column norm and a sharp trace
bound at the selected normal conditional law.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The source row projector from the actual hidden-Taylor environment. -/
def chordJetNormalSourceProjection (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) :
    EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin r) :=
  actualNormalTensorProjection n r M n e

/-- The source projector is exactly the coordinate realization of the
normal flat map used by the actual conditional kernel. -/
theorem chordJetNormalSourceProjection_eq_normalFlatMap
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) :
    chordJetNormalSourceProjection n r M e x =
      outerWeightMatrixEuclideanCoordinates n r (outerWeightNormalFlatMap n r M e x) := by
  ext p
  change
    outerWeightNormalProjection r
      (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
      (WithLp.toLp 2 fun h : Fin r ↦ x (p.1, h)) p.2 =
    ∑ h : Fin r,
      outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e p.2 h *
        x (p.1, h)
  rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_eq_normalProjectionMatrix]
  change _ = (outerWeightNormalProjectionMatrix r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)).mulVec
      (fun h : Fin r ↦ x (p.1, h)) p.2
  rw [outerWeightNormalProjectionMatrix_mulVec]
  rfl

/-- A projected source basis column has the same scalar coefficient section
times the normal projection of its output basis vector. -/
theorem frozenChordJetChartSynthesis_projectedBasis_coordinate
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (k : Fin n) (i : Fin r) (j : Fin 10) (h : Fin r) :
    frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
      (chordJetNormalSourceProjection n r M e
        (EuclideanSpace.basisFun (Fin n × Fin r) ℝ (k, i))) (j, h) =
      (outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (EuclideanSpace.basisFun (Fin r) ℝ i) h) •
        frozenChordJetCoefficientL2 (M := M)
          fixed hn hfrequency e A target htarget k j := by
  rw [frozenChordJetChartSynthesis_apply_coordinate]
  simp_rw [chordJetNormalSourceProjection,
    actualNormalTensorProjection_apply_basisFun]
  classical
  simp

/-- The projected chart synthesis has exact column norm equal to a scalar
coefficient-column energy times the projected output-basis energy. -/
theorem norm_frozenChordJetChartSynthesis_projectedBasis_sq
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (k : Fin n) (i : Fin r) :
    ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
      (chordJetNormalSourceProjection n r M e
        (EuclideanSpace.basisFun (Fin n × Fin r) ℝ (k, i)))‖ ^ 2 =
      ‖outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2 *
        ∑ j : Fin 10,
          ‖frozenChordJetCoefficientL2 (M := M)
            fixed hn hfrequency e A target htarget k j‖ ^ 2 := by
  let v := outerWeightNormalProjection r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
    (EuclideanSpace.basisFun (Fin r) ℝ i)
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ p : Fin 10 × Fin r,
    ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
      (chordJetNormalSourceProjection n r M e
        (EuclideanSpace.basisFun (Fin n × Fin r) ℝ (k, i))) p‖ ^ 2) = _
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [frozenChordJetChartSynthesis_projectedBasis_coordinate]
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hv : ‖v‖ ^ 2 = ∑ h : Fin r, v h ^ 2 := EuclideanSpace.real_norm_sq_eq v
  rw [hv]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.mul_sum]

/-- The sum of scalar chart-column `L²` energies is the literal integrated
ten-component coefficient energy. -/
private theorem frozenChordJetCoefficientL2_energy_eq_chart
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    (∑ k : Fin n, ∑ j : Fin 10,
      ‖frozenChordJetCoefficientL2 (M := M)
        fixed hn hfrequency e A target htarget k j‖ ^ 2) =
      frozenChordJetChartCoefficientEnergy (M := M) fixed e A target := by
  have h := frozenChordJetChartSynthesis_columnEnergy_eq (M := M)
    fixed hn hfrequency e A target htarget
  simp_rw [show ∀ q : Fin n × Fin r,
    frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
      (EuclideanSpace.basisFun (Fin n × Fin r) ℝ q) =
    frozenChordJetChartColumn (M := M) fixed hn hfrequency e A target htarget q.1 q.2
    from fun q ↦ frozenChordJetChartSynthesis_basis
      fixed hn hfrequency e A target htarget q.1 q.2] at h
  simp_rw [norm_frozenChordJetChartColumn_sq] at h
  rw [← Finset.univ_product_univ, Finset.sum_product] at h
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  exact (mul_left_cancel₀ hr' h)

/-- The finite-rank trace of the actual normal-projected chart-L²
conditional covariance, computed from projected source basis columns. -/
def frozenChordJetProjectedL2CovarianceTrace
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) : ℝ :=
  (outerWeightVariance r : ℝ) *
    ∑ q : Fin n × Fin r,
      ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
        (chordJetNormalSourceProjection n r M e
          (EuclideanSpace.basisFun (Fin n × Fin r) ℝ q))‖ ^ 2

/-- The projected trace is the chart coefficient energy times the sum of
squared projected output-basis norms and the outer-row variance. -/
theorem frozenChordJetProjectedL2CovarianceTrace_eq
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    frozenChordJetProjectedL2CovarianceTrace
      (M := M) fixed hn hfrequency e A target htarget =
      (outerWeightVariance r : ℝ) *
        (∑ i : Fin r,
          ‖outerWeightNormalProjection r
            (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
            (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2) *
        frozenChordJetChartCoefficientEnergy (M := M) fixed e A target := by
  unfold frozenChordJetProjectedL2CovarianceTrace
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [norm_frozenChordJetChartSynthesis_projectedBasis_sq]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.mul_sum]
  rw [frozenChordJetCoefficientL2_energy_eq_chart fixed hn hr hfrequency e A target htarget]
  ring

/-- The selected normal projection has at most `r` units of output-basis
energy. -/
private theorem normalProjection_basis_energy_le
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) :
    (∑ i : Fin r,
      ‖outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2) ≤ (r : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
      have h := (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)ᗮ
        |>.norm_starProjection_apply_le (EuclideanSpace.basisFun (Fin r) ℝ i)
      have hb : ‖EuclideanSpace.basisFun (Fin r) ℝ i‖ = 1 := by simp
      have hnorm : ‖outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ≤ 1 := by
        change ‖((outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)ᗮ).starProjection
          (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ≤ 1
        simpa only [hb] using h
      simpa only [one_pow] using
        (sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))).mpr hnorm
    _ = r := by simp

/-- The actual normal-projected chart-L² covariance trace is bounded by
one third of the concrete integrated coefficient energy. -/
theorem frozenChordJetProjectedL2CovarianceTrace_le_chartEnergy_div_three
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    frozenChordJetProjectedL2CovarianceTrace
      (M := M) fixed hn hfrequency e A target htarget ≤
        frozenChordJetChartCoefficientEnergy (M := M) fixed e A target / 3 := by
  rw [frozenChordJetProjectedL2CovarianceTrace_eq fixed hn hr hfrequency
    e A target htarget]
  have hE : 0 ≤ frozenChordJetChartCoefficientEnergy (M := M) fixed e A target := by
    rw [← frozenChordJetCoefficientL2_energy_eq_chart
      fixed hn hr hfrequency e A target htarget]
    exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hQ := normalProjection_basis_energy_le n r M e
  calc
    (outerWeightVariance r : ℝ) *
      (∑ i : Fin r,
        ‖outerWeightNormalProjection r
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
          (EuclideanSpace.basisFun (Fin r) ℝ i)‖ ^ 2) *
        frozenChordJetChartCoefficientEnergy (M := M) fixed e A target ≤
      (outerWeightVariance r : ℝ) * (r : ℝ) *
        frozenChordJetChartCoefficientEnergy (M := M) fixed e A target := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQ NNReal.zero_le_coe) hE
    _ = _ := by
      rw [outerWeightVariance_coe]
      have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
      field_simp

/-- The unprojected chart-L² synthesis has operator energy bounded by the
unreplicated coefficient energy. This retains the `1/r` covariance scale. -/
theorem frozenChordJetChartSynthesis_norm_sq_le_chartEnergy
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget‖ ^ 2 ≤
      frozenChordJetChartCoefficientEnergy (M := M) fixed e A target := by
  let S := frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
  let E := frozenChordJetChartCoefficientEnergy (M := M) fixed e A target
  let c : Fin 10 → Fin n → Lp ℝ 2
      (normalizedIntervalMeasure.prod normalizedIntervalMeasure) := fun j k ↦
    frozenChordJetCoefficientL2 (M := M) fixed hn hfrequency e A target htarget k j
  have hE : 0 ≤ E := by
    change 0 ≤ frozenChordJetChartCoefficientEnergy (M := M) fixed e A target
    rw [← frozenChordJetCoefficientL2_energy_eq_chart fixed hn hr hfrequency
      e A target htarget]
    exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hpoint (x : EuclideanSpace ℝ (Fin n × Fin r)) :
      ‖S x‖ ^ 2 ≤ E * ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ p : Fin 10 × Fin r, ‖S x p‖ ^ 2) ≤ E * ‖x‖ ^ 2
    rw [← Finset.univ_product_univ, Finset.sum_product]
    have hcoordinate (j : Fin 10) (i : Fin r) :
        ‖S x (j, i)‖ ^ 2 ≤
          (∑ k : Fin n, ‖c j k‖ * |x (k, i)|) ^ 2 := by
      have hnorm : ‖S x (j, i)‖ ≤ ∑ k : Fin n, ‖c j k‖ * |x (k, i)| := by
        rw [frozenChordJetChartSynthesis_apply_coordinate]
        calc
          ‖∑ k : Fin n, x (k, i) • c j k‖ ≤
              ∑ k : Fin n, ‖x (k, i) • c j k‖ := norm_sum_le _ _
          _ = ∑ k : Fin n, ‖c j k‖ * |x (k, i)| := by
            apply Finset.sum_congr rfl
            intro k _
            rw [norm_smul, Real.norm_eq_abs]
            ring
      exact (sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _))).mpr hnorm
    calc
      (∑ j : Fin 10, ∑ i : Fin r, ‖S x (j, i)‖ ^ 2) ≤
          ∑ j : Fin 10, ∑ i : Fin r,
            (∑ k : Fin n, ‖c j k‖ * |x (k, i)|) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hcoordinate j i
      _ ≤ (∑ j : Fin 10, ∑ k : Fin n, ‖c j k‖ ^ 2) *
          (∑ k : Fin n, ∑ i : Fin r, |x (k, i)| ^ 2) :=
        outerWeightTensorSynthesis_energy_le (fun j k ↦ ‖c j k‖)
          (fun k i ↦ |x (k, i)|)
      _ = E * ‖x‖ ^ 2 := by
        rw [Finset.sum_comm]
        rw [frozenChordJetCoefficientL2_energy_eq_chart fixed hn hr hfrequency
          e A target htarget]
        dsimp only [E]
        rw [EuclideanSpace.real_norm_sq_eq,
          ← Finset.univ_product_univ, Finset.sum_product]
        simp only [sq_abs]
  have hnorm : ‖S‖ ≤ Real.sqrt E := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : (Real.sqrt E * ‖x‖) ^ 2 = E * ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hE]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      (by rw [hsq]; exact hpoint x)
  calc
    ‖S‖ ^ 2 ≤ (Real.sqrt E) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hnorm
    _ = E := Real.sq_sqrt hE

/-- The covariance operator of the actual normal-projected chart-`L²`
Gaussian synthesis retains the `1/r` scale. -/
theorem frozenChordJetProjectedL2CovarianceOperator_norm_le
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    let T := (frozenChordJetChartSynthesis (M := M)
      fixed hn hfrequency e A target htarget).comp
        (chordJetNormalSourceProjection n r M e)
    ‖(outerWeightVariance r : ℝ) •
      (T.comp (ContinuousLinearMap.adjoint T))‖ ≤
        frozenChordJetChartCoefficientEnergy (M := M) fixed e A target /
          (3 * (r : ℝ)) := by
  intro T
  let S := frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget
  let P := chordJetNormalSourceProjection n r M e
  have hP : ‖P‖ ≤ 1 :=
    actualNormalTensorProjection_norm_le_one n r M n e
  have hT : ‖T‖ ≤ ‖S‖ := by
    calc
      ‖T‖ ≤ ‖S‖ * ‖P‖ := S.opNorm_comp_le P
      _ ≤ ‖S‖ * 1 := mul_le_mul_of_nonneg_left hP (norm_nonneg S)
      _ = ‖S‖ := mul_one _
  have hcomp : ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤
      frozenChordJetChartCoefficientEnergy (M := M) fixed e A target := by
    calc
      ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤
          ‖T‖ * ‖ContinuousLinearMap.adjoint T‖ := T.opNorm_comp_le _
      _ = ‖T‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]; ring
      _ ≤ ‖S‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hT
      _ ≤ frozenChordJetChartCoefficientEnergy (M := M) fixed e A target :=
        frozenChordJetChartSynthesis_norm_sq_le_chartEnergy
          fixed hn hr hfrequency e A target htarget
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (NNReal.zero_le_coe : 0 ≤ (outerWeightVariance r : ℝ))]
  calc
    (outerWeightVariance r : ℝ) * ‖T.comp (ContinuousLinearMap.adjoint T)‖ ≤
        (outerWeightVariance r : ℝ) *
          frozenChordJetChartCoefficientEnergy (M := M) fixed e A target :=
      mul_le_mul_of_nonneg_left hcomp NNReal.zero_le_coe
    _ = _ := by rw [outerWeightVariance_coe]; ring

#print axioms frozenChordJetProjectedL2CovarianceTrace_eq
#print axioms chordJetNormalSourceProjection_eq_normalFlatMap
#print axioms frozenChordJetProjectedL2CovarianceTrace_le_chartEnergy_div_three
#print axioms frozenChordJetProjectedL2CovarianceOperator_norm_le

end

end MMNNTrain
