import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetProjectedL2Covariance
import MMNNTrain.Initialization.Fields.ChordJets.InitializationChordJetActualNormalTensorChernoff
import MMNNTrain.Model.MathematicalAdapters.GaussianHilbertTraceOperatorTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightFlatStandardizedLaw

/-!
# Gaussian tail for the projected frozen chord chart-L² synthesis

The chart jet is viewed as a finite-rank random element of the ten-component
chart `L²` Hilbert space. This is a source-law estimate; it does not identify
the random element with an actual conditional chart field.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Projected chart synthesis driven by the canonical standardized source.
The square-root scaling converts source variance `1/3` to outer-weight
variance `1/(3r)`. -/
def scaledFrozenChordJetProjectedL2Synthesis
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    InitialAmplitudeEuclideanSpace (n * r) →L[ℝ]
      EuclideanSpace (Lp ℝ 2 (normalizedIntervalMeasure.prod normalizedIntervalMeasure))
        (Fin 10 × Fin r) :=
  Real.sqrt (1 / (r : ℝ)) •
    (((frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget).comp
      (actualNormalTensorProjection n r M n e)).comp
      (outerWeightFlatSourceReindex n r).toContinuousLinearMap)

/-- Source-basis energy is three times the covariance trace. -/
theorem scaledFrozenChordJetProjectedL2Synthesis_columnEnergy_eq_trace
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    (∑ m : Fin (n * r),
      ‖scaledFrozenChordJetProjectedL2Synthesis (M := M)
        fixed hn hfrequency e A target htarget
          (EuclideanSpace.basisFun (Fin (n * r)) ℝ m)‖ ^ 2) =
      3 * frozenChordJetProjectedL2CovarianceTrace
        (M := M) fixed hn hfrequency e A target htarget := by
  let T := (frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget).comp
      (actualNormalTensorProjection n r M n e)
  have hterm (q : Fin n × Fin r) :
      ‖scaledFrozenChordJetProjectedL2Synthesis (M := M)
        fixed hn hfrequency e A target htarget
          (EuclideanSpace.basisFun (Fin (n * r)) ℝ (finProdFinEquiv q))‖ ^ 2 =
      (1 / (r : ℝ)) *
        ‖T (EuclideanSpace.basisFun (Fin n × Fin r) ℝ q)‖ ^ 2 := by
    change ‖Real.sqrt (1 / (r : ℝ)) • T
      (outerWeightFlatSourceReindex n r
        (EuclideanSpace.basisFun (Fin (n * r)) ℝ (finProdFinEquiv q)))‖ ^ 2 = _
    rw [outerWeightFlatSourceReindex_basisFun, Equiv.symm_apply_apply,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ (1 / (r : ℝ)))]
  have hcoord : (∑ m : Fin (n * r),
      ‖scaledFrozenChordJetProjectedL2Synthesis (M := M)
        fixed hn hfrequency e A target htarget
          (EuclideanSpace.basisFun (Fin (n * r)) ℝ m)‖ ^ 2) =
      (1 / (r : ℝ)) * ∑ q : Fin n × Fin r,
        ‖T (EuclideanSpace.basisFun (Fin n × Fin r) ℝ q)‖ ^ 2 := by
    rw [show (∑ m : Fin (n * r),
      ‖scaledFrozenChordJetProjectedL2Synthesis (M := M)
        fixed hn hfrequency e A target htarget
          (EuclideanSpace.basisFun (Fin (n * r)) ℝ m)‖ ^ 2) =
      ∑ q : Fin n × Fin r,
        ‖scaledFrozenChordJetProjectedL2Synthesis (M := M)
          fixed hn hfrequency e A target htarget
            (EuclideanSpace.basisFun (Fin (n * r)) ℝ (finProdFinEquiv q))‖ ^ 2 by
        simpa using (Equiv.sum_comp (finProdFinEquiv : Fin n × Fin r ≃ Fin (n * r))
          (fun m ↦ ‖scaledFrozenChordJetProjectedL2Synthesis (M := M)
            fixed hn hfrequency e A target htarget
              (EuclideanSpace.basisFun (Fin (n * r)) ℝ m)‖ ^ 2)).symm]
    simp_rw [hterm]
    rw [Finset.mul_sum]
  rw [hcoord]
  unfold frozenChordJetProjectedL2CovarianceTrace
  rw [outerWeightVariance_coe]
  change (1 / (r : ℝ)) * ∑ q : Fin n × Fin r,
      ‖T (EuclideanSpace.basisFun (Fin n × Fin r) ℝ q)‖ ^ 2 =
    3 * (1 / (3 * (r : ℝ)) * ∑ q : Fin n × Fin r,
      ‖T (EuclideanSpace.basisFun (Fin n × Fin r) ℝ q)‖ ^ 2)
  ring

/-- The projected chart-L² synthesis of standardized amplitudes has the
same `exp (-r)` Gaussian tail as its finite covariance budget. -/
theorem measureReal_scaledFrozenChordJetProjectedL2Synthesis_norm_sq_tail
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    {K : ℝ} (hK : 0 < K)
    (henergy : frozenChordJetChartCoefficientEnergy (M := M) fixed e A target ≤ 3 * K) :
    (initializationProbabilitySpace (n * r) r :
      Measure (InitializationCoordinate (n * r) r → ℝ)).real
        {z | 6 * K ≤ ‖scaledFrozenChordJetProjectedL2Synthesis (M := M)
          fixed hn hfrequency e A target htarget
            (initializationStandardizedOutputAmplitudeEuclideanVector (n * r) r z)‖ ^ 2} ≤
      Real.exp (-(r : ℝ)) := by
  let S := scaledFrozenChordJetProjectedL2Synthesis (M := M)
    fixed hn hfrequency e A target htarget
  let U := frozenChordJetChartSynthesis (M := M)
    fixed hn hfrequency e A target htarget
  let P := actualNormalTensorProjection n r M n e
  let T := U.comp P
  let R := (outerWeightFlatSourceReindex n r).toContinuousLinearMap
  let E := frozenChordJetChartCoefficientEnergy (M := M) fixed e A target
  have hnr : n * r ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hn hr)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have htrace : (∑ m : Fin (n * r),
      ‖S (EuclideanSpace.basisFun (Fin (n * r)) ℝ m)‖ ^ 2) ≤ 3 * K := by
    rw [show (∑ m : Fin (n * r),
      ‖S (EuclideanSpace.basisFun (Fin (n * r)) ℝ m)‖ ^ 2) =
      3 * frozenChordJetProjectedL2CovarianceTrace
        (M := M) fixed hn hfrequency e A target htarget from
      scaledFrozenChordJetProjectedL2Synthesis_columnEnergy_eq_trace
        fixed hn hr hfrequency e A target htarget]
    calc
      3 * frozenChordJetProjectedL2CovarianceTrace
          (M := M) fixed hn hfrequency e A target htarget ≤ 3 * (E / 3) := by
        exact mul_le_mul_of_nonneg_left
          (frozenChordJetProjectedL2CovarianceTrace_le_chartEnergy_div_three
            fixed hn hr hfrequency e A target htarget) (by norm_num)
      _ = E := by ring
      _ ≤ 3 * K := henergy
  have hT : ‖T‖ ^ 2 ≤ E := by
    have hP : ‖P‖ ≤ 1 := actualNormalTensorProjection_norm_le_one n r M n e
    have hnorm : ‖T‖ ≤ ‖U‖ := by
      calc
        ‖T‖ ≤ ‖U‖ * ‖P‖ := U.opNorm_comp_le P
        _ ≤ ‖U‖ * 1 := mul_le_mul_of_nonneg_left hP (norm_nonneg U)
        _ = ‖U‖ := mul_one _
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm).trans
      (frozenChordJetChartSynthesis_norm_sq_le_chartEnergy
        fixed hn hr hfrequency e A target htarget)
  have hR : ‖R‖ ≤ 1 := by
    apply R.opNorm_le_bound (by norm_num)
    intro x
    change ‖outerWeightFlatSourceReindex n r x‖ ≤ 1 * ‖x‖
    simp
  have hS : ‖S‖ ≤ Real.sqrt (1 / (r : ℝ)) * ‖T‖ := by
    change ‖Real.sqrt (1 / (r : ℝ)) • T.comp R‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      Real.sqrt (1 / (r : ℝ)) * ‖T.comp R‖ ≤
          Real.sqrt (1 / (r : ℝ)) * (‖T‖ * ‖R‖) :=
        mul_le_mul_of_nonneg_left (T.opNorm_comp_le R) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (1 / (r : ℝ)) * ‖T‖ := by
        exact mul_le_mul_of_nonneg_left
          (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hR (norm_nonneg T))
          (Real.sqrt_nonneg _)
  have hSsq : ‖S‖ ^ 2 ≤ (1 / (r : ℝ)) * E := by
    calc
      ‖S‖ ^ 2 ≤ (Real.sqrt (1 / (r : ℝ)) * ‖T‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr hS
      _ = (1 / (r : ℝ)) * ‖T‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (1 / (r : ℝ)) * E :=
        mul_le_mul_of_nonneg_left hT (by positivity)
  have hgram : ‖S.comp (ContinuousLinearMap.adjoint S)‖ = ‖S‖ ^ 2 := by
    have h := ContinuousLinearMap.norm_adjoint_comp_self
      (ContinuousLinearMap.adjoint S)
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    simpa only [LinearIsometryEquiv.norm_map, pow_two] using h
  have hcov : ‖(1 / 3 : ℝ) •
      (S.comp (ContinuousLinearMap.adjoint S))‖ ≤ K / (r : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), hgram]
    calc
      (1 / 3 : ℝ) * ‖S‖ ^ 2 ≤ (1 / 3 : ℝ) * ((1 / (r : ℝ)) * E) :=
        mul_le_mul_of_nonneg_left hSsq (by norm_num)
      _ = E / (3 * (r : ℝ)) := by ring
      _ ≤ (3 * K) / (3 * (r : ℝ)) :=
        div_le_div_of_nonneg_right henergy (by positivity)
      _ = K / (r : ℝ) := by
        field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)]
  exact measureReal_finiteHilbertGaussian_norm_sq_ge_six_trace_exp_neg_rank
    S hnr hr hK htrace hcov

/-- The source tail expressed using the scaled flat outer matrix, which is
the form used by the actual conditional chart-`L²` kernel. -/
theorem measureReal_frozenChordJetProjectedL2_flatSource_norm_sq_tail
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n) (hr : 0 < r)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    {K : ℝ} (hK : 0 < K)
    (henergy : frozenChordJetChartCoefficientEnergy (M := M) fixed e A target ≤ 3 * K) :
    (initializationProbabilitySpace (n * r) r :
      Measure (InitializationCoordinate (n * r) r → ℝ)).real
        {z | 6 * K ≤
          ‖frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
            (actualNormalTensorProjection n r M n e
              (scaledStandardizedAmplitudeFlatVector n r z))‖ ^ 2} ≤
      Real.exp (-(r : ℝ)) := by
  have hpoint (z : InitializationCoordinate (n * r) r → ℝ) :
      scaledFrozenChordJetProjectedL2Synthesis (M := M)
        fixed hn hfrequency e A target htarget
          (initializationStandardizedOutputAmplitudeEuclideanVector (n * r) r z) =
      frozenChordJetChartSynthesis (M := M) fixed hn hfrequency e A target htarget
        (actualNormalTensorProjection n r M n e
          (scaledStandardizedAmplitudeFlatVector n r z)) := by
    rw [scaledStandardizedAmplitudeFlatVector_eq_reindex]
    simp [scaledFrozenChordJetProjectedL2Synthesis, map_smul]
  simpa only [← hpoint] using
    (measureReal_scaledFrozenChordJetProjectedL2Synthesis_norm_sq_tail
      fixed hn hr hfrequency e A target htarget hK henergy)

#print axioms measureReal_scaledFrozenChordJetProjectedL2Synthesis_norm_sq_tail
#print axioms measureReal_frozenChordJetProjectedL2_flatSource_norm_sq_tail

end

end MMNNTrain
