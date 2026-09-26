import MMNNTrain.InitializationOuterRowFourthEnvironmentEvent
import MMNNTrain.PopulationLoss
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Uniform synthesis bounds (`MMNN_GD.tex`, `lem: S op`)

This paper-result file records the simultaneous sine and cosine-tangent
synthesis estimates on the exact row-covariance condition used in the proof.
The existing outer-row fourth-moment event supplies its row-norm side.  The
sample-covariance probability estimate at the manuscript's sharp constant is
kept separate: until that concentration ledger is formalized, the theorem is
the exact conditional deterministic implication.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The phase of outer row `k` along an arbitrary hidden curve. -/
def paperSynthesisPhase {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (Θ : ℝ → Fin r → ℝ) (k : Fin n) (x : ℝ) : ℝ :=
  B k + ∑ i, W k i * Θ x i

/-- The sine synthesis in `lem: S op`, evaluated pointwise. -/
def paperSineSynthesisPoint {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ)
    (Θ : ℝ → Fin r → ℝ) (v : EuclideanSpace ℝ (Fin n)) (x : ℝ) : ℝ :=
  ∑ k, v k * Real.sin (paperSynthesisPhase W B Θ k x)

/-- The cosine-tangent synthesis in `lem: S op`, evaluated pointwise. -/
def paperCosineTangentSynthesisPoint {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (B : Fin n → ℝ) (Θ : ℝ → Fin r → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (x : ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i ↦
    ∑ k, v k * W k i * Real.cos (paperSynthesisPhase W B Θ k x)

/-- The row-covariance hypothesis in the basis-free form used by both
synthesis estimates.  It is exactly `‖W u‖² ≤ (2n/(3r))‖u‖²`. -/
def paperOuterRowCovarianceBound {n r : ℕ} (W : Fin n → Fin r → ℝ) : Prop :=
  ∀ u : Fin r → ℝ,
    ∑ k, (∑ i, u i * W k i) ^ 2 ≤
      (2 * (n : ℝ) / (3 * (r : ℝ))) * ∑ i, u i ^ 2

/-- The row map whose adjoint applies the outer matrix to row coefficients. -/
private def paperOuterRowLinearMap {n r : ℕ} (W : Fin n → Fin r → ℝ) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ({ toFun := fun u : EuclideanSpace ℝ (Fin r) ↦
       WithLp.toLp 2 (fun k ↦ ∑ i, W k i * u i)
     map_add' := by
       intro u v
       ext k
       change (∑ i, W k i * (u i + v i)) =
         (∑ i, W k i * u i) + ∑ i, W k i * v i
       rw [← Finset.sum_add_distrib]
       apply Finset.sum_congr rfl
       intro i _
       ring
     map_smul' := by
       intro c u
       ext k
       change (∑ i, W k i * (c * u i)) = c * ∑ i, W k i * u i
       rw [Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro i _
       ring
   } : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).toContinuousLinearMap

/-- The row-covariance condition bounds both orientations of the finite
outer-weight matrix by `sqrt (2n/(3r))`. -/
private theorem norm_paperOuterRowLinearMap_le {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (hcov : paperOuterRowCovarianceBound W) :
    ‖paperOuterRowLinearMap W‖ ≤ Real.sqrt (2 * (n : ℝ) / (3 * (r : ℝ))) := by
  let C : ℝ := 2 * (n : ℝ) / (3 * (r : ℝ))
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hrow (u : EuclideanSpace ℝ (Fin r)) :
      ‖paperOuterRowLinearMap W u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ k, (∑ i, W k i * u i) ^ 2 ≤
          (2 * (n : ℝ) / (3 * (r : ℝ))) * ∑ i, u i ^ 2 := by
        simpa [mul_comm] using hcov (fun i ↦ u i)
      _ = C * ∑ i, u i ^ 2 := by rfl
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C)
  intro u
  have hsqrt : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC
  have hnonneg : 0 ≤ Real.sqrt C * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) hnonneg).mp
  calc
    ‖paperOuterRowLinearMap W u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := hrow u
    _ = (Real.sqrt C * ‖u‖) ^ 2 := by rw [mul_pow, hsqrt]

/-- Pointwise cosine multiplication is a contraction on coefficient vectors. -/
private theorem norm_paperCosineCoefficient_le {n r : ℕ}
    (B : Fin n → ℝ) (W : Fin n → Fin r → ℝ) (Θ : ℝ → Fin r → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    ‖WithLp.toLp 2 (fun k : Fin n ↦
      v k * Real.cos (paperSynthesisPhase W B Θ k x))‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  calc
    (∑ k, (v k * Real.cos (paperSynthesisPhase W B Θ k x)) ^ 2) ≤
        ∑ k, v k ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)
    _ = ∑ k, v k ^ 2 := rfl

/-- The coordinate formula for the adjoint of the empirical row map. -/
private theorem paperOuterRowLinearMap_adjoint_apply {n r : ℕ}
    (W : Fin n → Fin r → ℝ) (a : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    (ContinuousLinearMap.adjoint (paperOuterRowLinearMap W) a) i =
      ∑ k, a k * W k i := by
  calc
    (ContinuousLinearMap.adjoint (paperOuterRowLinearMap W) a) i =
        inner ℝ (EuclideanSpace.basisFun (Fin r) ℝ i)
          (ContinuousLinearMap.adjoint (paperOuterRowLinearMap W) a) := by
          rw [EuclideanSpace.basisFun_inner]
    _ = inner ℝ (paperOuterRowLinearMap W (EuclideanSpace.basisFun (Fin r) ℝ i)) a :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ∑ k, a k * W k i := by
      simp [paperOuterRowLinearMap, PiLp.inner_apply, EuclideanSpace.basisFun_apply,
        mul_comm]

/-- On the exact row-covariance condition, the pointwise cosine tangent
matrix has norm at most `sqrt (2n/(3r))`, uniformly in the phase curve. -/
private theorem paperCosineTangentSynthesisPoint_norm_le_of_rowCovariance
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ) (Θ : ℝ → Fin r → ℝ)
    (hcov : paperOuterRowCovarianceBound W) (v : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
    ‖paperCosineTangentSynthesisPoint W B Θ v x‖ ≤
      Real.sqrt (2 * (n : ℝ) / (3 * (r : ℝ))) * ‖v‖ := by
  let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦
    v k * Real.cos (paperSynthesisPhase W B Θ k x)
  have hadj : paperCosineTangentSynthesisPoint W B Θ v x =
      ContinuousLinearMap.adjoint (paperOuterRowLinearMap W) a := by
    ext i
    rw [paperOuterRowLinearMap_adjoint_apply]
    simp only [paperCosineTangentSynthesisPoint, a]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hadjNorm : ‖ContinuousLinearMap.adjoint (paperOuterRowLinearMap W)‖ =
      ‖paperOuterRowLinearMap W‖ := by
    rw [LinearIsometryEquiv.norm_map]
  calc
    ‖paperCosineTangentSynthesisPoint W B Θ v x‖ =
        ‖ContinuousLinearMap.adjoint (paperOuterRowLinearMap W) a‖ := congrArg norm hadj
    _ ≤ ‖ContinuousLinearMap.adjoint (paperOuterRowLinearMap W)‖ * ‖a‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖paperOuterRowLinearMap W‖ * ‖a‖ := by rw [hadjNorm]
    _ ≤ Real.sqrt (2 * (n : ℝ) / (3 * (r : ℝ))) * ‖v‖ := by
      gcongr
      · exact norm_paperOuterRowLinearMap_le W hcov
      · exact norm_paperCosineCoefficient_le B W Θ v x

/-- On a probability space, a pointwise bound gives the same normalized
`L²` bound. -/
private theorem eLpNorm_le_of_forall_norm_bound {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (C : ℝ)
    (hbound : ∀ x, ‖f x‖ ≤ C) :
    eLpNorm f (2 : ENNReal) normalizedIntervalMeasure ≤ ENNReal.ofReal C := by
  have h := eLpNorm_le_of_ae_bound (p := (2 : ENNReal))
    (μ := normalizedIntervalMeasure) (f := f) (C := C)
    (Filter.Eventually.of_forall hbound)
  rw [normalizedIntervalMeasure_univ] at h
  simpa using h

/-- TeX `lem: S op`: assuming the stated row-covariance condition, both
syntheses have the manuscript bounds for every hidden curve.
The row-fourth event is included to retain the accompanying max-row control;
the displayed synthesis inequalities themselves use only covariance. -/
theorem initializationUniformSynthesisBounds_of_rowCovariance
    {n r : ℕ} (hr : 0 < r)
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ) (Θ : ℝ → Fin r → ℝ)
    (hrow : ∀ k, ∑ i, W k i ^ 2 ≤ 1)
    (hcov : paperOuterRowCovarianceBound W) :
    (∀ k, ∑ i, W k i ^ 2 ≤ 1) ∧
    (∀ v : EuclideanSpace ℝ (Fin n),
      eLpNorm (paperSineSynthesisPoint W B Θ v) 2 normalizedIntervalMeasure ≤
        ENNReal.ofReal (2 * Real.sqrt (n : ℝ) * ‖v‖)) ∧
    (∀ v : EuclideanSpace ℝ (Fin n),
      eLpNorm (paperCosineTangentSynthesisPoint W B Θ v) 2
        normalizedIntervalMeasure ≤
        ENNReal.ofReal (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ‖v‖)) ∧
    (∀ v x, ‖paperCosineTangentSynthesisPoint W B Θ v x‖ ≤
      2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ‖v‖) := by
  have hrReal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hSbound (v : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
      ‖paperSineSynthesisPoint W B Θ v x‖ ≤
        Real.sqrt (n : ℝ) * ‖v‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun k ↦ v k) (fun k ↦ Real.sin (paperSynthesisPhase W B Θ k x))
    have hsum :
        (∑ k, v k * Real.sin (paperSynthesisPhase W B Θ k x)) ^ 2 ≤
          (n : ℝ) * ‖v‖ ^ 2 := by
      calc
        _ ≤ (∑ k, v k ^ 2) *
            (∑ k, Real.sin (paperSynthesisPhase W B Θ k x) ^ 2) := hcs
        _ ≤ (∑ k, v k ^ 2) * (n : ℝ) := by
          have hsine :
              (∑ k, Real.sin (paperSynthesisPhase W B Θ k x) ^ 2) ≤ (n : ℝ) := by
            calc
              (∑ k, Real.sin (paperSynthesisPhase W B Θ k x) ^ 2) ≤
                  ∑ _k : Fin n, (1 : ℝ) :=
                Finset.sum_le_sum fun k _ ↦ Real.sin_sq_le_one _
              _ = (n : ℝ) := by simp
          exact mul_le_mul_of_nonneg_left hsine
            (Finset.sum_nonneg fun k _ ↦ sq_nonneg (v k))
        _ = (n : ℝ) * ‖v‖ ^ 2 := by
          rw [← EuclideanSpace.real_norm_sq_eq]
          ring
    have hnonneg : 0 ≤ Real.sqrt (n : ℝ) * ‖v‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) hnonneg).mp
    simpa [paperSineSynthesisPoint, Real.norm_eq_abs,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using hsum
  have hTpoint (v : EuclideanSpace ℝ (Fin n)) (x : ℝ) :
      ‖paperCosineTangentSynthesisPoint W B Θ v x‖ ≤
        Real.sqrt (2 * (n : ℝ) / (3 * (r : ℝ))) * ‖v‖ :=
    paperCosineTangentSynthesisPoint_norm_le_of_rowCovariance W B Θ hcov v x
  have hSreal (v : EuclideanSpace ℝ (Fin n)) :
      Real.sqrt (n : ℝ) * ‖v‖ ≤ 2 * Real.sqrt (n : ℝ) * ‖v‖ := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (norm_nonneg v)]
  have hTreal (v : EuclideanSpace ℝ (Fin n)) :
      Real.sqrt (2 * (n : ℝ) / (3 * (r : ℝ))) * ‖v‖ ≤
        2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ‖v‖ := by
    have hcoef : 2 * (n : ℝ) / (3 * (r : ℝ)) ≤ 4 * ((n : ℝ) / (r : ℝ)) := by
      have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrReal
      field_simp [hrne]
      nlinarith [hnnonneg]
    have hsqrt := Real.sqrt_le_sqrt hcoef
    have hroot : Real.sqrt (4 * ((n : ℝ) / (r : ℝ))) =
        2 * Real.sqrt ((n : ℝ) / (r : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have hcoef' : Real.sqrt (2 * (n : ℝ) / (3 * (r : ℝ))) ≤
        2 * Real.sqrt ((n : ℝ) / (r : ℝ)) := by simpa [hroot] using hsqrt
    exact mul_le_mul_of_nonneg_right hcoef' (norm_nonneg v)
  refine ⟨hrow, ?_, ?_, ?_⟩
  · intro v
    apply le_trans (eLpNorm_le_of_forall_norm_bound
      (paperSineSynthesisPoint W B Θ v) (Real.sqrt (n : ℝ) * ‖v‖) (hSbound v))
    exact ENNReal.ofReal_le_ofReal (hSreal v)
  · intro v
    apply le_trans (eLpNorm_le_of_forall_norm_bound
      (paperCosineTangentSynthesisPoint W B Θ v)
      (Real.sqrt (2 * (n : ℝ) / (3 * (r : ℝ))) * ‖v‖)
      (hTpoint v))
    exact ENNReal.ofReal_le_ofReal (hTreal v)
  · intro v x
    calc
      ‖paperCosineTangentSynthesisPoint W B Θ v x‖ ≤
          Real.sqrt (2 * (n : ℝ) / (3 * (r : ℝ))) * ‖v‖ := hTpoint v x
      _ ≤ 2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ‖v‖ := hTreal v

/-- The conditional lemma can be installed on the existing concrete
row-fourth good event; its first conjunct is precisely the row norm cap in
the TeX proof. -/
theorem initializationUniformSynthesisBounds_of_rowFourthEvent
    {n r : ℕ} (hr : 0 < r)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationOuterRowFourthConcreteGoodEvent n r)
    (Θ : ℝ → Fin r → ℝ)
    (hcov : paperOuterRowCovarianceBound (fun k i ↦ z (.outerWeight k i))) :
    (∀ k, ∑ i, z (.outerWeight k i) ^ 2 ≤ 1) ∧
    (∀ v : EuclideanSpace ℝ (Fin n),
      eLpNorm (paperSineSynthesisPoint
        (fun k i ↦ z (.outerWeight k i))
        (fun k ↦ z (.outerBias k)) Θ v) 2 normalizedIntervalMeasure ≤
        ENNReal.ofReal (2 * Real.sqrt (n : ℝ) * ‖v‖)) ∧
    (∀ v : EuclideanSpace ℝ (Fin n),
      eLpNorm (paperCosineTangentSynthesisPoint
        (fun k i ↦ z (.outerWeight k i))
        (fun k ↦ z (.outerBias k)) Θ v) 2 normalizedIntervalMeasure ≤
        ENNReal.ofReal (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ‖v‖)) ∧
    (∀ v x, ‖paperCosineTangentSynthesisPoint
        (fun k i ↦ z (.outerWeight k i))
        (fun k ↦ z (.outerBias k)) Θ v x‖ ≤
      2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ‖v‖) := by
  rcases hz with ⟨hrow, _⟩
  exact initializationUniformSynthesisBounds_of_rowCovariance hr
    (fun k i ↦ z (.outerWeight k i)) (fun k ↦ z (.outerBias k)) Θ hrow hcov

#print axioms initializationUniformSynthesisBounds_of_rowCovariance
#print axioms initializationUniformSynthesisBounds_of_rowFourthEvent

end

end MMNNTrain
