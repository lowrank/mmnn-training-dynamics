import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowFourthEnvironmentEvent
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationProjectedRowNetScheduledScaleBudget
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightUniformProjectedEnergySharp
import MMNNTrain.Model.Calculus.PopulationLoss
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
## Mathematical correspondence

Role: Uniform synthesis paper estimates.
Mathematical content: Projected outer-row covariance bounds yield uniform pointwise and source-L2
synthesis norm estimates on a high-probability event.
Lean entry: `eventually_initializationUniformSynthesisBounds`.
Manuscript references (secondary): `lem: S op`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Uniform synthesis bounds (`MMNN_GD.tex`, `lem: S op`)

This paper-result file records the simultaneous sine and cosine-tangent
synthesis estimates on the exact row-covariance condition used in the proof.
The finite Gaussian sphere net supplies the sample-covariance event. Its
sharp threshold transfers to the full row operator by absorbing the net error
into the operator norm. A separate row-fourth wrapper retains the row-norm
cap for downstream uses; the displayed synthesis bounds need only covariance.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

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

private theorem initializationUniformSynthesisOperatorBounds_of_rowCovariance
    {n r : ℕ} (hr : 0 < r)
    (W : Fin n → Fin r → ℝ) (B : Fin n → ℝ) (Θ : ℝ → Fin r → ℝ)
    (hcov : paperOuterRowCovarianceBound W) :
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
  refine ⟨?_, ?_, ?_⟩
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
  exact ⟨hrow, initializationUniformSynthesisOperatorBounds_of_rowCovariance
    hr W B Θ hcov⟩

/-- A unit-sphere net estimate controls the full outer-row operator without
paying a Frobenius-energy truncation term.  The mesh error is absorbed into
the operator norm itself. -/
private theorem norm_paperOuterRowLinearMap_le_of_projectedEnergyGridBound
    {n r : ℕ} (hr : 25 ≤ r) (W : Fin n → Fin r → ℝ) {T : ℝ}
    (hgrid : ∀ v ∈ finiteUnitSphereGridFunctions r,
      ∑ k, (∑ i, v i * W k i) ^ 2 ≤ T) :
    ‖paperOuterRowLinearMap W‖ ≤ (10 / 9 : ℝ) * Real.sqrt T := by
  have hrpos : 0 < r := by omega
  have hrReal : (25 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hT : 0 ≤ T := by
    let i₀ : Fin r := ⟨0, by omega⟩
    let w : Fin r → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have hw : ∑ i, w i ^ 2 = 1 := by simp [w]
    obtain ⟨v, hv, _⟩ := exists_finiteUnitSphereGridFunctions_cover hrpos w hw
    exact (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).trans (hgrid v hv)
  let F := paperOuterRowLinearMap W
  let N : ℝ := ‖F‖
  have hunit (x : EuclideanSpace ℝ (Fin r)) (hx : ‖x‖ = 1) :
      ‖F x‖ ≤ Real.sqrt T + N / 10 := by
    have hxSq : ∑ i, x i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hx]
      norm_num
    obtain ⟨v, hv, hvdist⟩ := exists_finiteUnitSphereGridFunctions_cover hrpos
      (fun i ↦ x i) hxSq
    change v ∈ Finset.univ.image (finiteUnitSphereGridFunction r) at hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    let y : EuclideanSpace ℝ (Fin r) :=
      WithLp.toLp 2 (finiteUnitSphereGridFunction r j)
    have hySq : ‖y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [y] using finiteUnitSphereGridFunction_unit j
    have hy : ‖y‖ = 1 := by nlinarith [norm_nonneg y]
    have hdistSq : ‖x - y‖ ^ 2 ≤ 1 / (4 * (r : ℝ)) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [y] using hvdist
    have hradSq : 1 / (4 * (r : ℝ)) ≤ (1 / 10 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (r : ℝ))]
      nlinarith
    have hdist : ‖x - y‖ ≤ 1 / 10 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      nlinarith
    have hFySq : ‖F y‖ ^ 2 ≤ T := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [F, paperOuterRowLinearMap, y, mul_comm] using
        hgrid (finiteUnitSphereGridFunction r j)
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hFy : ‖F y‖ ≤ Real.sqrt T := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      calc
        ‖F y‖ ^ 2 ≤ T := hFySq
        _ = Real.sqrt T ^ 2 := (Real.sq_sqrt hT).symm
    have hdecomp : F x = F y + F (x - y) := by
      calc
        F x = F (y + (x - y)) := by congr 1; abel
        _ = F y + F (x - y) := map_add F y (x - y)
    calc
      ‖F x‖ = ‖F y + F (x - y)‖ := by rw [hdecomp]
      _ ≤ ‖F y‖ + ‖F (x - y)‖ := norm_add_le _ _
      _ ≤ Real.sqrt T + N / 10 := by
        have hdiff := ContinuousLinearMap.le_opNorm F (x - y)
        have hdiff' : ‖F (x - y)‖ ≤ N / 10 := by
          calc
            ‖F (x - y)‖ ≤ N * ‖x - y‖ := by simpa [N] using hdiff
            _ ≤ N * (1 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_left hdist (norm_nonneg F)
            _ = N / 10 := by ring
        exact add_le_add hFy hdiff'
  have hC : 0 ≤ Real.sqrt T + N / 10 :=
    add_nonneg (Real.sqrt_nonneg _) (div_nonneg (norm_nonneg _) (by norm_num))
  have hbound (x : EuclideanSpace ℝ (Fin r)) :
      ‖F x‖ ≤ (Real.sqrt T + N / 10) * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℝ (Fin r) := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxnorm)]
      exact inv_mul_cancel₀ hxnorm.ne'
    have hxEq : x = ‖x‖ • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hxnorm.ne', one_smul]
    calc
      ‖F x‖ = ‖F (‖x‖ • u)‖ := congrArg (fun v ↦ ‖F v‖) hxEq
      _ = ‖x‖ * ‖F u‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
      _ ≤ ‖x‖ * (Real.sqrt T + N / 10) :=
        mul_le_mul_of_nonneg_left (hunit u hu) (norm_nonneg x)
      _ = (Real.sqrt T + N / 10) * ‖x‖ := by ring
  have hN : N ≤ Real.sqrt T + N / 10 := by
    simpa [N, F] using ContinuousLinearMap.opNorm_le_bound
      (paperOuterRowLinearMap W) hC hbound
  change ‖F‖ ≤ (10 / 9 : ℝ) * Real.sqrt T
  dsimp [N] at hN
  nlinarith [Real.sqrt_nonneg T]

/-- The finite-net covariance event implies the sharp row-covariance cap
used in `lem: S op`. -/
theorem paperOuterRowCovarianceBound_of_projectedEnergyGridBound
    {n r : ℕ} (hr : 25 ≤ r) (z : InitializationCoordinate n r → ℝ)
    {T : ℝ} (hT : T ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hgrid : ∀ v ∈ finiteUnitSphereGridFunctions r,
      initializationOuterWeightProjectedEnergy n r v z ≤ T) :
    paperOuterRowCovarianceBound (fun k i ↦ z (.outerWeight k i)) := by
  let W : Fin n → Fin r → ℝ := fun k i ↦ z (.outerWeight k i)
  have hgrid' : ∀ v ∈ finiteUnitSphereGridFunctions r,
      ∑ k, (∑ i, v i * W k i) ^ 2 ≤ T := by
    intro v hv
    simpa [W, initializationOuterWeightProjectedEnergy] using hgrid v hv
  have hN := norm_paperOuterRowLinearMap_le_of_projectedEnergyGridBound hr W hgrid'
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hT0 : 0 ≤ T := by
    obtain ⟨v, hv, _⟩ := exists_finiteUnitSphereGridFunctions_cover
      (show 0 < r by omega) (fun i : Fin r ↦ if i = ⟨0, by omega⟩ then 1 else 0) (by simp)
    exact (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).trans (hgrid' v hv)
  have hN2 : ‖paperOuterRowLinearMap W‖ ^ 2 ≤ (100 / 81 : ℝ) * T := by
    have hsq := (sq_le_sq₀ (norm_nonneg (paperOuterRowLinearMap W))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg T))).mpr hN
    nlinarith [Real.sq_sqrt hT0]
  have hratio : (50 / 81 : ℝ) * ((n : ℝ) / (r : ℝ)) ≤
      (2 / 3 : ℝ) * ((n : ℝ) / (r : ℝ)) := by
    have hnr : 0 ≤ (n : ℝ) / (r : ℝ) := div_nonneg (Nat.cast_nonneg _) hrpos.le
    nlinarith
  have hNbound : ‖paperOuterRowLinearMap W‖ ^ 2 ≤
      2 * (n : ℝ) / (3 * (r : ℝ)) := by
    calc
      ‖paperOuterRowLinearMap W‖ ^ 2 ≤ (100 / 81 : ℝ) * T := hN2
      _ ≤ (100 / 81 : ℝ) * ((n : ℝ) / (2 * (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hT (by norm_num)
      _ = (50 / 81 : ℝ) * ((n : ℝ) / (r : ℝ)) := by
        field_simp [ne_of_gt hrpos]
        ring
      _ ≤ (2 / 3 : ℝ) * ((n : ℝ) / (r : ℝ)) := hratio
      _ = 2 * (n : ℝ) / (3 * (r : ℝ)) := by ring
  intro u
  let q : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 u
  have henergy :
      ∑ k, (∑ i, u i * z (.outerWeight k i)) ^ 2 =
        ‖paperOuterRowLinearMap W q‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [W, q, paperOuterRowLinearMap, mul_comm]
  have hmap : ‖paperOuterRowLinearMap W q‖ ^ 2 ≤
      ‖paperOuterRowLinearMap W‖ ^ 2 * ‖q‖ ^ 2 := by
    calc
      ‖paperOuterRowLinearMap W q‖ ^ 2 ≤
          (‖paperOuterRowLinearMap W‖ * ‖q‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
            (ContinuousLinearMap.le_opNorm _ _)
      _ = ‖paperOuterRowLinearMap W‖ ^ 2 * ‖q‖ ^ 2 := by ring
  calc
    ∑ k, (∑ i, u i * z (.outerWeight k i)) ^ 2 =
        ‖paperOuterRowLinearMap W q‖ ^ 2 := henergy
    _ ≤ ‖paperOuterRowLinearMap W‖ ^ 2 * ‖q‖ ^ 2 := hmap
    _ ≤ (2 * (n : ℝ) / (3 * (r : ℝ))) * ‖q‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hNbound (sq_nonneg _)
    _ = (2 * (n : ℝ) / (3 * (r : ℝ))) * ∑ i, u i ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]

/-- Off the finite-net bad event, the row-covariance cap follows pathwise. -/
theorem paperOuterRowCovarianceBound_of_not_projectedEnergyFiniteNetBadEvent
    {n r : ℕ} (hr : 25 ≤ r) (z : InitializationCoordinate n r → ℝ)
    {T : ℝ} (hT : T ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hz : z ∉ initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r T) :
    paperOuterRowCovarianceBound (fun k i ↦ z (.outerWeight k i)) := by
  have hnot : ∀ u : finiteUnitSphereGridIndex r,
      ¬ T ≤ initializationOuterWeightProjectedEnergy n r
        (finiteUnitSphereGridFunction r u) z := by
    simpa [initializationOuterWeightProjectedEnergyFiniteNetBadEvent] using hz
  apply paperOuterRowCovarianceBound_of_projectedEnergyGridBound hr z hT
  intro v hv
  change v ∈ Finset.univ.image (finiteUnitSphereGridFunction r) at hv
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
  exact le_of_lt (lt_of_not_ge (hnot u))

/-- A calibrated projected-energy sphere net gives both the sharp
row-covariance cap off its bad event and the finite-net probability charge. -/
theorem paperOuterRowCovarianceFiniteNetEvent
    {n r : ℕ} (hr : 25 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (hT : initializationOuterWeightProjectedEnergyNetThreshold n r δ ≤
      (n : ℝ) / (2 * (r : ℝ))) :
    let bad := initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r
      (initializationOuterWeightProjectedEnergyNetThreshold n r δ)
    (∀ z ∉ bad,
      paperOuterRowCovarianceBound (fun k i ↦ z (.outerWeight k i))) ∧
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      bad ≤ δ := by
  let bad := initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r
    (initializationOuterWeightProjectedEnergyNetThreshold n r δ)
  refine ⟨?_, ?_⟩
  · intro z hz
    exact paperOuterRowCovarianceBound_of_not_projectedEnergyFiniteNetBadEvent hr z hT
      (by simpa [bad] using hz)
  · exact (initializationOuterWeightProjectedEnergy_finiteNetBadEvent_measureReal_le
      n r (by omega) hδ)

/-- Along the manuscript's logarithmic-rank schedule, the covariance cap
fails with probability at most `n⁻ᴰ` for every fixed `D > 0`. -/
theorem eventually_paperOuterRowCovarianceNetEvent
    (R D : ℝ) (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := (n : ℝ) ^ (-D)
      let bad := initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r
        (initializationOuterWeightProjectedEnergyNetThreshold n r δ)
      (∀ z ∉ bad,
        paperOuterRowCovarianceBound (fun k i ↦ z (.outerWeight k i))) ∧
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        bad ≤ δ := by
  have hscale := eventually_projectedRowNet_threshold_le_half_div_power_failure R D hR hD
  have hrank := (tendsto_logarithmicHiddenRank_atTop hR).eventually
    (eventually_ge_atTop 25)
  filter_upwards [hscale, hrank, eventually_ge_atTop 2] with n hscale hrank hn
  let r := logarithmicHiddenRank R n
  let δ := (n : ℝ) ^ (-D)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hT : initializationOuterWeightProjectedEnergyNetThreshold n r δ ≤
      (n : ℝ) / (2 * (r : ℝ)) := by
    simpa [r, δ] using hscale
  simpa [r, δ] using
    (paperOuterRowCovarianceFiniteNetEvent (n := n) (r := r) hrank hδ hT)

/-- TeX `lem: S op`, now with its probability event assembled: every hidden
curve satisfies both synthesis bounds outside a set of probability at most
`n⁻ᴰ`. -/
theorem eventually_initializationUniformSynthesisBounds
    (R D : ℝ) (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := (n : ℝ) ^ (-D)
      let bad := initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r
        (initializationOuterWeightProjectedEnergyNetThreshold n r δ)
      (∀ z ∉ bad, ∀ Θ : ℝ → Fin r → ℝ,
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
            2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ‖v‖)) ∧
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        bad ≤ δ := by
  have hcovEvent := eventually_paperOuterRowCovarianceNetEvent R D hR hD
  have hrankPos : ∀ᶠ n : ℕ in atTop, 0 < logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hR).eventually
      (eventually_gt_atTop 0)
  filter_upwards [hcovEvent, hrankPos] with n hcovEvent hrankPos
  let r := logarithmicHiddenRank R n
  let δ := (n : ℝ) ^ (-D)
  let bad := initializationOuterWeightProjectedEnergyFiniteNetBadEvent n r
    (initializationOuterWeightProjectedEnergyNetThreshold n r δ)
  change (∀ z ∉ bad, paperOuterRowCovarianceBound
      (fun k i ↦ z (.outerWeight k i))) ∧
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real bad ≤ δ at hcovEvent
  refine ⟨?_, hcovEvent.2⟩
  intro z hz Θ
  have hcov := hcovEvent.1 z (by simpa [bad] using hz)
  have hr : 0 < r := by simpa [r] using hrankPos
  exact initializationUniformSynthesisOperatorBounds_of_rowCovariance
    hr (fun k i ↦ z (.outerWeight k i))
      (fun k ↦ z (.outerBias k)) Θ hcov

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
#print axioms paperOuterRowCovarianceBound_of_projectedEnergyGridBound
#print axioms paperOuterRowCovarianceFiniteNetEvent
#print axioms eventually_paperOuterRowCovarianceNetEvent
#print axioms eventually_initializationUniformSynthesisBounds

end

end MMNNTrain
