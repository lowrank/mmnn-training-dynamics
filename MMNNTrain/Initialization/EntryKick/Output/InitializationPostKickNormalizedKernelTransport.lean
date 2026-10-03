import MMNNTrain.Model.Operators.NormalizedTangentEnergy
import MMNNTrain.Model.Operators.L2TangentCoordinateEnergy
import MMNNTrain.Model.Operators.NormalizedL2TangentOperator
import MMNNTrain.Scaffold.LinearAlgebra.FiniteRankL2Energy
import MMNNTrain.Model.Operators.OuterFeatureL2StoppedBall
import MMNNTrain.Model.Operators.OuterCovarianceUpperBound
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Normalized two-block tangent-kernel transport

Paper-result owner for TeX `prop: kernel perturbation`
(`MMNN_GD.tex:4782–4788`).

The constant tangent block cancels.  This file records the exact operator
product-difference estimate for the moving amplitude and hidden blocks at
the dimensionless radius scale used in the manuscript, and identifies the
block syntheses with the finite-rank `L²` realization of the actual MMNN
tangent feature.  The six synthesis estimates needed to instantiate the
paper's radius/event hypotheses remain explicit inputs.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The hidden-parameter coordinates of the actual MMNN tangent feature. -/
abbrev HiddenTangentCoordinate (n r : ℕ) := Fin r ⊕ (Fin r × Fin n)

/-- The concrete hidden-coordinate `L²` features: one hidden-bias derivative
and all hidden-weight derivatives for each unit. -/
def hiddenTangentCoordinateFeatureL2 {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) :
    HiddenTangentCoordinate n r → Lp ℝ 2 normalizedIntervalMeasure
  | .inl i => tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i)
  | .inr (i, j) => tangentCoordinateFeatureL2 fixed parameters (.hiddenWeight i j)

/-- Finite Hilbert synthesis of an `L²` feature family. -/
noncomputable def finiteL2FeatureSynthesis {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℝ 2 normalizedIntervalMeasure) :
  EuclideanSpace ℝ ι →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  ({ toFun := fun ξ ↦ ∑ i, (EuclideanSpace.equiv ι ℝ ξ) i • φ i
     map_add' := by
       intro ξ ζ
       simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
     map_smul' := by
       intro c ξ
       simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
       rfl
   } : EuclideanSpace ℝ ι →ₗ[ℝ] Lp ℝ 2 normalizedIntervalMeasure).toContinuousLinearMap

/-- Finite feature synthesis on a Euclidean coordinate vector expands in the
standard orthonormal coordinate basis. -/
private theorem finiteL2FeatureSynthesis_apply_sum_basisFun {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℝ 2 normalizedIntervalMeasure) (ξ : EuclideanSpace ℝ ι) :
    finiteL2FeatureSynthesis φ ξ =
      ∑ i, ξ i • finiteL2FeatureSynthesis φ (EuclideanSpace.basisFun ι ℝ i) := by
  nth_rw 1 [← (EuclideanSpace.basisFun ι ℝ).sum_repr ξ]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr]

private theorem finiteL2FeatureSynthesis_basisFun {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℝ 2 normalizedIntervalMeasure) (i : ι) :
    finiteL2FeatureSynthesis φ (EuclideanSpace.basisFun ι ℝ i) = φ i := by
  classical
  simp [finiteL2FeatureSynthesis, EuclideanSpace.basisFun_apply]

/-- The operator norm of a finite `L²` feature synthesis is bounded by the
Euclidean energy of its columns.  This is the finite-dimensional
Hilbert--Schmidt-to-operator-norm estimate, with no dimension loss. -/
theorem finiteL2FeatureSynthesis_norm_le_columnEnergy
    {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    ‖finiteL2FeatureSynthesis φ‖ ≤ Real.sqrt (∑ i, ‖φ i‖ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro ξ
  have hCauchy := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι)
    (fun i ↦ |ξ i|) (fun i ↦ ‖φ i‖)
  have hcoord : (∑ i, |ξ i| ^ 2) = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [sq_abs]
  calc
    ‖finiteL2FeatureSynthesis φ ξ‖ = ‖∑ i, ξ i • φ i‖ := rfl
    _ ≤ ∑ i, ‖ξ i • φ i‖ := norm_sum_le _ _
    _ = ∑ i, |ξ i| * ‖φ i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ i, |ξ i| ^ 2) * Real.sqrt (∑ i, ‖φ i‖ ^ 2) := hCauchy
    _ = ‖ξ‖ * Real.sqrt (∑ i, ‖φ i‖ ^ 2) := by
      rw [hcoord, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ = Real.sqrt (∑ i, ‖φ i‖ ^ 2) * ‖ξ‖ := by ring

/-- Feature synthesis is linear in its columns, so its difference is the
synthesis of the columnwise differences. -/
theorem finiteL2FeatureSynthesis_sub_eq
    {ι : Type*} [Fintype ι]
    (φ ψ : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    finiteL2FeatureSynthesis φ - finiteL2FeatureSynthesis ψ =
      finiteL2FeatureSynthesis (fun i ↦ φ i - ψ i) := by
  apply ContinuousLinearMap.ext
  intro ξ
  change (∑ i, ξ i • φ i) - (∑ i, ξ i • ψ i) =
    ∑ i, ξ i • (φ i - ψ i)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_sub]

/-- The same column-energy estimate applies directly to a difference of
finite `L²` feature syntheses. -/
theorem finiteL2FeatureSynthesis_norm_sub_le_columnEnergy
    {ι : Type*} [Fintype ι]
    (φ ψ : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    ‖finiteL2FeatureSynthesis φ - finiteL2FeatureSynthesis ψ‖ ≤
      Real.sqrt (∑ i, ‖φ i - ψ i‖ ^ 2) := by
  rw [finiteL2FeatureSynthesis_sub_eq]
  exact finiteL2FeatureSynthesis_norm_le_columnEnergy _

/-- The covariance of a finite Euclidean synthesis is exactly the finite-rank
operator generated by its concrete feature columns. -/
private theorem finiteL2FeatureSynthesis_comp_adjoint {ι : Type*} [Fintype ι]
    (φ : ι → Lp ℝ 2 normalizedIntervalMeasure) :
    (finiteL2FeatureSynthesis φ).comp
        (ContinuousLinearMap.adjoint (finiteL2FeatureSynthesis φ)) =
      finiteRankL2EnergyOperator normalizedIntervalMeasure φ := by
  ext f
  rw [ContinuousLinearMap.comp_apply,
    finiteL2FeatureSynthesis_apply_sum_basisFun]
  have hadj (i : ι) : ContinuousLinearMap.adjoint (finiteL2FeatureSynthesis φ) f i =
      inner ℝ (φ i) f := by
    calc
      _ = inner ℝ (EuclideanSpace.basisFun ι ℝ i)
          (ContinuousLinearMap.adjoint (finiteL2FeatureSynthesis φ) f) := by
            rw [EuclideanSpace.basisFun_inner]
      _ = inner ℝ
          (finiteL2FeatureSynthesis φ (EuclideanSpace.basisFun ι ℝ i)) f := by
            rw [ContinuousLinearMap.adjoint_inner_right]
      _ = inner ℝ (φ i) f := by
            rw [finiteL2FeatureSynthesis_basisFun]
  simp_rw [hadj, finiteL2FeatureSynthesis_basisFun]
  simp [finiteRankL2EnergyOperator, InnerProductSpace.rankOne_apply]

/-- The actual output-amplitude block synthesis in source `L²`, with the
normalization left unscaled so its covariance is the unnormalized block in
the manuscript's `n⁻¹ J J*` decomposition. -/
noncomputable def tangentAmplitudeBlockSynthesis {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  finiteL2FeatureSynthesis (fun k ↦
    tangentCoordinateFeatureL2 fixed parameters (.outputAmplitude k))

/-- The output-amplitude synthesis has operator norm at most `√n`, since
each of its `n` outer-sine columns has normalized `L²` norm at most one. -/
theorem norm_tangentAmplitudeBlockSynthesis_le_sqrt_width
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    ‖tangentAmplitudeBlockSynthesis fixed parameters‖ ≤ Real.sqrt (n : ℝ) := by
  rw [tangentAmplitudeBlockSynthesis]
  apply (finiteL2FeatureSynthesis_norm_le_columnEnergy _).trans
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _k : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [← outerFeatureL2_eq_tangentCoordinateFeatureL2_outputAmplitude]
      have hnorm := norm_outerFeatureL2_le_one fixed parameters k
      simpa only [one_pow] using
        (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 hnorm
    _ = (n : ℝ) := by simp

/-- Uniform columnwise outer-feature motion controls the full amplitude
synthesis displacement with only the natural `√n` factor. -/
theorem norm_tangentAmplitudeBlockSynthesis_sub_le_of_outerFeatureL2
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) {d : ℝ} (hd : 0 ≤ d)
    (hfeature : ∀ k : Fin n,
      ‖outerFeatureL2 fixed parameters k - outerFeatureL2 fixed center k‖ ≤ d) :
    ‖tangentAmplitudeBlockSynthesis fixed parameters -
      tangentAmplitudeBlockSynthesis fixed center‖ ≤ Real.sqrt (n : ℝ) * d := by
  rw [tangentAmplitudeBlockSynthesis, tangentAmplitudeBlockSynthesis]
  calc
    _ ≤ Real.sqrt (∑ k : Fin n,
        ‖tangentCoordinateFeatureL2 fixed parameters (.outputAmplitude k) -
          tangentCoordinateFeatureL2 fixed center (.outputAmplitude k)‖ ^ 2) :=
      finiteL2FeatureSynthesis_norm_sub_le_columnEnergy _ _
    _ ≤ Real.sqrt ((n : ℝ) * d ^ 2) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ _k : Fin n, d ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          rw [← outerFeatureL2_eq_tangentCoordinateFeatureL2_outputAmplitude,
            ← outerFeatureL2_eq_tangentCoordinateFeatureL2_outputAmplitude]
          exact (sq_le_sq₀ (norm_nonneg _) hd).2 (hfeature k)
        _ = (n : ℝ) * d ^ 2 := by simp [Finset.sum_const, Fintype.card_fin]
    _ = Real.sqrt (n : ℝ) * d := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg hd]

/-- A stopped trainable ball and a square-sum bound on each fixed outer row
give an explicit amplitude-synthesis displacement bound.  This packages the
already-proved outer-feature chord estimate with the finite-column bound. -/
theorem norm_tangentAmplitudeBlockSynthesis_sub_le_of_trainableBall
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) {R radius : ℝ}
    (hrow : ∀ k : Fin n, ∑ i, fixed.outerWeight k i ^ 2 ≤ R)
    (hradius : 0 ≤ radius)
    (hball : trainableEuclideanDistance center parameters ≤ radius) :
    ‖tangentAmplitudeBlockSynthesis fixed parameters -
      tangentAmplitudeBlockSynthesis fixed center‖ ≤
      Real.sqrt (n : ℝ) *
        (Real.sqrt R * Real.sqrt (r : ℝ) * ((n : ℝ) + 1) * radius) := by
  have hrowAbs (k : Fin n) :
      ∑ i, |fixed.outerWeight k i| ≤ Real.sqrt R * Real.sqrt (r : ℝ) := by
    have hCauchy := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin r))
      (fun i ↦ |fixed.outerWeight k i|) (fun _ ↦ (1 : ℝ))
    have habs : (∑ i : Fin r, |fixed.outerWeight k i| ^ 2) =
        ∑ i, fixed.outerWeight k i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sq_abs]
    have hone : (∑ _i : Fin r, (1 : ℝ) ^ 2) = (r : ℝ) := by simp
    calc
      ∑ i, |fixed.outerWeight k i| =
          ∑ i, |fixed.outerWeight k i| * 1 := by simp
      _ ≤ Real.sqrt (∑ i, |fixed.outerWeight k i| ^ 2) *
          Real.sqrt (∑ _i : Fin r, (1 : ℝ) ^ 2) := hCauchy
      _ = Real.sqrt (∑ i, fixed.outerWeight k i ^ 2) * Real.sqrt (r : ℝ) := by
        rw [habs, hone]
      _ ≤ Real.sqrt R * Real.sqrt (r : ℝ) := by
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hrow k))
          (Real.sqrt_nonneg _)
  have hfeature : ∀ k : Fin n,
      ‖outerFeatureL2 fixed parameters k - outerFeatureL2 fixed center k‖ ≤
        Real.sqrt R * Real.sqrt (r : ℝ) * ((n : ℝ) + 1) * radius := by
    intro k
    have hchord := norm_sub_outerFeatureL2_le_of_trainableEuclideanDistance_le
      fixed center parameters k radius hball
    calc
      ‖outerFeatureL2 fixed parameters k - outerFeatureL2 fixed center k‖ =
          ‖outerFeatureL2 fixed center k - outerFeatureL2 fixed parameters k‖ := by
        rw [norm_sub_rev]
      _ ≤ (∑ i, |fixed.outerWeight k i|) * ((n : ℝ) + 1) * radius := hchord
      _ ≤ Real.sqrt R * Real.sqrt (r : ℝ) * ((n : ℝ) + 1) * radius := by
        calc
          _ = ((∑ i, |fixed.outerWeight k i|) * ((n : ℝ) + 1)) * radius := by ring
          _ ≤ ((Real.sqrt R * Real.sqrt (r : ℝ)) * ((n : ℝ) + 1)) * radius :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hrowAbs k) (by positivity)) hradius
          _ = _ := by ring
  have hd : 0 ≤ Real.sqrt R * Real.sqrt (r : ℝ) * ((n : ℝ) + 1) * radius := by
    positivity
  exact norm_tangentAmplitudeBlockSynthesis_sub_le_of_outerFeatureL2
    fixed center parameters hd hfeature

/-- The actual hidden-bias/hidden-weight block synthesis in source `L²`. -/
noncomputable def tangentHiddenBlockSynthesis {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    EuclideanSpace ℝ (HiddenTangentCoordinate n r) →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure :=
  finiteL2FeatureSynthesis (hiddenTangentCoordinateFeatureL2 fixed parameters)

private theorem norm_sq_tangentCoordinateFeatureL2_eq_integral
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (c : TangentCoordinate n r) :
    ‖tangentCoordinateFeatureL2 fixed parameters c‖ ^ 2 =
      ∫ x, tangentCoordinateFeature fixed parameters c x ^ 2
        ∂normalizedIntervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tangentCoordinateFeatureL2_coeFn_ae fixed parameters c] with x hx
  rw [hx, Real.inner_apply]
  ring

/-- The hidden-block Hilbert--Schmidt energy is at most `n+1` times the
source-`L²` energy of its bias-response field: each weight column is the
matching bias column multiplied by a sine bounded by one. -/
theorem sum_sq_hiddenTangentCoordinateFeatureL2_le_hiddenBiasEnergy
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    (∑ q : HiddenTangentCoordinate n r,
      ‖hiddenTangentCoordinateFeatureL2 fixed parameters q‖ ^ 2) ≤
      ((n : ℝ) + 1) *
        ∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i)‖ ^ 2 := by
  classical
  simp only [HiddenTangentCoordinate, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hiddenTangentCoordinateFeatureL2]
  change (∑ i : Fin r,
      ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i)‖ ^ 2) +
    ∑ i : Fin r, ∑ j : Fin n,
      ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenWeight i j)‖ ^ 2 ≤ _
  have hweights :
      (∑ i : Fin r, ∑ j : Fin n,
        ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenWeight i j)‖ ^ 2) ≤
        (n : ℝ) *
          ∑ i : Fin r,
            ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i)‖ ^ 2 := by
    calc
      _ ≤ ∑ i : Fin r, ∑ _j : Fin n,
          ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i)‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          have hweightInt : Integrable
              (fun x ↦ tangentCoordinateFeature fixed parameters (.hiddenWeight i j) x ^ 2)
              normalizedIntervalMeasure := by
            rw [normalizedIntervalMeasure]
            exact (continuous_tangentCoordinateFeature fixed parameters
              (.hiddenWeight i j)).pow 2 |>.integrableOn_Icc |>.smul_measure (by norm_num)
          have hbiasInt : Integrable
              (fun x ↦ tangentCoordinateFeature fixed parameters (.hiddenBias i) x ^ 2)
              normalizedIntervalMeasure := by
            rw [normalizedIntervalMeasure]
            exact (continuous_tangentCoordinateFeature fixed parameters
              (.hiddenBias i)).pow 2 |>.integrableOn_Icc |>.smul_measure (by norm_num)
          rw [norm_sq_tangentCoordinateFeatureL2_eq_integral,
            norm_sq_tangentCoordinateFeatureL2_eq_integral]
          apply integral_mono hweightInt hbiasInt
          intro x
          change (hiddenTangentCoefficient fixed parameters i x *
            innerFeature fixed j x) ^ 2 ≤
              hiddenTangentCoefficient fixed parameters i x ^ 2
          have hinner : innerFeature fixed j x ^ 2 ≤ 1 := by
            unfold innerFeature
            exact Real.sin_sq_le_one _
          nlinarith [sq_nonneg (hiddenTangentCoefficient fixed parameters i x)]
      _ = (n : ℝ) *
          ∑ i : Fin r,
            ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i)‖ ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_fin]
          rw [← Finset.mul_sum]
  have hbiasNonneg : 0 ≤ ∑ i : Fin r,
      ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith [hweights]

/-- The manuscript's hidden-response lift estimate: its finite hidden-block
synthesis operator norm is controlled by `√(n+1)` times the source-`L²`
norm of the bias-response field. -/
theorem norm_tangentHiddenBlockSynthesis_le_of_hiddenResponseL2
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {L : ℝ}
    (hresponse : Real.sqrt
      (∫ x, ∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2
        ∂normalizedIntervalMeasure) ≤ L) :
    ‖tangentHiddenBlockSynthesis fixed parameters‖ ≤
      Real.sqrt ((n : ℝ) + 1) * L := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  have hcolumn := sum_sq_hiddenTangentCoordinateFeatureL2_le_hiddenBiasEnergy
    fixed parameters
  have hsourceInt (i : Fin r) :
    Integrable (fun x ↦ hiddenTangentCoefficient fixed parameters i x ^ 2)
        normalizedIntervalMeasure := by
    change Integrable (fun x ↦
      tangentCoordinateFeature fixed parameters (.hiddenBias i) x ^ 2)
      normalizedIntervalMeasure
    rw [normalizedIntervalMeasure]
    exact (continuous_tangentCoordinateFeature fixed parameters (.hiddenBias i)).pow 2
      |>.integrableOn_Icc |>.smul_measure (by norm_num)
  have hsumInt : Integrable (fun x ↦ ∑ i,
      hiddenTangentCoefficient fixed parameters i x ^ 2) normalizedIntervalMeasure :=
    integrable_finsetSum _ (fun i _ ↦ hsourceInt i)
  have hnorm :
      (∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i)‖ ^ 2) =
        ∫ x, ∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2
          ∂normalizedIntervalMeasure := by
    calc
      _ = ∑ i, ∫ x, hiddenTangentCoefficient fixed parameters i x ^ 2
            ∂normalizedIntervalMeasure := by
        apply Finset.sum_congr rfl
        intro i _
        simpa [tangentCoordinateFeature, tangentFeatureCoordinateValue,
          networkTangentFeature] using
          norm_sq_tangentCoordinateFeatureL2_eq_integral fixed parameters (.hiddenBias i)
      _ = _ := by
        rw [integral_finsetSum Finset.univ (by
          intro i _
          exact hsourceInt i)]
  calc
    ‖tangentHiddenBlockSynthesis fixed parameters‖ ≤
        Real.sqrt (∑ q : HiddenTangentCoordinate n r,
          ‖hiddenTangentCoordinateFeatureL2 fixed parameters q‖ ^ 2) := by
      rw [tangentHiddenBlockSynthesis]
      exact finiteL2FeatureSynthesis_norm_le_columnEnergy _
    _ ≤ Real.sqrt (((n : ℝ) + 1) *
          ∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i)‖ ^ 2) :=
      Real.sqrt_le_sqrt hcolumn
    _ = Real.sqrt ((n : ℝ) + 1) *
          Real.sqrt (∫ x, ∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2
            ∂normalizedIntervalMeasure) := by
      rw [← hnorm, Real.sqrt_mul (by positivity)]
    _ ≤ Real.sqrt ((n : ℝ) + 1) * L :=
      mul_le_mul_of_nonneg_left hresponse (Real.sqrt_nonneg _)

/-- The pointwise version of the hidden-response event supplies the source
`L²` input to the hidden-block lift without introducing a new field. -/
theorem norm_tangentHiddenBlockSynthesis_le_of_pointwise_hiddenResponseEnergy
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {C : ℝ}
    (hresponse : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2) ≤ C) :
    ‖tangentHiddenBlockSynthesis fixed parameters‖ ≤
      Real.sqrt ((n : ℝ) + 1) * Real.sqrt C := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  have hC : 0 ≤ C := by
    have hsum : 0 ≤ ∑ i, hiddenTangentCoefficient fixed parameters i 0 ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact hsum.trans (hresponse 0 (by norm_num))
  have hsourceInt (i : Fin r) :
      Integrable (fun x ↦ hiddenTangentCoefficient fixed parameters i x ^ 2)
        normalizedIntervalMeasure := by
    change Integrable (fun x ↦
      tangentCoordinateFeature fixed parameters (.hiddenBias i) x ^ 2)
      normalizedIntervalMeasure
    rw [normalizedIntervalMeasure]
    exact (continuous_tangentCoordinateFeature fixed parameters (.hiddenBias i)).pow 2
      |>.integrableOn_Icc |>.smul_measure (by norm_num)
  have hsumInt : Integrable (fun x ↦ ∑ i,
      hiddenTangentCoefficient fixed parameters i x ^ 2) normalizedIntervalMeasure :=
    integrable_finsetSum _ (fun i _ ↦ hsourceInt i)
  have haeSource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  have haeBound : ∀ᵐ x ∂normalizedIntervalMeasure,
      (∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2) ≤ C := by
    filter_upwards [haeSource] with x hx
    exact hresponse x hx
  have henergy := integral_mono_ae hsumInt (integrable_const C) haeBound
  have henergy' :
      (∫ x, ∑ i, hiddenTangentCoefficient fixed parameters i x ^ 2
        ∂normalizedIntervalMeasure) ≤ C := by
    simpa only [integral_const, normalizedIntervalMeasure_univ, Measure.real,
      ENNReal.toReal_one, one_smul] using henergy
  exact norm_tangentHiddenBlockSynthesis_le_of_hiddenResponseL2 fixed parameters
    (Real.sqrt_le_sqrt henergy')

/-- The squared `L²` norm of a difference of concrete tangent coordinates is
the integral of the squared pointwise difference. -/
private theorem norm_sq_tangentCoordinateFeatureL2_sub_eq_integral
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (c : TangentCoordinate n r) :
    ‖tangentCoordinateFeatureL2 fixed parameters c -
      tangentCoordinateFeatureL2 fixed center c‖ ^ 2 =
      ∫ x, (tangentCoordinateFeature fixed parameters c x -
        tangentCoordinateFeature fixed center c x) ^ 2
        ∂normalizedIntervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub
      (tangentCoordinateFeatureL2 fixed parameters c)
      (tangentCoordinateFeatureL2 fixed center c),
    tangentCoordinateFeatureL2_coeFn_ae fixed parameters c,
    tangentCoordinateFeatureL2_coeFn_ae fixed center c] with x hsub hp hc
  rw [hsub, Pi.sub_apply, hp, hc, Real.inner_apply]
  ring

/-- A hidden-weight `L²` displacement column is no larger than the matching
hidden-bias displacement column, since its common fixed sine multiplier is
bounded by one. -/
theorem norm_hiddenWeightFeatureL2_sub_le_hiddenBiasFeatureL2
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (i : Fin r) (j : Fin n) :
    ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenWeight i j) -
      tangentCoordinateFeatureL2 fixed center (.hiddenWeight i j)‖ ≤
    ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
      tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ := by
  have hsq :
      ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenWeight i j) -
          tangentCoordinateFeatureL2 fixed center (.hiddenWeight i j)‖ ^ 2 ≤
        ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
          tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2 := by
    rw [norm_sq_tangentCoordinateFeatureL2_sub_eq_integral,
      norm_sq_tangentCoordinateFeatureL2_sub_eq_integral]
    have hweightInt : Integrable
        (fun x ↦ (tangentCoordinateFeature fixed parameters (.hiddenWeight i j) x -
          tangentCoordinateFeature fixed center (.hiddenWeight i j) x) ^ 2)
        normalizedIntervalMeasure := by
      rw [normalizedIntervalMeasure]
      exact ((continuous_tangentCoordinateFeature fixed parameters (.hiddenWeight i j)).sub
        (continuous_tangentCoordinateFeature fixed center (.hiddenWeight i j))).pow 2
        |>.integrableOn_Icc |>.smul_measure (by norm_num)
    have hbiasInt : Integrable
        (fun x ↦ (tangentCoordinateFeature fixed parameters (.hiddenBias i) x -
          tangentCoordinateFeature fixed center (.hiddenBias i) x) ^ 2)
        normalizedIntervalMeasure := by
      rw [normalizedIntervalMeasure]
      exact ((continuous_tangentCoordinateFeature fixed parameters (.hiddenBias i)).sub
        (continuous_tangentCoordinateFeature fixed center (.hiddenBias i))).pow 2
        |>.integrableOn_Icc |>.smul_measure (by norm_num)
    apply integral_mono hweightInt hbiasInt
    intro x
    change (hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x -
        hiddenTangentCoefficient fixed center i x * innerFeature fixed j x) ^ 2 ≤
      (hiddenTangentCoefficient fixed parameters i x -
        hiddenTangentCoefficient fixed center i x) ^ 2
    have hmul :
        |(hiddenTangentCoefficient fixed parameters i x -
            hiddenTangentCoefficient fixed center i x) * innerFeature fixed j x| ≤
          |hiddenTangentCoefficient fixed parameters i x -
            hiddenTangentCoefficient fixed center i x| := by
      rw [abs_mul]
      calc
        |hiddenTangentCoefficient fixed parameters i x -
            hiddenTangentCoefficient fixed center i x| * |innerFeature fixed j x| ≤
            |hiddenTangentCoefficient fixed parameters i x -
              hiddenTangentCoefficient fixed center i x| * 1 :=
          mul_le_mul_of_nonneg_left (abs_innerFeature_le_one fixed j x)
            (abs_nonneg _)
        _ = |hiddenTangentCoefficient fixed parameters i x -
            hiddenTangentCoefficient fixed center i x| := by ring
    calc
      _ = |(hiddenTangentCoefficient fixed parameters i x -
          hiddenTangentCoefficient fixed center i x) * innerFeature fixed j x| ^ 2 := by
        rw [sq_abs]
        ring
      _ ≤ |hiddenTangentCoefficient fixed parameters i x -
          hiddenTangentCoefficient fixed center i x| ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hmul
      _ = _ := by rw [sq_abs]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The complete hidden-coordinate displacement energy is controlled by the
transported hidden-bias energy, with one bias and `n` weight columns per
hidden unit. -/
theorem sum_sq_hiddenTangentCoordinateFeatureL2_sub_le_hiddenBiasEnergy
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) :
    (∑ q : HiddenTangentCoordinate n r,
      ‖hiddenTangentCoordinateFeatureL2 fixed parameters q -
        hiddenTangentCoordinateFeatureL2 fixed center q‖ ^ 2) ≤
      ((n : ℝ) + 1) *
        ∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
          tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2 := by
  classical
  simp only [HiddenTangentCoordinate, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ i : Fin r,
      ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
        tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) +
    ∑ i : Fin r, ∑ j : Fin n,
      ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenWeight i j) -
        tangentCoordinateFeatureL2 fixed center (.hiddenWeight i j)‖ ^ 2 ≤ _
  have hweights :
      (∑ i : Fin r, ∑ j : Fin n,
        ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenWeight i j) -
          tangentCoordinateFeatureL2 fixed center (.hiddenWeight i j)‖ ^ 2) ≤
        (n : ℝ) *
          ∑ i : Fin r,
            ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
              tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2 := by
    calc
      _ ≤ ∑ i : Fin r, ∑ _j : Fin n,
          ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
            tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
            (norm_hiddenWeightFeatureL2_sub_le_hiddenBiasFeatureL2
              fixed center parameters i j)
      _ = (n : ℝ) *
          ∑ i : Fin r,
            ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
              tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_fin]
          rw [← Finset.mul_sum]
  nlinarith [hweights]

/-- The existing hidden-bias displacement-energy estimates therefore give a
full hidden-block synthesis bound. -/
theorem norm_tangentHiddenBlockSynthesis_sub_le_of_hiddenBiasEnergy
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) :
    ‖tangentHiddenBlockSynthesis fixed parameters -
      tangentHiddenBlockSynthesis fixed center‖ ≤
    Real.sqrt (((n : ℝ) + 1) *
      ∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
        tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) := by
  calc
    ‖tangentHiddenBlockSynthesis fixed parameters -
        tangentHiddenBlockSynthesis fixed center‖ =
      ‖finiteL2FeatureSynthesis
          (fun q ↦ hiddenTangentCoordinateFeatureL2 fixed parameters q -
            hiddenTangentCoordinateFeatureL2 fixed center q)‖ := by
        rw [tangentHiddenBlockSynthesis, tangentHiddenBlockSynthesis,
          finiteL2FeatureSynthesis_sub_eq]
    _ ≤ Real.sqrt (∑ q : HiddenTangentCoordinate n r,
          ‖hiddenTangentCoordinateFeatureL2 fixed parameters q -
            hiddenTangentCoordinateFeatureL2 fixed center q‖ ^ 2) :=
      finiteL2FeatureSynthesis_norm_le_columnEnergy _
    _ ≤ Real.sqrt (((n : ℝ) + 1) *
          ∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
            tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) :=
      Real.sqrt_le_sqrt
        (sum_sq_hiddenTangentCoordinateFeatureL2_sub_le_hiddenBiasEnergy
          fixed center parameters)

/-- The generic finite sum over tangent coordinates, expanded into the
output-bias, output-amplitude, and hidden-coordinate summands. -/
private theorem sum_tangentCoordinate_expand_operator {F : Type*} [AddCommMonoid F]
    {n r : ℕ} (f : TangentCoordinate n r → F) :
    (∑ c, f c) = f .outputBias + ∑ k, f (.outputAmplitude k) +
      ∑ i, f (.hiddenBias i) + ∑ i, ∑ j, f (.hiddenWeight i j) := by
  let e := tangentCoordinateEquiv n r
  calc
    (∑ c, f c) = ∑ q, f (e.symm q) :=
      Fintype.sum_equiv e f (fun q => f (e.symm q)) fun c => by simp
    _ = f .outputBias + ∑ k, f (.outputAmplitude k) +
        ∑ i, f (.hiddenBias i) + ∑ i, ∑ j, f (.hiddenWeight i j) := by
      simp [e, tangentCoordinateEquiv, Fintype.sum_sum_type, Fintype.sum_prod_type]
      ac_rfl

/-- Exact block decomposition of the concrete finite-rank normalized `L²`
tangent operator.  The first coordinate is the fixed output-bias block; the
other two are the actual amplitude and hidden-response synthesis covariances.
This is the operator-level version of the manuscript's exact tangent blocks. -/
theorem normalizedL2TangentOperator_eq_actual_block_covariances
    {n r : ℕ} (fixed : FixedParameters n r) (parameters : TrainableParameters n r) :
    normalizedL2TangentOperator fixed parameters =
      (1 / (n : ℝ)) •
        (InnerProductSpace.rankOne ℝ
            (tangentCoordinateFeatureL2 fixed parameters .outputBias)
            (tangentCoordinateFeatureL2 fixed parameters .outputBias) +
          (tangentAmplitudeBlockSynthesis fixed parameters).comp
            (ContinuousLinearMap.adjoint (tangentAmplitudeBlockSynthesis fixed parameters)) +
          (tangentHiddenBlockSynthesis fixed parameters).comp
            (ContinuousLinearMap.adjoint (tangentHiddenBlockSynthesis fixed parameters))) := by
  rw [normalizedL2TangentOperator]
  have hsum := sum_tangentCoordinate_expand_operator (fun c : TangentCoordinate n r =>
    InnerProductSpace.rankOne ℝ (tangentCoordinateFeatureL2 fixed parameters c)
      (tangentCoordinateFeatureL2 fixed parameters c))
  change (1 / (n : ℝ)) •
      (∑ c, InnerProductSpace.rankOne ℝ (tangentCoordinateFeatureL2 fixed parameters c)
        (tangentCoordinateFeatureL2 fixed parameters c)) = _
  rw [hsum]
  simp only [tangentAmplitudeBlockSynthesis, tangentHiddenBlockSynthesis,
    finiteL2FeatureSynthesis_comp_adjoint]
  simp [finiteRankL2EnergyOperator, HiddenTangentCoordinate,
    hiddenTangentCoordinateFeatureL2, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [add_assoc]

/-- The moving output-amplitude block of the literal pointwise tangent Gram. -/
def tangentAmplitudeBlockGram {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x y : ℝ) : ℝ :=
  ∑ k, outerFeature fixed parameters k x * outerFeature fixed parameters k y

/-- The moving hidden-parameter block of the literal pointwise tangent Gram. -/
def tangentHiddenBlockGram {n r : ℕ} (fixed : FixedParameters n r)
    (parameters : TrainableParameters n r) (x y : ℝ) : ℝ :=
  (∑ i, hiddenTangentCoefficient fixed parameters i x *
      hiddenTangentCoefficient fixed parameters i y) +
    ∑ i, ∑ j,
      (hiddenTangentCoefficient fixed parameters i x * innerFeature fixed j x) *
        (hiddenTangentCoefficient fixed parameters i y * innerFeature fixed j y)

/-- Exact three-block decomposition of the concrete normalized tangent
kernel.  In differences the output-bias constant `1` cancels. -/
theorem normalizedTangentKernel_eq_block_gram {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    (x y : ℝ) :
    normalizedTangentKernel fixed parameters x y =
      (1 / (n : ℝ)) *
        (1 + tangentAmplitudeBlockGram fixed parameters x y +
          tangentHiddenBlockGram fixed parameters x y) := by
  unfold normalizedTangentKernel tangentKernel trainableInner
    tangentAmplitudeBlockGram tangentHiddenBlockGram networkTangentFeature
  ring

/-- For fixed outer rows, a tangent-kernel difference contains only the
amplitude and hidden block differences. -/
theorem normalizedTangentKernel_sub_eq_moving_block_gram {n r : ℕ}
    (fixed : FixedParameters n r)
    (parameters parameters₁ : TrainableParameters n r) (x y : ℝ) :
    normalizedTangentKernel fixed parameters x y -
        normalizedTangentKernel fixed parameters₁ x y =
      (1 / (n : ℝ)) *
        ((tangentAmplitudeBlockGram fixed parameters x y -
            tangentAmplitudeBlockGram fixed parameters₁ x y) +
          (tangentHiddenBlockGram fixed parameters x y -
            tangentHiddenBlockGram fixed parameters₁ x y)) := by
  rw [normalizedTangentKernel_eq_block_gram,
    normalizedTangentKernel_eq_block_gram]
  ring

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The product-difference estimate used for each moving tangent block. -/
theorem norm_self_comp_adjoint_sub_le (T S : E →L[ℝ] F) :
    ‖T.comp (ContinuousLinearMap.adjoint T) -
        S.comp (ContinuousLinearMap.adjoint S)‖ ≤
      ‖T - S‖ * (‖T‖ + ‖S‖) := by
  have hfactor :
      T.comp (ContinuousLinearMap.adjoint T) -
          S.comp (ContinuousLinearMap.adjoint S) =
        (T - S).comp (ContinuousLinearMap.adjoint T) +
          S.comp (ContinuousLinearMap.adjoint (T - S)) := by
    ext x
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [hfactor]
  calc
    ‖(T - S).comp (ContinuousLinearMap.adjoint T) +
        S.comp (ContinuousLinearMap.adjoint (T - S))‖ ≤
      ‖(T - S).comp (ContinuousLinearMap.adjoint T)‖ +
        ‖S.comp (ContinuousLinearMap.adjoint (T - S))‖ := norm_add_le _ _
    _ ≤ ‖T - S‖ * ‖ContinuousLinearMap.adjoint T‖ +
        ‖S‖ * ‖ContinuousLinearMap.adjoint (T - S)‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
        (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = ‖T - S‖ * (‖T‖ + ‖S‖) := by
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      ring

/-- The two moving blocks of a normalized tangent kernel.  The constant
output-bias block is omitted because it cancels in differences. -/
def normalizedTwoBlockCovariance (n : ℕ) (A : E →L[ℝ] G)
    (H : F →L[ℝ] G) : G →L[ℝ] G :=
  (1 / (n : ℝ)) •
    (A.comp (ContinuousLinearMap.adjoint A) +
      H.comp (ContinuousLinearMap.adjoint H))

/-- Manuscript-scale transport from amplitude synthesis and hidden-response
synthesis bounds.  `s²=n` is the dimension normalization (`s=√n`); the
specified upper bounds are precisely those established blockwise in the TeX.
No smallness assumption on `d` or `u` is needed. -/
theorem norm_normalizedTwoBlockCovariance_sub_le
    (n : ℕ) (hn : 0 < n) (s d u L : ℝ)
    (hs_nonneg : 0 ≤ s) (hs_sq : s ^ 2 = n)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (_hL : 0 ≤ L)
    (A A₁ : E →L[ℝ] G) (H H₁ : F →L[ℝ] G)
    (hA : ‖A‖ ≤ 2 * s) (hA₁ : ‖A₁‖ ≤ 2 * s)
    (hAdiff : ‖A - A₁‖ ≤ 2 * s * d)
    (hH : ‖H‖ ≤ 2 * s * (L + u))
    (hH₁ : ‖H₁‖ ≤ 2 * s * L)
    (hHdiff : ‖H - H₁‖ ≤ 2 * s * u) :
    ‖normalizedTwoBlockCovariance n A H -
        normalizedTwoBlockCovariance n A₁ H₁‖ ≤
      8 * d + 4 * u * (2 * L + u) := by
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs_nonneg with hs_zero | hs_pos
    · rw [← hs_zero] at hs_sq
      norm_num at hs_sq
      linarith
    · exact hs_pos
  have hnormA := norm_self_comp_adjoint_sub_le A A₁
  have hnormH := norm_self_comp_adjoint_sub_le H H₁
  have hAterm :
      ‖A.comp (ContinuousLinearMap.adjoint A) -
          A₁.comp (ContinuousLinearMap.adjoint A₁)‖ ≤ 8 * (n : ℝ) * d := by
    calc
      _ ≤ ‖A - A₁‖ * (‖A‖ + ‖A₁‖) := hnormA
      _ ≤ (2 * s * d) * (2 * s + 2 * s) := by gcongr
      _ = 8 * (n : ℝ) * d := by rw [← hs_sq]; ring
  have hHterm :
      ‖H.comp (ContinuousLinearMap.adjoint H) -
          H₁.comp (ContinuousLinearMap.adjoint H₁)‖ ≤
        4 * (n : ℝ) * u * (2 * L + u) := by
    calc
      _ ≤ ‖H - H₁‖ * (‖H‖ + ‖H₁‖) := hnormH
      _ ≤ (2 * s * u) * (2 * s * (L + u) + 2 * s * L) := by gcongr
      _ = 4 * (n : ℝ) * u * (2 * L + u) := by rw [← hs_sq]; ring
  have hfactor :
      normalizedTwoBlockCovariance n A H -
          normalizedTwoBlockCovariance n A₁ H₁ =
        (1 / (n : ℝ)) •
          ((A.comp (ContinuousLinearMap.adjoint A) -
              A₁.comp (ContinuousLinearMap.adjoint A₁)) +
            (H.comp (ContinuousLinearMap.adjoint H) -
              H₁.comp (ContinuousLinearMap.adjoint H₁))) := by
    simp only [normalizedTwoBlockCovariance, ← smul_sub]
    congr 1
    abel
  rw [hfactor, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hnReal)]
  calc
    (1 / (n : ℝ)) * ‖_ + _‖ ≤
        (1 / (n : ℝ)) *
          (‖A.comp (ContinuousLinearMap.adjoint A) -
              A₁.comp (ContinuousLinearMap.adjoint A₁)‖ +
            ‖H.comp (ContinuousLinearMap.adjoint H) -
              H₁.comp (ContinuousLinearMap.adjoint H₁)‖) := by
          gcongr
          exact norm_add_le _ _
    _ ≤ (1 / (n : ℝ)) *
        (8 * (n : ℝ) * d + 4 * (n : ℝ) * u * (2 * L + u)) := by
          gcongr
    _ = 8 * d + 4 * u * (2 * L + u) := by field_simp

/-- Concrete tangent-kernel perturbation from the amplitude-synthesis and
hidden-response synthesis budgets.  All dynamical/probabilistic work needed
to establish these six synthesis bounds is intentionally left as explicit
input; the conclusion itself is for the actual normalized MMNN tangent
operator. -/
theorem norm_normalizedL2TangentOperator_sub_le_of_actual_synthesis_bounds
    {n r : ℕ} (hn : 0 < n) (s d u L : ℝ)
    (hs_nonneg : 0 ≤ s) (hs_sq : s ^ 2 = n)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hL : 0 ≤ L)
    (fixed : FixedParameters n r) (parameters parameters₁ : TrainableParameters n r)
    (hA : ‖tangentAmplitudeBlockSynthesis fixed parameters‖ ≤ 2 * s)
    (hA₁ : ‖tangentAmplitudeBlockSynthesis fixed parameters₁‖ ≤ 2 * s)
    (hAdiff : ‖tangentAmplitudeBlockSynthesis fixed parameters -
      tangentAmplitudeBlockSynthesis fixed parameters₁‖ ≤ 2 * s * d)
    (hH : ‖tangentHiddenBlockSynthesis fixed parameters‖ ≤ 2 * s * (L + u))
    (hH₁ : ‖tangentHiddenBlockSynthesis fixed parameters₁‖ ≤ 2 * s * L)
    (hHdiff : ‖tangentHiddenBlockSynthesis fixed parameters -
      tangentHiddenBlockSynthesis fixed parameters₁‖ ≤ 2 * s * u) :
      ‖normalizedL2TangentOperator fixed parameters -
      normalizedL2TangentOperator fixed parameters₁‖ ≤
        8 * d + 4 * u * (2 * L + u) := by
  have hbias : tangentCoordinateFeatureL2 fixed parameters .outputBias =
      tangentCoordinateFeatureL2 fixed parameters₁ .outputBias := by
    apply Lp.ext
    filter_upwards [tangentCoordinateFeatureL2_coeFn_ae fixed parameters .outputBias,
      tangentCoordinateFeatureL2_coeFn_ae fixed parameters₁ .outputBias] with x hp hp₁
    rw [hp, hp₁]
    rfl
  have hcancel :
      normalizedL2TangentOperator fixed parameters -
          normalizedL2TangentOperator fixed parameters₁ =
        normalizedTwoBlockCovariance n
            (tangentAmplitudeBlockSynthesis fixed parameters)
            (tangentHiddenBlockSynthesis fixed parameters) -
          normalizedTwoBlockCovariance n
            (tangentAmplitudeBlockSynthesis fixed parameters₁)
            (tangentHiddenBlockSynthesis fixed parameters₁) := by
    rw [normalizedL2TangentOperator_eq_actual_block_covariances,
      normalizedL2TangentOperator_eq_actual_block_covariances, hbias]
    unfold normalizedTwoBlockCovariance
    module
  calc
    _ = ‖normalizedTwoBlockCovariance n
          (tangentAmplitudeBlockSynthesis fixed parameters)
          (tangentHiddenBlockSynthesis fixed parameters) -
        normalizedTwoBlockCovariance n
          (tangentAmplitudeBlockSynthesis fixed parameters₁)
          (tangentHiddenBlockSynthesis fixed parameters₁)‖ :=
      congrArg norm hcancel
    _ ≤ 8 * d + 4 * u * (2 * L + u) :=
      norm_normalizedTwoBlockCovariance_sub_le n hn s d u L hs_nonneg hs_sq hd hu hL
        (tangentAmplitudeBlockSynthesis fixed parameters)
        (tangentAmplitudeBlockSynthesis fixed parameters₁)
        (tangentHiddenBlockSynthesis fixed parameters)
        (tangentHiddenBlockSynthesis fixed parameters₁)
        hA hA₁ hAdiff hH hH₁ hHdiff

#print axioms normalizedTangentKernel_eq_block_gram
#print axioms norm_self_comp_adjoint_sub_le
#print axioms norm_normalizedTwoBlockCovariance_sub_le
#print axioms normalizedL2TangentOperator_eq_actual_block_covariances
#print axioms norm_tangentAmplitudeBlockSynthesis_sub_le_of_trainableBall
#print axioms sum_sq_hiddenTangentCoordinateFeatureL2_le_hiddenBiasEnergy
#print axioms norm_tangentHiddenBlockSynthesis_le_of_hiddenResponseL2
#print axioms norm_tangentHiddenBlockSynthesis_le_of_pointwise_hiddenResponseEnergy
#print axioms norm_tangentHiddenBlockSynthesis_sub_le_of_hiddenBiasEnergy
#print axioms norm_normalizedL2TangentOperator_sub_le_of_actual_synthesis_bounds

end

end MMNNTrain
