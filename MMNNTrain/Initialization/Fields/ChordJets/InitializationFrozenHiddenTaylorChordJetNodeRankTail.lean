import MMNNTrain.Scaffold.Probability.Gaussian.GaussianIsotropicRankCalibratedLowerTail
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorNormalHalfRank
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetNodeEnergy
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetFrozenScoreSplit
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightEnvironmentHiddenTaylorNormalResponseCoordinateCovariance
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowParametricGaussianPhase

/-!
# Rank-dimensional Gaussian tail at a frozen chord node

At a fixed exposed environment and Taylor phase, the normal-coordinate
response has one Gaussian coordinate per dimension of the orthogonal
complement.  The coefficient energy is the zeroth chord-jet energy.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The scalar coefficient vector at one compactified chord node. -/
def chordNodeCoefficient {n r M : ℕ}
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (u v : ℝ) : Fin n → ℝ :=
  fun k ↦ frozenHiddenTaylorChordCoefficientField (M := M)
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
    e A target k 0 (u, v)

/-- The actual normal-response kernel at one chord node, expressed in an
orthonormal basis of the hidden-Taylor normal complement. -/
def chordNodeNormalBasisKernel (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ) :
    Kernel (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
      (Fin (Module.finrank ℝ
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)ᗮ) → ℝ) :=
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  let b := stdOrthonormalBasis ℝ Vᗮ
  initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
    n r M (Module.finrank ℝ Vᗮ)
    (fun _ ↦ chordNodeCoefficient (M := M) ep.1 ep.2 target u v)
    (fun i ↦ (EuclideanSpace.equiv (Fin r) ℝ) (b i : OuterWeightRowEuclideanSpace r))

/-- Parseval for the environment-selected normal complement.  The projected
response is in that complement by construction, so no ambient-coordinate
dimension factor appears. -/
theorem chordNode_normalBasis_projected_norm_sq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (d : Fin n → ℝ) (A : Fin n → Fin r → ℝ) :
    let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
    let b : OrthonormalBasis (Fin (Module.finrank ℝ Vᗮ)) ℝ Vᗮ :=
      stdOrthonormalBasis ℝ Vᗮ
    let Y := outerWeightNormalProjection r V
      (∑ k, d k • ((EuclideanSpace.equiv (Fin r) ℝ).symm (A k)))
    (∑ i, (inner ℝ (b i : OuterWeightRowEuclideanSpace r) Y) ^ 2) = ‖Y‖ ^ 2 := by
  intro V b Y
  have hY : Y ∈ Vᗮ := by
    change (Vᗮ).starProjection _ ∈ Vᗮ
    exact Submodule.starProjection_apply_mem _ _
  let y : Vᗮ := ⟨Y, hY⟩
  have hparseval := b.sum_sq_inner_right y
  simpa only [y, Real.norm_eq_abs, sq_abs, Submodule.coe_inner, Submodule.coe_norm] using
    hparseval

#print axioms chordNode_normalBasis_projected_norm_sq

/-- The zeroth sampled chord jet driven by an arbitrary raw outer matrix is
exactly the normal projection of its coefficient-weighted output vector. -/
theorem frozenChordSampledNormalJet_zero_vector_eq_projectedResponse
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A B : Fin n → Fin r → ℝ) (target : ℝ → ℝ) (u v : ℝ) :
    (WithLp.toLp 2 (fun i : Fin r ↦ frozenChordSampledNormalJet (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
      e A target (outerWeightMatrixEuclideanCoordinates n r B) i 0 (u, v)) :
      OuterWeightRowEuclideanSpace r) =
      outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e)
        (∑ k, chordNodeCoefficient (M := M) e A target u v k •
          ((EuclideanSpace.equiv (Fin r) ℝ).symm (B k))) := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M e
  let Q := outerWeightNormalProjection r V
  let d := chordNodeCoefficient (M := M) e A target u v
  ext i
  have hmatrix (k : Fin n) :
      (Q ((EuclideanSpace.equiv (Fin r) ℝ).symm (B k))) i =
        (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
          (B k) i := by
    rw [outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix_eq_normalProjectionMatrix,
      outerWeightNormalProjectionMatrix_mulVec]
    rfl
  calc
    frozenChordSampledNormalJet (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) e A target
      (outerWeightMatrixEuclideanCoordinates n r B) i 0 (u, v) =
        ∑ k, (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e).mulVec
          (B k) i * d k := by
        simp only [frozenChordSampledNormalJet, weightedChordJet,
          outerWeightNormalFlatMap_coordinates_eq_normalMatrix, d, chordNodeCoefficient]
    _ = (Q (∑ k, d k • (EuclideanSpace.equiv (Fin r) ℝ).symm (B k))) i := by
      rw [map_sum]
      simp only [map_smul]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      change (∑ k, (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix
        n r M e).mulVec (B k) i * d k) =
          ∑ k, d k * (Q ((EuclideanSpace.equiv (Fin r) ℝ).symm (B k))) i
      apply Finset.sum_congr rfl
      intro k _
      rw [hmatrix]
      ring

#print axioms frozenChordSampledNormalJet_zero_vector_eq_projectedResponse

/-- A fixed normal projection of the centered raw outer matrix remains
centered in every scalar test direction. -/
private theorem outerWeightNormalScalarSurrogate_mean_zero
    (n r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r))
    (d : Fin n → ℝ) (u : OuterWeightRowEuclideanSpace r) :
    ∫ z, initializationOuterWeightNormalScalarSurrogate V d u z
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      0 := by
  let a : Fin r → ℝ := fun i ↦ (outerWeightNormalProjection r V u) i
  have hrew (z : InitializationCoordinate n r → ℝ) :
      initializationOuterWeightNormalScalarSurrogate V d u z =
        ∑ k, d k * (∑ i, a i * z (.outerWeight k i)) := by
    unfold initializationOuterWeightNormalScalarSurrogate
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a]
    ring
  simp_rw [hrew]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, initialization_outerWeight_row_weighted_mean]
    simp
  · intro k _
    exact ((initialization_outerWeight_row_weighted_hasGaussianLaw n r k a).integrable).const_mul
      (d k)

/-- The actual phase-exposed normal kernel is centered in every scalar
response, by its exact pushforward from the centered raw outer entries. -/
theorem normalConditionalKernel_scalarResponse_mean_zero
    (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (d : Fin n → ℝ) (u : Fin r → ℝ) :
    (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      n r M ep)[outerWeightMatrixScalarResponse n r d u] = 0 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let G : (InitializationCoordinate n r → ℝ) →
      ((Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ)) := fun z ↦
    outerWeightMatrixParametricMatrixPairFunctional n r
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
      (ep.1, initializationOuterWeightMatrix n r z)
  let F : (InitializationCoordinate n r → ℝ) → Fin n → Fin r → ℝ :=
    fun z ↦ (G z).snd
  let κ := initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel n r M
  have hG : Measurable G := by
    exact (measurable_outerWeightMatrixParametricMatrixPairFunctional n r
      (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
      (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)).comp
        (measurable_const.prodMk (measurable_initializationOuterWeightMatrix n r))
  have hF : Measurable F := measurable_snd.comp hG
  have hResponse : Measurable (outerWeightMatrixScalarResponse n r d u) := by
    unfold outerWeightMatrixScalarResponse
    apply Finset.measurable_sum
    intro k _
    apply Finset.measurable_sum
    intro i _
    exact (measurable_const.mul measurable_const).mul
      ((measurable_pi_apply i).comp (measurable_pi_apply k))
  have hKernel : κ ep = μ.map F := by
    unfold κ initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionConditionalKernel
    rw [Kernel.prodMkRight_apply, Kernel.snd_apply,
      initializationOuterWeightMatrixParametricMatrixPairConditionalKernel_apply n r
        (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
        (outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)
        (measurable_outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M)
        (measurable_outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M)]
    change (μ.map G).map Prod.snd = μ.map F
    rw [Measure.map_map measurable_snd hG]
    rfl
  change ∫ A, outerWeightMatrixScalarResponse n r d u A ∂κ ep = 0
  rw [hKernel, integral_map hF.aemeasurable hResponse.aestronglyMeasurable]
  change ∫ z, outerWeightMatrixScalarResponse n r d u (F z) ∂μ = 0
  have hident : (fun z ↦ outerWeightMatrixScalarResponse n r d u (F z)) =
      initializationOuterWeightNormalScalarSurrogate
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1) d
        ((EuclideanSpace.equiv (Fin r) ℝ).symm u) := by
    funext z
    exact outerWeightMatrixEnvironmentHiddenTaylorScalarNormalResponse_eq_surrogate
      n r M ep.1 d u z
  rw [hident]
  exact outerWeightNormalScalarSurrogate_mean_zero n r
    (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1) d
    ((EuclideanSpace.equiv (Fin r) ℝ).symm u)

#print axioms normalConditionalKernel_scalarResponse_mean_zero

/-- The manuscript-scale rank-dimensional tail for the actual conditional
normal response. The mean-zero input is stated explicitly until the normal
conditional kernel's centering is identified with the raw outer-weight law. -/
theorem measureReal_chordNode_normalBasis_sq_sum_le
    (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ)
    (hrank : 2 * (M + 3) < r)
    (variance : NNReal) (hvariancePositive : 0 < variance)
    (hvariance : (variance : ℝ) = (outerWeightVariance r : ℝ) *
      ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target u v k ^ 2)
    :
    (chordNodeNormalBasisKernel n r M ep target u v ep).real
      {y | ∑ i, (y i) ^ 2 ≤ 3 * (r : ℝ) * (variance : ℝ) / 100} ≤
      Real.exp (-(r : ℝ) / 32) := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  let b : OrthonormalBasis (Fin (Module.finrank ℝ Vᗮ)) ℝ Vᗮ :=
    stdOrthonormalBasis ℝ Vᗮ
  let d := chordNodeCoefficient (M := M) ep.1 ep.2 target u v
  let covector : Fin (Module.finrank ℝ Vᗮ) → Fin r → ℝ :=
    fun i ↦ (EuclideanSpace.equiv (Fin r) ℝ) (b i : OuterWeightRowEuclideanSpace r)
  let μ := chordNodeNormalBasisKernel n r M ep target u v ep
  letI : IsMarkovKernel (chordNodeNormalBasisKernel n r M ep target u v) := by
    dsimp only [chordNodeNormalBasisKernel]
    exact initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_isMarkovKernel
      n r M (Module.finrank ℝ Vᗮ) (fun _ ↦ d) covector
  haveI : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hGaussian : HasGaussianLaw id μ := by
    simpa only [μ, chordNodeNormalBasisKernel, V, b, d, covector] using
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_hasGaussianLaw
        n r M (Module.finrank ℝ Vᗮ) (fun _ ↦ d) covector ep
  have hmean (i : Fin (Module.finrank ℝ Vᗮ)) :
      μ[fun y : Fin (Module.finrank ℝ Vᗮ) → ℝ ↦ y i] = 0 := by
    change ∫ y, y i ∂
      (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M (Module.finrank ℝ Vᗮ) (fun _ ↦ d) covector ep) = 0
    rw [initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel,
      Kernel.map_apply _ (outerWeightMatrixNormalResponseAction n r
        (Module.finrank ℝ Vᗮ) (fun _ ↦ d) covector).measurable]
    rw [integral_map (outerWeightMatrixNormalResponseAction n r
      (Module.finrank ℝ Vᗮ) (fun _ ↦ d) covector).measurable.aemeasurable
      (measurable_pi_apply i).aestronglyMeasurable]
    change (initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalConditionalKernel
      n r M ep)[outerWeightMatrixScalarResponse n r d (covector i)] = 0
    exact normalConditionalKernel_scalarResponse_mean_zero n r M ep d (covector i)
  have hcov (i j : Fin (Module.finrank ℝ Vᗮ)) :
      cov[(fun y ↦ y i), (fun y ↦ y j); μ] =
        if i = j then (variance : ℝ) else 0 := by
    rw [show μ =
      initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
        n r M (Module.finrank ℝ Vᗮ) (fun _ ↦ d) covector ep by rfl]
    rw [normalResponseCoordinate_covariance]
    simp only [covector, (EuclideanSpace.equiv (Fin r) ℝ).symm_apply_apply]
    have hproj (i : Fin (Module.finrank ℝ Vᗮ)) :
        outerWeightNormalProjection r V (b i : OuterWeightRowEuclideanSpace r) = b i := by
      change (Vᗮ).starProjection _ = _
      exact Submodule.starProjection_eq_self_iff.mpr (b i).property
    rw [hproj i, hproj j]
    have hinner : inner ℝ (b i : OuterWeightRowEuclideanSpace r)
        (b j : OuterWeightRowEuclideanSpace r) =
        if i = j then (1 : ℝ) else 0 := by
      simpa using (orthonormal_iff_ite.mp b.orthonormal i j)
    rw [hinner]
    have hsum : (∑ k, d k * d k) = ∑ k, d k ^ 2 := by
      simp only [pow_two]
    split_ifs with hij
    · subst j
      rw [mul_one, hsum]
      exact hvariance.symm
    · simp
  change μ.real {y | ∑ i, y i ^ 2 ≤ 3 * (r : ℝ) * (variance : ℝ) / 100} ≤
    Real.exp (-(r : ℝ) / 32)
  have hGaussian' : HasGaussianLaw
      (fun y : Fin (Module.finrank ℝ Vᗮ) → ℝ ↦ fun i ↦ y i) μ := by
    change HasGaussianLaw id μ
    exact hGaussian
  apply measureReal_halfRankIsotropicGaussian_sq_sum_le
    (P := μ) (X := fun i (y : Fin (Module.finrank ℝ Vᗮ) → ℝ) ↦ y i)
    variance hvariancePositive hGaussian' (by intro i; exact hmean i) hcov
  exact hiddenTaylorNormalComplement_two_finrank_ge n r M ep.1 hrank

#print axioms measureReal_chordNode_normalBasis_sq_sum_le

/-- A deterministic floor for the actual zeroth chord coefficient energy
turns the calibrated threshold into the manuscript's `energyFloor / 100`
node event. -/
theorem measureReal_chordNode_normalBasis_energyFloor_le
    (n r M : ℕ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (target : ℝ → ℝ) (u v : ℝ)
    (hrank : 2 * (M + 3) < r)
    (variance : NNReal) (hvariancePositive : 0 < variance)
    (hvariance : (variance : ℝ) = (outerWeightVariance r : ℝ) *
      ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target u v k ^ 2)
    (energyFloor : ℝ)
    (hfloor : energyFloor ≤
      ∑ k, chordNodeCoefficient (M := M) ep.1 ep.2 target u v k ^ 2) :
    (chordNodeNormalBasisKernel n r M ep target u v ep).real
      {y | ∑ i, (y i) ^ 2 ≤ energyFloor / 100} ≤
      Real.exp (-(r : ℝ) / 32) := by
  have hr : 0 < (r : ℝ) := by
    have hrNat : 0 < r := by omega
    exact_mod_cast hrNat
  have hthreshold : energyFloor / 100 ≤ 3 * (r : ℝ) * (variance : ℝ) / 100 := by
    rw [hvariance, outerWeightVariance_coe]
    have hden : (3 * (r : ℝ)) ≠ 0 := by positivity
    field_simp [hden]
    nlinarith [hfloor]
  letI : IsMarkovKernel (chordNodeNormalBasisKernel n r M ep target u v) := by
    dsimp only [chordNodeNormalBasisKernel]
    exact initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_isMarkovKernel
      n r M (Module.finrank ℝ
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)ᗮ)
      (fun _ ↦ chordNodeCoefficient (M := M) ep.1 ep.2 target u v)
      (fun i ↦ (EuclideanSpace.equiv (Fin r) ℝ)
        ((stdOrthonormalBasis ℝ
          (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)ᗮ) i :
            OuterWeightRowEuclideanSpace r))
  exact (measureReal_mono (by
    intro y hy
    exact hy.trans hthreshold) (measure_ne_top _ _)).trans
    (measureReal_chordNode_normalBasis_sq_sum_le n r M ep target u v hrank variance
      hvariancePositive hvariance)

#print axioms measureReal_chordNode_normalBasis_energyFloor_le

end

end MMNNTrain
