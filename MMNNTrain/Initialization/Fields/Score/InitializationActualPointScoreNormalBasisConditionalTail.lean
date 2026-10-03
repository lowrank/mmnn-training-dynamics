import MMNNTrain.Initialization.Fields.Score.InitializationActualPointScoreCommonSectionAtlas
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetNodeRankTail

/-!
# Half-rank Gaussian tail for a point-kernel normal fiber

The frozen normal outer-weight response at a literal source point has one
independent Gaussian coordinate per dimension of the hidden-Taylor normal
complement.  This module specializes the existing chord-node half-rank
argument to the point-kernel coefficient energy.  It bounds the normal
component only; transfer to the full exact point score still uses the separate
Taylor comparison.  Its quantitative input is a fiberwise coefficient-energy
floor, and it does not assert that the margin event which supplies that floor
has a schedule-adequate probability.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The environment-selected family of five copies of the point-kernel source section. -/
def initializationActualPointKernelSectionFamily
    (n r : ℕ) (x : ℝ) : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ :=
  fun e ↦ initializationOuterWeightPointKernelScoreSectionFamily n r x e

/-- The frozen hidden-Taylor coefficient of the literal point-kernel section. -/
def initializationActualPointKernelFrozenCoefficient
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (k : Fin n) : ℝ :=
  outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1 ep.2
    target.eval (initializationActualPointKernelSectionFamily n r x) 0 k

/-- The shared point-kernel coefficient energy is the squared norm of the
coefficient vector driving its unexposed normal Gaussian response. -/
theorem initializationActualPointKernelCommonSectionEnergy_eq_sum_sq
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
      (initializationActualPointKernelSectionFamily n r x) ep =
      ∑ k, initializationActualPointKernelFrozenCoefficient n r M target x ep k ^ 2 := by
  rfl

/-- The conditional normal response to the literal point-kernel coefficients,
written in an orthonormal basis of the hidden-Taylor normal complement. -/
def initializationActualPointKernelNormalBasisKernel
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :
    Kernel (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
      (Fin (Module.finrank ℝ
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)ᗮ) → ℝ) := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  let b := stdOrthonormalBasis ℝ Vᗮ
  exact initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseConditionalKernel
    n r M (Module.finrank ℝ Vᗮ)
    (fun _ k ↦ initializationActualPointKernelFrozenCoefficient n r M target x ep k)
    (fun i ↦ (EuclideanSpace.equiv (Fin r) ℝ) (b i : OuterWeightRowEuclideanSpace r))

/-- At fixed exposed environment and Taylor phase, a small normal response at
the literal source point has the half-rank Gaussian lower-tail bound, provided
the point coefficient energy has the stated variance. -/
theorem measureReal_initializationActualPointKernelNormalBasis_sq_sum_le
    (n r M : ℕ) (target : RealTrigPolynomial) (x : ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hrank : 2 * (M + 3) < r) (variance : NNReal) (hvariancePositive : 0 < variance)
    (hvariance : (variance : ℝ) = (outerWeightVariance r : ℝ) *
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
        (initializationActualPointKernelSectionFamily n r x) ep) :
    (initializationActualPointKernelNormalBasisKernel n r M target x ep ep).real
      {y | ∑ i, (y i) ^ 2 ≤ 3 * (r : ℝ) * (variance : ℝ) / 100} ≤
      Real.exp (-(r : ℝ) / 32) := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  let b : OrthonormalBasis (Fin (Module.finrank ℝ Vᗮ)) ℝ Vᗮ :=
    stdOrthonormalBasis ℝ Vᗮ
  let d : Fin n → ℝ :=
    initializationActualPointKernelFrozenCoefficient n r M target x ep
  let covector : Fin (Module.finrank ℝ Vᗮ) → Fin r → ℝ :=
    fun i ↦ (EuclideanSpace.equiv (Fin r) ℝ) (b i : OuterWeightRowEuclideanSpace r)
  let μ := initializationActualPointKernelNormalBasisKernel n r M target x ep ep
  letI : IsMarkovKernel (initializationActualPointKernelNormalBasisKernel
      n r M target x ep) := by
    dsimp only [initializationActualPointKernelNormalBasisKernel]
    exact initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_isMarkovKernel
      n r M (Module.finrank ℝ Vᗮ) (fun _ ↦ d) covector
  haveI : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hGaussian : HasGaussianLaw id μ := by
    simpa only [μ, initializationActualPointKernelNormalBasisKernel, V, b, d, covector] using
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
        (b j : OuterWeightRowEuclideanSpace r) = if i = j then (1 : ℝ) else 0 := by
      simpa using (orthonormal_iff_ite.mp b.orthonormal i j)
    rw [hinner]
    have henergy := initializationActualPointKernelCommonSectionEnergy_eq_sum_sq
      n r M target x ep
    have hsum : (∑ k, d k * d k) =
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
          target.eval (initializationActualPointKernelSectionFamily n r x) ep := by
      rw [show d = initializationActualPointKernelFrozenCoefficient n r M target x ep by rfl,
        henergy]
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

/-- A shared point-kernel energy band supplies the conditional coefficient
floor for the half-rank normal response at each grid point. -/
theorem measureReal_initializationActualPointKernelNormalBasis_energyFloor_le_of_sharedBand
    {n r m M : ℕ} (target : RealTrigPolynomial) (grid : Fin m → ℝ) (j : Fin m)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    {energyFloor energyCeiling : ℝ} (hrank : 2 * (M + 3) < r)
    (henergyFloor : 0 < energyFloor)
    (hband : ep ∈ initializationActualPointScoreCommonSectionEnergyBandEvent
      (n := n) (r := r) (m := m) (M := M) target grid energyFloor energyCeiling) :
    (initializationActualPointKernelNormalBasisKernel n r M target (grid j) ep ep).real
      {y | ∑ i, (y i) ^ 2 ≤ energyFloor / 100} ≤
      Real.exp (-(r : ℝ) / 32) := by
  let V := outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1
  let d : Fin n → ℝ :=
    initializationActualPointKernelFrozenCoefficient n r M target (grid j) ep
  have henergyEq :
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
        target.eval
        (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) ep =
      ∑ k, d k ^ 2 := by
    change initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M
        target.eval (initializationActualPointKernelSectionFamily n r (grid j)) ep =
      ∑ k, initializationActualPointKernelFrozenCoefficient n r M target (grid j) ep k ^ 2
    exact initializationActualPointKernelCommonSectionEnergy_eq_sum_sq n r M target (grid j) ep
  have hfloor : energyFloor ≤ ∑ k, d k ^ 2 := by
    calc
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
          n r M target.eval
          (initializationOuterWeightPointKernelScoreSectionFamily n r (grid j)) ep :=
        (hband j).1
      _ = ∑ k, d k ^ 2 := henergyEq
  have henergyNonneg : 0 ≤ ∑ k, d k ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrNat : 0 < r := by omega
  have hr : 0 < (r : ℝ) := by exact_mod_cast hrNat
  let variance' : NNReal := outerWeightVariance r * ⟨∑ k, d k ^ 2, henergyNonneg⟩
  have houterPos : 0 < outerWeightVariance r := by
    rw [outerWeightVariance]
    exact one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hrNat))
  have henergyPos : 0 < ∑ k, d k ^ 2 :=
    lt_of_lt_of_le henergyFloor hfloor
  have hvariance' : 0 < variance' := by
    dsimp only [variance']
    exact mul_pos houterPos (by exact_mod_cast henergyPos)
  have hvariance'' : (variance' : ℝ) = (outerWeightVariance r : ℝ) *
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target.eval
        (initializationActualPointKernelSectionFamily n r (grid j)) ep := by
    dsimp only [variance']
    rw [initializationActualPointKernelCommonSectionEnergy_eq_sum_sq
      n r M target (grid j) ep]
    rfl
  have hfloor' : energyFloor ≤
      ∑ k, initializationActualPointKernelFrozenCoefficient n r M target (grid j) ep k ^ 2 := by
    simpa only [d] using hfloor
  have hthreshold : energyFloor / 100 ≤ 3 * (r : ℝ) * (variance' : ℝ) / 100 := by
    rw [hvariance'', outerWeightVariance_coe,
      initializationActualPointKernelCommonSectionEnergy_eq_sum_sq
        n r M target (grid j) ep]
    have hden : (3 * (r : ℝ)) ≠ 0 := by positivity
    field_simp [hden]
    nlinarith [hfloor']
  letI : IsMarkovKernel (initializationActualPointKernelNormalBasisKernel
      n r M target (grid j) ep) := by
    dsimp only [initializationActualPointKernelNormalBasisKernel]
    exact initializationOuterWeightMatrixEnvironmentHiddenTaylorNormalResponseKernel_isMarkovKernel
      n r M (Module.finrank ℝ Vᗮ)
      (fun _ ↦ initializationActualPointKernelFrozenCoefficient n r M target (grid j) ep)
      (fun i ↦ (EuclideanSpace.equiv (Fin r) ℝ)
        ((stdOrthonormalBasis ℝ Vᗮ) i : OuterWeightRowEuclideanSpace r))
  exact (measureReal_mono (by
    intro y hy
    exact hy.trans hthreshold) (measure_ne_top _ _)).trans
      (measureReal_initializationActualPointKernelNormalBasis_sq_sum_le n r M target
        (grid j) ep hrank variance' hvariance' hvariance'')

end

end MMNNTrain
