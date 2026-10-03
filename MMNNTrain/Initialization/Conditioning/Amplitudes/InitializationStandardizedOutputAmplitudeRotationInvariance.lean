import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputSecondMoment

/-!
Rotation invariance of the standardized initialized output-amplitude vector.

The coordinate construction gives independent `N(0, 1 / 3)` variables, but
spectral quadratic estimates need the corresponding invariant Euclidean law.
This file proves that law directly from its mean and covariance, so it does
not need an intermediate identification with Mathlib's unit-variance
`stdGaussian` measure.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The standardized Euclidean output-amplitude vector has zero mean. -/
theorem initialization_standardizedOutputAmplitudeEuclideanVector_integral_eq_zero
    (n r : ℕ) (hn : n ≠ 0) :
    ∫ z, initializationStandardizedOutputAmplitudeEuclideanVector n r z
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) = 0 := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  have hxiIntegrable : Integrable xi P :=
    (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).integrable
  ext k
  rw [MeasureTheory.eval_integral_piLp (fun i ↦ hxiIntegrable.eval_piLp i) k]
  simpa [P, xi, initializationStandardizedOutputAmplitudeEuclideanVector] using
    initialization_standardizedOutputAmplitude_mean n r hn k

/-- The covariance bilinear form of the standardized Euclidean amplitude law
is exactly one third of the Euclidean inner product. -/
theorem covarianceBilin_initializationStandardizedOutputAmplitudeEuclideanVector
    {n r : ℕ} (hn : n ≠ 0) :
    covarianceBilin
        ((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r)) =
      (1 / 3 : ℝ) • innerSL ℝ := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  have hxi : AEMeasurable xi P :=
    (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).aemeasurable
  have hxiMem : MemLp xi 2 P :=
    (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).memLp_two
  have hmapMem : MemLp id 2 (P.map xi) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hxi).2 hxiMem
  ext u v
  rw [covarianceBilin_apply_eq_cov hmapMem]
  have hu : AEStronglyMeasurable (fun x : InitialAmplitudeEuclideanSpace n ↦ inner ℝ u x)
      (P.map xi) := by
    simpa [innerSL_apply_apply] using (innerSL ℝ u).continuous.aestronglyMeasurable
  have hv : AEStronglyMeasurable (fun x : InitialAmplitudeEuclideanSpace n ↦ inner ℝ v x)
      (P.map xi) := by
    simpa [innerSL_apply_apply] using (innerSL ℝ v).continuous.aestronglyMeasurable
  calc
    cov[fun x ↦ inner ℝ u x, fun x ↦ inner ℝ v x; P.map xi] =
        cov[fun z ↦ inner ℝ u (xi z), fun z ↦ inner ℝ v (xi z); P] := by
          exact covariance_map_fun hu hv hxi
    _ = (1 / 3 : ℝ) * inner ℝ u v := by
      simpa [P, xi, ContinuousLinearMap.adjoint_id] using
        covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp (r := r) hn
          (ContinuousLinearMap.id ℝ (InitialAmplitudeEuclideanSpace n)) u v
    _ = ((1 / 3 : ℝ) • innerSL ℝ) u v := by
      simp [innerSL_apply_apply]

/-- Every deterministic real linear isometry preserves the actual law of the
standardized initialized output-amplitude Euclidean vector.  The conclusion
is in the project's initialization probability space, precisely the form
needed to rotate a spectral quadratic form before applying the diagonal
Chernoff inequality. -/
theorem initialization_standardizedOutputAmplitudeEuclideanVector_linearIsometry_hasLaw
    (n r : ℕ) (hn : n ≠ 0)
    (U : InitialAmplitudeEuclideanSpace n ≃ₗᵢ[ℝ] InitialAmplitudeEuclideanSpace n) :
    HasLaw
      (fun z : InitializationCoordinate n r → ℝ ↦
        U (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let mu : Measure (InitialAmplitudeEuclideanSpace n) := P.map xi
  let L : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n := U
  have hxiGaussian : HasGaussianLaw xi P :=
    initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r
  have hxi : AEMeasurable xi P := hxiGaussian.aemeasurable
  have hxiMem : MemLp xi 2 P := hxiGaussian.memLp_two
  have hmuMem : MemLp id 2 mu := by
    exact (memLp_map_measure_iff aestronglyMeasurable_id hxi).2 hxiMem
  have hmean : ∫ x, x ∂mu = 0 := by
    calc
      ∫ x, x ∂mu = ∫ z, xi z ∂P := by
        rw [show mu = P.map xi from rfl, integral_map hxi (by fun_prop)]
      _ = 0 := by
        simpa [P, xi] using
          initialization_standardizedOutputAmplitudeEuclideanVector_integral_eq_zero n r hn
  have hcovariance (u v : InitialAmplitudeEuclideanSpace n) :
      covarianceBilin mu u v = (1 / 3 : ℝ) * inner ℝ u v := by
    calc
      covarianceBilin mu u v =
          cov[fun z ↦ inner ℝ u (xi z), fun z ↦ inner ℝ v (xi z); P] := by
            symm
            rw [show mu = P.map xi from rfl, covarianceBilin_apply_eq_cov hmuMem]
            exact (covariance_map_fun (by fun_prop) (by fun_prop) hxi).symm
      _ = (1 / 3 : ℝ) * inner ℝ u v := by
        simpa [P, xi, ContinuousLinearMap.adjoint_id] using
          covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp (r := r) hn
            (ContinuousLinearMap.id ℝ (InitialAmplitudeEuclideanSpace n)) u v
  have hLAdjoint : ContinuousLinearMap.adjoint L = U.symm := by
    exact U.adjoint_eq_symm
  have hmap : mu.map L = mu := by
    symm
    let _ : IsGaussian mu := by
      simpa [mu] using hxiGaussian.isGaussian_map
    let _ : IsGaussian (mu.map L) := inferInstance
    apply IsGaussian.ext
    · change (∫ x, x ∂mu) = ∫ x, x ∂mu.map L
      rw [integral_map L.continuous.aemeasurable (by fun_prop)]
      calc
        ∫ x, x ∂mu = 0 := hmean
        _ = L 0 := by simp
        _ = L (∫ x, x ∂mu) := by rw [hmean]
        _ = ∫ x, L x ∂mu :=
          (L.integral_comp_comm (hmuMem.integrable (by norm_num))).symm
    · ext u v
      simp only [covarianceBilin_map hmuMem L, hcovariance, hLAdjoint]
      rw [← U.symm.inner_map_map]
      rfl
  refine ⟨?_, ?_⟩
  · exact L.continuous.measurable.aemeasurable.comp_aemeasurable hxi
  · change P.map (L ∘ xi) = P.map xi
    rw [← AEMeasurable.map_map_of_aemeasurable
      L.continuous.measurable.aemeasurable hxi]
    exact hmap

end

end MMNNTrain
