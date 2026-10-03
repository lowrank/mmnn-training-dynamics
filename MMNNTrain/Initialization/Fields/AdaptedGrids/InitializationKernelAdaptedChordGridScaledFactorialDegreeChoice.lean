import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialTail

/-!
# Degree choice for the calibrated adapted determinant budget

The factorial amplitude can depend on width and rank. For each fixed pair it
is nevertheless constant in Taylor degree, so a strict zero-remainder
determinant margin admits a sufficiently high degree without an explicit
degree-rate estimate.
-/

namespace MMNNTrain

open Filter Set Topology

noncomputable section

/-- Any strict determinant budget at zero Taylor error can be met by one
finite frozen degree while also entering the unit Gaussian-comparison regime. -/
theorem exists_scaledFactorialTaylorDegree_for_adaptedDetBudget
    (n r sourceMesh kernelMesh : ℕ)
    (H L deviation tau sectionEpsilon cosineEpsilon sineEpsilon d : ℝ)
    (hbase :
      let rho0 :=
        2 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r kernelMesh tau)) +
            (sineEpsilon +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r kernelMesh tau))) / 3
      600 * rho0 * (1 + rho0) ^ 4 < d / (2 * 3 ^ 5)) :
    ∃ M : ℕ,
      initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L ≤ 1 ∧
      (let rho :=
        2 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau))) +
            (sineEpsilon +
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau)))) / 3
       600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) := by
  let E : ℕ → ℝ := fun M ↦
    initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L
  let rho0 : ℝ :=
    2 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) / 3 +
      (2 * (cosineEpsilon + 2 *
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r kernelMesh tau)) +
        (sineEpsilon +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r kernelMesh tau))) / 3
  have hE : Tendsto E atTop (𝓝 0) :=
    tendsto_scaledGaussianChordUniformError_atTop n r H L
  have hrho : Tendsto (fun M ↦ rho0 + (5 / 3 : ℝ) * E M)
      atTop (𝓝 rho0) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (hE.const_mul (5 / 3 : ℝ))
  let f : ℝ → ℝ := fun rho ↦ 600 * rho * (1 + rho) ^ 4
  have hf : ContinuousAt f rho0 := by
    dsimp only [f]
    fun_prop
  have hmargin : ∀ᶠ M : ℕ in atTop,
      f (rho0 + (5 / 3 : ℝ) * E M) < d / (2 * 3 ^ 5) := by
    exact (hf.tendsto.comp hrho).eventually (Iio_mem_nhds hbase)
  have hunit : ∀ᶠ M : ℕ in atTop, E M < 1 :=
    hE.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨M, hMmargin, hMunit⟩ := (hmargin.and hunit).exists
  refine ⟨M, hMunit.le, ?_⟩
  dsimp only
  have hrho_eq :
      2 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) / 3 +
          (2 * (cosineEpsilon + 2 *
              (E M +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau))) +
            (sineEpsilon +
              (E M +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau)))) / 3 =
        rho0 + (5 / 3 : ℝ) * E M := by
    dsimp only [rho0]
    ring
  change f _ ≤ _
  rw [hrho_eq]
  exact hMmargin.le

end

end MMNNTrain
