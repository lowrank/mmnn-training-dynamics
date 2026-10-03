import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordGridScaledFactorialDegreeChoice
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMeshExplicitResolution

/-!
# A uniform scalar budget for the adapted determinant comparison

The zero-Taylor-error determinant comparison has six independent scalar
errors. A single small positive tolerance controls all of them, leaving the
Taylor degree to be chosen by the existing convergence theorem.
-/

namespace MMNNTrain

noncomputable section

/-- A fixed positive reference determinant floor supplies a common error
tolerance for the source mesh, three concentration parameters, profile
deviation, and kernel mesh excess. -/
theorem scaledFactorialAdaptedDetBudget_of_small_errors
    {d a sectionError sourceError cosineError sineError deviation meshError : ℝ}
    (hd : 0 < d) (ha : 0 ≤ a) (ha_one : a ≤ 1)
    (ha_d : a ≤ d / 10000000000)
    (hsection : 0 ≤ sectionError ∧ sectionError ≤ a)
    (hsource : 0 ≤ sourceError ∧ sourceError ≤ a)
    (hcosine : 0 ≤ cosineError ∧ cosineError ≤ a)
    (hsine : 0 ≤ sineError ∧ sineError ≤ a)
    (hdeviation : 0 ≤ deviation ∧ deviation ≤ a)
    (hmesh : 0 ≤ meshError ∧ meshError ≤ a) :
    let rho :=
      2 * (sectionError + sourceError) / 3 +
        (2 * (cosineError + 2 * (deviation + meshError)) +
          (sineError + (deviation + meshError))) / 3
    600 * rho * (1 + rho) ^ 4 < d / (2 * 3 ^ 5) := by
  dsimp only
  let rho : ℝ :=
    2 * (sectionError + sourceError) / 3 +
      (2 * (cosineError + 2 * (deviation + meshError)) +
        (sineError + (deviation + meshError))) / 3
  rcases hsection with ⟨hsection0, hsectiona⟩
  rcases hsource with ⟨hsource0, hsourcea⟩
  rcases hcosine with ⟨hcosine0, hcosinea⟩
  rcases hsine with ⟨hsine0, hsinea⟩
  rcases hdeviation with ⟨hdeviation0, hdeviationa⟩
  rcases hmesh with ⟨hmesh0, hmesha⟩
  have hrho_nonneg : 0 ≤ rho := by
    dsimp only [rho]
    positivity
  have hrho_le : rho ≤ 6 * a := by
    dsimp only [rho]
    linarith
  have hbase : 1 + rho ≤ 7 := by linarith
  have hpow : (1 + rho) ^ 4 ≤ 7 ^ 4 := by gcongr
  have hbound : 600 * rho * (1 + rho) ^ 4 ≤ 600 * (6 * a) * 7 ^ 4 := by
    gcongr
  change 600 * rho * (1 + rho) ^ 4 < d / (2 * 3 ^ 5)
  calc
    600 * rho * (1 + rho) ^ 4 ≤ 600 * (6 * a) * 7 ^ 4 := hbound
    _ < d / (2 * 3 ^ 5) := by nlinarith

/-- Six explicit small-error estimates are sufficient to select a finite
Taylor degree for the actual adapted determinant budget. -/
theorem exists_scaledFactorialTaylorDegree_for_adaptedDetBudget_of_small_errors
    (n r sourceMesh kernelMesh : ℕ)
    (H L deviation tau sectionEpsilon cosineEpsilon sineEpsilon d a : ℝ)
    (hd : 0 < d) (ha : 0 ≤ a) (ha_one : a ≤ 1)
    (ha_d : a ≤ d / 10000000000)
    (hsection : 0 ≤ sectionEpsilon ∧ sectionEpsilon ≤ a)
    (hsource : 0 ≤ 4 / (sourceMesh : ℝ) ∧ 4 / (sourceMesh : ℝ) ≤ a)
    (hcosine : 0 ≤ cosineEpsilon ∧ cosineEpsilon ≤ a)
    (hsine : 0 ≤ sineEpsilon ∧ sineEpsilon ≤ a)
    (hdeviation : 0 ≤ deviation ∧ deviation ≤ a)
    (hmesh :
      0 ≤ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r kernelMesh tau ∧
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r kernelMesh tau ≤ a) :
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
  apply exists_scaledFactorialTaylorDegree_for_adaptedDetBudget
    n r sourceMesh kernelMesh H L deviation tau sectionEpsilon cosineEpsilon sineEpsilon d
  exact scaledFactorialAdaptedDetBudget_of_small_errors hd ha ha_one ha_d
    hsection hsource hcosine hsine hdeviation hmesh

/-- Once the profile deviation and the energy part of the kernel modulus
fit a common positive tolerance, the source mesh, kernel mesh, three
concentration tolerances, and Taylor degree can all be selected. -/
theorem exists_scaledFactorialAdaptedDetBudget_meshes_and_degree
    (n r : ℕ) (H L delta eta tau d a : ℝ)
    (hn : 0 < n) (hr : 0 < r) (htau : 0 ≤ tau)
    (hd : 0 < d) (ha : 0 < a) (ha_one : a ≤ 1)
    (ha_d : a ≤ d / 10000000000)
    (hprofile :
      0 ≤ initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta ∧
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta ≤ a)
    (henergy :
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) < a / 2) :
    ∃ sourceMesh kernelMesh M : ℕ,
      0 < sourceMesh ∧ 0 < kernelMesh ∧
      initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L ≤ 1 ∧
      (let deviation :=
        initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          n delta eta
       let rho :=
        2 * (a / 2 + 4 / (sourceMesh : ℝ)) / 3 +
          (2 * (a / 2 + 2 *
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau))) +
            (a / 2 +
              (initializationFrozenHiddenTaylorScaledGaussianChordUniformError n r M H L +
                (deviation +
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                    n r kernelMesh tau)))) / 3
       600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5)) := by
  let sourceMesh : ℕ := Nat.ceil (8 / a) + 1
  let kernelMesh : ℕ :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice n r tau a
  have hsourceMesh : 0 < sourceMesh := by dsimp [sourceMesh]; omega
  have hkernelMesh : 0 < kernelMesh :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      n r tau a
  have hsourceReal : 0 < (sourceMesh : ℝ) := by exact_mod_cast hsourceMesh
  have hsourceBound : 4 / (sourceMesh : ℝ) ≤ a := by
    have hchoice : 8 / a ≤ (sourceMesh : ℝ) := by
      dsimp only [sourceMesh]
      calc
        8 / a ≤ (Nat.ceil (8 / a) : ℝ) := Nat.le_ceil _
        _ ≤ ((Nat.ceil (8 / a) + 1 : ℕ) : ℝ) := by norm_num
    have hscaled : 8 ≤ (sourceMesh : ℝ) * a :=
      (div_le_iff₀ ha).mp hchoice
    exact (div_le_iff₀ hsourceReal).mpr (by linarith)
  have hmesh_lt :
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r kernelMesh tau < a :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess_lt_of_choice
      hn hr htau ha henergy
  have hmesh_nonneg :
      0 ≤ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r kernelMesh tau := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    positivity
  obtain ⟨M, hsmall, hbudget⟩ :=
    exists_scaledFactorialTaylorDegree_for_adaptedDetBudget_of_small_errors
      n r sourceMesh kernelMesh H L
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta) tau (a / 2) (a / 2) (a / 2) d a
      hd ha.le ha_one ha_d
      ⟨by positivity, by linarith⟩
      ⟨by positivity, hsourceBound⟩
      ⟨by positivity, by linarith⟩
      ⟨by positivity, by linarith⟩
      hprofile ⟨hmesh_nonneg, hmesh_lt.le⟩
  exact ⟨sourceMesh, kernelMesh, M, hsourceMesh, hkernelMesh, hsmall, hbudget⟩

end

end MMNNTrain
