import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordActualComparison
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberGaussianChordReferenceBridge
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorFiberSineCosineCovarianceMatrixGoodEvent
import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveMatrixDeterminantStability
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailMesh
import MMNNTrain.Initialization.Covariance.InitializationNearIdentityFiveReferenceTailParameters
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure
import Mathlib.Analysis.SpecificLimits.Basic

/-!
The existing compactified literal Gaussian-chord reference tail transferred to
the frozen-Taylor fibre population means.

No new concentration bound is introduced.  The factorial Taylor comparison
and the already available literal compactified tail are combined on their
common good event.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set Topology

noncomputable section

/-- Avoiding the existing compactified literal reference tail is exactly the
uniform source-square estimate needed to compare the literal chord kernel
with its deterministic reference. -/
theorem abs_hiddenGaussianChordKernel_sub_reference_le_of_not_mem_tail
    {n r N : ℕ} (z : InitializationCoordinate n r → ℝ)
    {deviation tau : ℝ}
    (htail : z ∉ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
      n r N deviation tau) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
        deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau := by
  intro x hx y hy
  apply le_of_not_gt
  intro hfar
  apply htail
  exact ⟨x, hx, y, hy, hfar⟩

/-- On the joint factorial and literal-reference good event, the frozen
Gaussian chord kernel is uniformly close to the established reference. -/
theorem abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_of_mem_and_not_mem_tail
    {n r N : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hfactorial : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ) {deviation tau : ℝ}
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (htail : z ∉ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
      n r N deviation tau) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |outerFeatureMatrixFiberFrozenHiddenTaylorGaussianChordKernel M
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
        initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau) := by
  apply abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_uniform_of_mem
    B A W H hcenter hfactorial M hsmall
  exact abs_hiddenGaussianChordKernel_sub_reference_le_of_not_mem_tail z htail

private theorem initializationFrozenHiddenTaylorGaussianChordUniformError_nonneg
    {n r M : ℕ} {H : ℝ} (hcenter : 1 ≤ ((n : ℝ) + 1) * H) :
    0 ≤ initializationFrozenHiddenTaylorGaussianChordUniformError n r M H := by
  have hH : 0 ≤ H := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    nlinarith
  unfold initializationFrozenHiddenTaylorGaussianChordUniformError
    initializationFrozenHiddenTaylorUniformRemainder
  positivity

/-- At fixed width, rank, and hidden envelope, the literal frozen-Taylor Gaussian-chord
kernel error decays to zero as the Taylor degree grows. -/
theorem tendsto_initializationFrozenHiddenTaylorGaussianChordUniformError_atTop
    (n r : ℕ) (H : ℝ) :
    Tendsto (fun M : ℕ ↦ initializationFrozenHiddenTaylorGaussianChordUniformError n r M H)
      atTop (𝓝 0) := by
  have hhalf : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hremainders :
      (fun M : ℕ ↦ initializationFrozenHiddenTaylorUniformRemainder n M H) =
        fun M ↦ (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ M := by
    funext M
    unfold initializationFrozenHiddenTaylorUniformRemainder
    rw [pow_succ]
    ring
  have hR : Tendsto (fun M : ℕ ↦ initializationFrozenHiddenTaylorUniformRemainder n M H)
      atTop (𝓝 0) := by
    rw [hremainders]
    simpa only [mul_zero] using hhalf.const_mul (((n : ℝ) + 1) * H)
  let R : ℕ → ℝ := fun M ↦ initializationFrozenHiddenTaylorUniformRemainder n M H
  have htwiceR : Tendsto (fun M : ℕ ↦ 2 * R M) atTop (𝓝 0) := by
    simpa only [R, mul_zero] using hR.const_mul (2 : ℝ)
  have hsum : Tendsto (fun M : ℕ ↦ 2 * R M + 4 * (n : ℝ) * H)
      atTop (𝓝 (4 * (n : ℝ) * H)) := by
    simpa only [zero_add] using htwiceR.add tendsto_const_nhds
  have hproduct : Tendsto (fun M : ℕ ↦
      (2 * R M) * (2 * R M + 4 * (n : ℝ) * H)) atTop (𝓝 0) := by
    simpa only [zero_mul] using htwiceR.mul hsum
  let K : ℝ := (outerWeightVariance r : ℝ) / 2 * (r : ℝ)
  have hscaled : Tendsto (fun M : ℕ ↦
      K * ((2 * R M) * (2 * R M + 4 * (n : ℝ) * H))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hproduct.const_mul K
  convert hscaled using 1
  funext M
  unfold initializationFrozenHiddenTaylorGaussianChordUniformError
  dsimp only [K, R]
  ring

/-- The fixed-parameter frozen-Taylor Gaussian-chord error can be made arbitrarily small by
choosing a sufficiently large Taylor degree. -/
theorem exists_initializationFrozenHiddenTaylorGaussianChordUniformError_lt
    (n r : ℕ) (H : ℝ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ M : ℕ, initializationFrozenHiddenTaylorGaussianChordUniformError n r M H < epsilon := by
  exact ((tendsto_initializationFrozenHiddenTaylorGaussianChordUniformError_atTop n r H).eventually
    (Iio_mem_nhds hepsilon)).exists

/-- One Taylor degree can make the frozen Gaussian-chord error smaller than a requested
positive tolerance and also meet the local exponential comparison hypothesis. -/
theorem exists_initializationFrozenHiddenTaylorGaussianChordUniformError_lt_and_le_one
    (n r : ℕ) (H : ℝ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ M : ℕ, initializationFrozenHiddenTaylorGaussianChordUniformError n r M H < epsilon ∧
      initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1 := by
  obtain ⟨M, hM⟩ := exists_initializationFrozenHiddenTaylorGaussianChordUniformError_lt n r H
    (lt_min hepsilon (by norm_num : (0 : ℝ) < 1))
  refine ⟨M, hM.trans_le (min_le_left _ _), hM.le.trans (min_le_right _ _)⟩

/-- Positive finite reference-neighborhood radii admit a mesh/deviation/cutoff.
Taylor degree makes the total frozen-covariance error strictly smaller than every radius.  This
calibrates only deterministic approximation terms; it does not make the failure ledger small. -/
theorem exists_frozenHiddenTaylorGaussianChordReference_matrixBudget
    {n r : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (H : ℝ)
    (rho : Matrix (Fin 5) (Fin 5) ℝ) (hrho : ∀ i j, 0 < rho i j) :
    ∃ N M : ℕ, ∃ epsilon deviation tau : ℝ, 0 < N ∧ 0 < epsilon ∧ 0 ≤ deviation ∧
      0 ≤ tau ∧
      (∀ x ∈ compactifiedChordSourceGrid N, ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) ∧
      initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1 ∧
      ∀ i j : Fin 5,
        (n : ℝ) * (epsilon +
          4 * (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau))) < rho i j := by
  obtain ⟨d, hd, hdlt⟩ :=
    exists_pos_lt_all_finite (fun p : Fin 5 × Fin 5 ↦ rho p.1 p.2)
      (fun p ↦ hrho p.1 p.2)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hn_real : 0 < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_real
  let rho' : Matrix (Fin 5) (Fin 5) ℝ := fun _ _ ↦ d / 4
  have hrho' : ∀ i j, 0 < rho' i j := by
    intro i j
    dsimp only [rho']
    positivity
  obtain ⟨N, deviation, tau, hN, hdeviation, hreference, htau, hmesh⟩ :=
    exists_initializationOuterFeatureMatrixFiberGaussianChordReferenceTail_meshBudget
      k hn_pos hr rho' hrho'
  let taylorBudget : ℝ := d / (32 * (n : ℝ))
  have htaylorBudget : 0 < taylorBudget := by
    dsimp only [taylorBudget]
    positivity
  obtain ⟨M, hM, hMunit⟩ :=
    exists_initializationFrozenHiddenTaylorGaussianChordUniformError_lt_and_le_one
      n r H htaylorBudget
  let epsilon : ℝ := d / (8 * (n : ℝ))
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    positivity
  refine ⟨N, M, epsilon, deviation, tau, hN, hepsilon, hdeviation, htau, hreference,
    hMunit, ?_⟩
  intro i j
  have hmesh' :
      (n : ℝ) * 4 *
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau) < d / 4 := by
    simpa only [rho'] using hmesh i j
  have htaylor :
      (n : ℝ) * 4 * initializationFrozenHiddenTaylorGaussianChordUniformError n r M H <
        d / 8 := by
    calc
      (n : ℝ) * 4 * initializationFrozenHiddenTaylorGaussianChordUniformError n r M H <
          (n : ℝ) * 4 * taylorBudget := by
        exact mul_lt_mul_of_pos_left hM (by positivity)
      _ = d / 8 := by
        dsimp only [taylorBudget]
        field_simp [hn_ne]
        ring
  have hepsilon' : (n : ℝ) * epsilon = d / 8 := by
    dsimp only [epsilon]
    field_simp [hn_ne]
    
  calc
    (n : ℝ) * (epsilon +
        4 * (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau))) =
        (n : ℝ) * epsilon +
          (n : ℝ) * 4 * initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (n : ℝ) * 4 *
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau) := by ring
    _ = d / 8 +
          (n : ℝ) * 4 * initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (n : ℝ) * 4 *
            (deviation +
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                n r N tau) := by rw [hepsilon']
    _ < d / 8 + d / 8 + d / 4 := by
      linarith
    _ = d / 2 := by ring
    _ < rho i j := (half_lt_self hd).trans (hdlt (i, j))

/-- The frozen sine fibre mean is close to the normalized reference matrix on
the joint factorial/reference-tail good event. -/
theorem abs_frozenHiddenTaylorSineBilinearMean_sub_normalizedReference_le_of_mem_and_not_mem_tail
    {n r N : ℕ} (hn : n ≠ 0) (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hfactorial : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ) (i j : Fin 5) {deviation tau : ℝ} (hdeviation : 0 ≤ deviation)
    (htau : 0 ≤ tau)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (htail : z ∉ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
      n r N deviation tau) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
        (outerFeatureMatrixEnvironmentTuple n r z)
        (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) -
      (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
      4 * (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
        (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau)) := by
  apply abs_frozenHiddenTaylorSineBilinearMean_sub_normalizedReference_le hn M
    (outerFeatureMatrixEnvironmentTuple n r z) i j
  · apply add_nonneg
    · exact initializationFrozenHiddenTaylorGaussianChordUniformError_nonneg hcenter
    · apply add_nonneg hdeviation
      unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
      positivity
  · exact abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_of_mem_and_not_mem_tail
      B A W H hcenter hfactorial M hsmall htail

/-- The frozen cosine fibre mean has the same deterministic reference transfer
on the joint factorial/reference-tail good event. -/
theorem abs_frozenHiddenTaylorCosineBilinearMean_sub_normalizedReference_le_of_mem_and_not_mem_tail
    {n r N : ℕ} (hn : n ≠ 0) (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hfactorial : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ) (i j : Fin 5) {deviation tau : ℝ} (hdeviation : 0 ≤ deviation)
    (htau : 0 ≤ tau)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (htail : z ∉ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
      n r N deviation tau) :
    |outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean M
        (outerFeatureMatrixEnvironmentTuple n r z)
        (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) -
      (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
      4 * (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
        (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau)) := by
  apply abs_frozenHiddenTaylorCosineBilinearMean_sub_normalizedReference_le hn M
    (outerFeatureMatrixEnvironmentTuple n r z) i j
  · apply add_nonneg
    · exact initializationFrozenHiddenTaylorGaussianChordUniformError_nonneg hcenter
    · apply add_nonneg hdeviation
      unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
      positivity
  · exact abs_frozenHiddenTaylorGaussianChordKernel_sub_reference_le_of_mem_and_not_mem_tail
      B A W H hcenter hfactorial M hsmall htail

/-- The joint kernel-comparison good event is precisely the factorial Taylor
event intersected with the complement of the existing literal reference tail. -/
def initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
    (n r N : ℕ) (B A W H deviation tau : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H ∩
    (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
      n r N deviation tau)ᶜ

/-- On the intersection of the finite covariance event and the factorial/reference-tail
event, every literal frozen cosine covariance entry on the five fixed tests is close to the
normalized unconditional reference.  The three error sources remain separate in the bound. -/
theorem abs_frozenHiddenTaylorCosineCovariance_trigFive_sub_normalizedReference_le_of_mem
    {n r N : ℕ} (hn : n ≠ 0) (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (M : ℕ) (epsilon : ℝ)
    (hfinite : z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M trigonometricFiveTests epsilon)
    (i j : Fin 5) {deviation tau : ℝ} (hdeviation : 0 ≤ deviation)
    (htau : 0 ≤ tau)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hjoint : z ∈ initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
      n r N B A W H deviation tau) :
    |inner ℝ
        (frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i))
        (trigonometricFiveTestL2 j) -
      (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
      epsilon + 4 * (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
        (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau)) := by
  rcases hjoint with ⟨hfactorial, htail⟩
  calc
    |inner ℝ
        (frozenHiddenTaylorConditionalCosineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i))
        (trigonometricFiveTestL2 j) -
      (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
        |inner ℝ
            (frozenHiddenTaylorConditionalCosineCovariance n r M
              (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i))
            (trigonometricFiveTestL2 j) -
          outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean M
            (outerFeatureMatrixEnvironmentTuple n r z)
            (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j)| +
          |outerFeatureMatrixFiberFrozenHiddenTaylorCosineBilinearMean M
              (outerFeatureMatrixEnvironmentTuple n r z)
              (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) -
            (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| :=
      abs_sub_le _ _ _
    _ ≤ epsilon + 4 * (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
        (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau)) := by
      exact add_le_add
        (abs_inner_frozenHiddenTaylorConditionalCosineCovariance_apply_sub_bilinearMean_lt_of_mem
          M trigonometricFiveTests epsilon hfinite i j).le
        (abs_frozenHiddenTaylorCosineBilinearMean_sub_normalizedReference_le_of_mem_and_not_mem_tail
          hn B A W H hcenter hfactorial M i j hdeviation htau hsmall htail)

/-- The same three-way transfer holds for the literal frozen sine covariance on the five
fixed tests. -/
theorem abs_frozenHiddenTaylorSineCovariance_trigFive_sub_normalizedReference_le_of_mem
    {n r N : ℕ} (hn : n ≠ 0) (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (M : ℕ) (epsilon : ℝ)
    (hfinite : z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M trigonometricFiveTests epsilon)
    (i j : Fin 5) {deviation tau : ℝ} (hdeviation : 0 ≤ deviation)
    (htau : 0 ≤ tau)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hjoint : z ∈ initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
      n r N B A W H deviation tau) :
    |inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i))
        (trigonometricFiveTestL2 j) -
      (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
      epsilon + 4 * (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
        (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau)) := by
  rcases hjoint with ⟨hfactorial, htail⟩
  calc
    |inner ℝ
        (frozenHiddenTaylorConditionalSineCovariance n r M
          (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i))
        (trigonometricFiveTestL2 j) -
      (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
        |inner ℝ
            (frozenHiddenTaylorConditionalSineCovariance n r M
              (nonAmplitudeEnvironmentTuple n r z) (trigonometricFiveTestL2 i))
            (trigonometricFiveTestL2 j) -
          outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
            (outerFeatureMatrixEnvironmentTuple n r z)
            (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j)| +
          |outerFeatureMatrixFiberFrozenHiddenTaylorSineBilinearMean M
              (outerFeatureMatrixEnvironmentTuple n r z)
              (trigonometricFiveTestL2 i) (trigonometricFiveTestL2 j) -
            (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| :=
      abs_sub_le _ _ _
    _ ≤ epsilon + 4 * (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
        (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
          n r N tau)) := by
      exact add_le_add
        (abs_inner_frozenHiddenTaylorConditionalSineCovariance_apply_sub_bilinearMean_lt_of_mem
          M trigonometricFiveTests epsilon hfinite i j).le
        (abs_frozenHiddenTaylorSineBilinearMean_sub_normalizedReference_le_of_mem_and_not_mem_tail
          hn B A W H hcenter hfactorial M i j hdeviation htau hsmall htail)

/-- An entrywise normalized reference estimate becomes an entrywise neighborhood of the
unnormalized reference after the exact width scaling. -/
private theorem finiteFiveMatrixEntrywiseClose_reference_of_scaled_entrywise_le
    {n r : ℕ} (hn : n ≠ 0) (C : Matrix (Fin 5) (Fin 5) ℝ)
    {delta : ℝ}
    (hentry : ∀ i j : Fin 5,
      |C i j - (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
        delta)
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hbudget : ∀ i j : Fin 5, (n : ℝ) * delta < rho i j) :
    finiteFiveMatrixEntrywiseClose
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r) ((n : ℝ) • C) rho := by
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  unfold finiteFiveMatrixEntrywiseClose
  intro i j
  change |(n : ℝ) * C i j - initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| <
    rho i j
  have hscale :
      (n : ℝ) * C i j - initializationOuterFeatureMatrixFiberFivePopulationReference n r i j =
        (n : ℝ) *
          (C i j -
            (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  calc
    |(n : ℝ) * C i j - initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| =
        (n : ℝ) *
          |C i j -
            (n : ℝ)⁻¹ * initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| := by
      rw [hscale, abs_mul, abs_of_pos hn_pos]
    _ ≤ (n : ℝ) * delta := mul_le_mul_of_nonneg_left (hentry i j) hn_pos.le
    _ < rho i j := hbudget i j

/-- The joint finite-covariance and factorial/reference-tail event puts the scaled frozen
cosine five-test covariance inside any reference neighborhood containing its explicit error. -/
theorem finiteFiveMatrixEntrywiseClose_reference_scaledFrozenHiddenTaylorCosineCovariance_of_mem
    {n r N : ℕ} (hn : n ≠ 0) (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (M : ℕ) (epsilon : ℝ)
    (hfinite : z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M trigonometricFiveTests epsilon)
    {deviation tau : ℝ} (hdeviation : 0 ≤ deviation) (htau : 0 ≤ tau)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hjoint : z ∈ initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
      n r N B A W H deviation tau)
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hbudget : ∀ i j : Fin 5,
      (n : ℝ) * (epsilon +
        4 * (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau))) < rho i j) :
    finiteFiveMatrixEntrywiseClose
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r)
      ((n : ℝ) • initializationFrozenHiddenTaylorCosineCovarianceFiveTestMatrix n r M
        trigonometricFiveTests z) rho := by
  apply finiteFiveMatrixEntrywiseClose_reference_of_scaled_entrywise_le hn
    (initializationFrozenHiddenTaylorCosineCovarianceFiveTestMatrix n r M
      trigonometricFiveTests z) _ rho hbudget
  intro i j
  simpa only [initializationFrozenHiddenTaylorCosineCovarianceFiveTestMatrix,
    trigonometricFiveTests] using
    abs_frozenHiddenTaylorCosineCovariance_trigFive_sub_normalizedReference_le_of_mem
      hn B A W H hcenter M epsilon hfinite i j hdeviation htau hsmall hjoint

/-- The same scaled reference-neighborhood transfer holds for the frozen sine five-test
covariance. -/
theorem finiteFiveMatrixEntrywiseClose_reference_scaledFrozenHiddenTaylorSineCovariance_of_mem
    {n r N : ℕ} (hn : n ≠ 0) (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (M : ℕ) (epsilon : ℝ)
    (hfinite : z ∈ initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent
      M trigonometricFiveTests epsilon)
    {deviation tau : ℝ} (hdeviation : 0 ≤ deviation) (htau : 0 ≤ tau)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hjoint : z ∈ initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
      n r N B A W H deviation tau)
    (rho : Matrix (Fin 5) (Fin 5) ℝ)
    (hbudget : ∀ i j : Fin 5,
      (n : ℝ) * (epsilon +
        4 * (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
            n r N tau))) < rho i j) :
    finiteFiveMatrixEntrywiseClose
      (initializationOuterFeatureMatrixFiberFivePopulationReference n r)
      ((n : ℝ) • initializationFrozenHiddenTaylorSineCovarianceFiveTestMatrix n r M
        trigonometricFiveTests z) rho := by
  apply finiteFiveMatrixEntrywiseClose_reference_of_scaled_entrywise_le hn
    (initializationFrozenHiddenTaylorSineCovarianceFiveTestMatrix n r M
      trigonometricFiveTests z) _ rho hbudget
  intro i j
  simpa only [initializationFrozenHiddenTaylorSineCovarianceFiveTestMatrix,
    trigonometricFiveTests] using
    abs_frozenHiddenTaylorSineCovariance_trigFive_sub_normalizedReference_le_of_mem
      hn B A W H hcenter M epsilon hfinite i j hdeviation htau hsmall hjoint

/-- The joint good event fails only when either its factorial component fails
or the already established literal compactified reference tail occurs. -/
theorem initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent_compl_measureReal_le
    {n r N : ℕ} (B A W H deviation tau : ℝ) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
        n r N B A W H deviation tau)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
          n r N deviation tau) := by
  unfold initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
  rw [compl_inter, compl_compl]
  exact measureReal_union_le _ _

/-- The compactified literal reference-tail estimate is also available in the ENNReal form
used by the finite covariance Hoeffding splice. -/
theorem referenceAbsTail_compactified_measure_le
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (profileEpsilon deviation tau : ℝ) (hprofileEpsilon : 0 ≤ profileEpsilon)
    (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (htau : 0 ≤ tau) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
        n r N deviation tau) ≤
      ENNReal.ofReal
        (∑ x ∈ compactifiedChordSourceGrid N, ∑ y ∈ compactifiedChordSourceGrid N,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
            n r x y profileEpsilon deviation +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
  rw [← MeasureTheory.ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  convert referenceAbsTail_compactified_measureReal_le
      k hn hr hN profileEpsilon deviation tau hprofileEpsilon hdeviation
      hdeviation_lt_reference htau using 1
  simp_rw [Finset.sum_subtype (compactifiedChordSourceGrid N) (fun _ ↦ Iff.rfl)]

/-- The factorial/reference kernel-comparison event has an ENNReal failure ledger, ready to
intersect with the existing finite sine--cosine covariance event. -/
theorem initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent_compl_measure_le_calibrated
    {n r N : ℕ} (k : Fin n) (B A W H profileEpsilon deviation tau : ℝ)
    (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (htau : 0 ≤ tau) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
        n r N B A W H deviation tau)ᶜ ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
      ENNReal.ofReal
        (∑ x ∈ compactifiedChordSourceGrid N, ∑ y ∈ compactifiedChordSourceGrid N,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
            n r x y profileEpsilon deviation +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
  unfold initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
  rw [compl_inter, compl_compl]
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        ((initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ ∪
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N deviation tau) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N deviation tau) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        ENNReal.ofReal
          (∑ x ∈ compactifiedChordSourceGrid N, ∑ y ∈ compactifiedChordSourceGrid N,
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
              n r x y profileEpsilon deviation +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
      exact add_le_add
        (initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_measure_le_calibrated
          n r B A W H hn hB hA hW hH)
        (referenceAbsTail_compactified_measure_le
          k hn hr hN profileEpsilon deviation tau hprofileEpsilon hdeviation
          hdeviation_lt_reference htau)

/-- The combined factorial/reference kernel comparison failure has the
explicit sum of the calibrated factorial and compactified literal-tail
charges. -/
theorem
    initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent_compl_measureReal_le_calibrated
    {n r N : ℕ} (k : Fin n) (B A W H profileEpsilon deviation tau : ℝ)
    (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (htau : 0 ≤ tau) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
        n r N B A W H deviation tau)ᶜ ≤
      (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
      (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
          n r x y profileEpsilon deviation +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
          n r N B A W H deviation tau)ᶜ ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)ᶜ +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
            n r N deviation tau) :=
      initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent_compl_measureReal_le
        B A W H deviation tau
    _ ≤ (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
          initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
            n r x y profileEpsilon deviation +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
      exact add_le_add
        (initialization_fullEntryFactorialCauchyHiddenGoodEvent_compl_real_measure_le_calibrated
          n r B A W H hn hB hA hW hH)
        (referenceAbsTail_compactified_measureReal_le
          k hn hr hN profileEpsilon deviation tau hprofileEpsilon hdeviation
          hdeviation_lt_reference htau)

end

end MMNNTrain
