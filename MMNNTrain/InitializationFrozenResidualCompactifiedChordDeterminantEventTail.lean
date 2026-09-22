import MMNNTrain.InitializationFrozenResidualCompactifiedChordDeterminantEvent
import MMNNTrain.InitializationFrozenResidualWeightedTestPerturbation
import MMNNTrain.InitializationFullEntryGaussianBudgetNonneg

/-!
An explicit failure ledger for the raw compactified-chord determinant event.

The four bad events are the null unit-frequency complement, the source-uniform
section tail, the centered sine--cosine covariance tail, and the calibrated
factorial/reference-kernel tail.  The final theorem also transfers the ledger
to the pushforward determinant event, conditional only on measurability of
that target event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The source-uniform compactified-chord Hoeffding charge. -/
def compactifiedChordDeterminantSourceFailureCharge (n sourceMesh : ℕ)
    (sectionEpsilon : ℝ) : ℝ :=
  ((sourceMesh + 1 : ℕ) : ℝ) *
    (2 * Real.exp (-((n : ℝ) * sectionEpsilon) ^ 2 /
      (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
        boundedIntervalSubgaussianVariance (-1) 1)))

/-- One of the two identical finite-matrix covariance charges, specialized to
the norm bound `2` for the limiting-section weighted five tests. -/
def compactifiedChordDeterminantSingleCovarianceFailureCharge (n : ℕ)
    (centeredEpsilon : ℝ) : ℝ :=
  ∑ _ij : Fin 5 × Fin 5, 4 * Real.exp (-(2 * centeredEpsilon) ^ 2 /
    (2 * ∑ _k : Fin n,
      boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 2) ^ 2)))

/-- The calibrated factorial and compactified Gaussian-chord reference charge. -/
def compactifiedChordDeterminantReferenceFailureCharge
    (n r kernelMesh : ℕ) (B A W H profileEpsilon deviation tau : ℝ) : ℝ :=
  (fullEntryGaussianFailureBudget n r B A W H +
      (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
    (∑ x ∈ compactifiedChordSourceGrid kernelMesh,
      ∑ y ∈ compactifiedChordSourceGrid kernelMesh,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
          n r x y profileEpsilon deviation +
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)))

/-- The fully explicit real failure charge for the determinant good event. -/
def compactifiedChordDeterminantFailureCharge
    (n r sourceMesh kernelMesh : ℕ)
    (B A W H sectionEpsilon centeredEpsilon profileEpsilon deviation tau : ℝ) : ℝ :=
  compactifiedChordDeterminantSourceFailureCharge n sourceMesh sectionEpsilon +
    (compactifiedChordDeterminantSingleCovarianceFailureCharge n centeredEpsilon +
      compactifiedChordDeterminantSingleCovarianceFailureCharge n centeredEpsilon) +
    compactifiedChordDeterminantReferenceFailureCharge
      n r kernelMesh B A W H profileEpsilon deviation tau

/-- The same ledger in the native codomain of `Measure`. -/
def compactifiedChordDeterminantFailureChargeENNReal
    (n r sourceMesh kernelMesh : ℕ)
    (B A W H sectionEpsilon centeredEpsilon profileEpsilon deviation tau : ℝ) : ENNReal :=
  ENNReal.ofReal
      (compactifiedChordDeterminantSourceFailureCharge n sourceMesh sectionEpsilon) +
    (ENNReal.ofReal
        (compactifiedChordDeterminantSingleCovarianceFailureCharge n centeredEpsilon) +
      ENNReal.ofReal
        (compactifiedChordDeterminantSingleCovarianceFailureCharge n centeredEpsilon)) +
    (ENNReal.ofReal
        (fullEntryGaussianFailureBudget n r B A W H +
          (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
      ENNReal.ofReal
        (∑ x ∈ compactifiedChordSourceGrid kernelMesh,
          ∑ y ∈ compactifiedChordSourceGrid kernelMesh,
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
              n r x y profileEpsilon deviation +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)))
    )

private theorem limitingCompactifiedChordWeightedFiveTests_norm_le_two
    (x y : ℝ) (i : Fin 5) :
    ‖limitingCompactifiedChordWeightedFiveTests x y i‖ ≤ 2 := by
  apply norm_weightedTrigonometricFiveTestL2_le_two_of_abs_le_one
  intro z _hz
  exact (abs_uniformSineFeatureCompactDensityExtension_le_norm
    (uniformSineFeatureLimitCompactifiedChordCompactSection x y) z).trans
      (norm_uniformSineFeatureLimitCompactifiedChordCompactSection_le_one x y)

/-- The complement of the raw determinant good event has the explicit ENNReal
failure ledger.  The unit-frequency complement contributes exactly zero. -/
theorem measure_initializationFrozenResidualCompactifiedChordDeterminantGoodEvent_compl_le
    {n r M sourceMesh kernelMesh : ℕ} (k : Fin n)
    (B A W H x y sectionEpsilon centeredEpsilon profileEpsilon deviation tau : ℝ)
    (hn : n ≠ 0) (hr : 0 < r) (hsourceMesh : 0 < sourceMesh)
    (hkernelMesh : 0 < kernelMesh)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hcenteredEpsilon : 0 ≤ centeredEpsilon)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ s ∈ compactifiedChordSourceGrid kernelMesh,
      ∀ t ∈ compactifiedChordSourceGrid kernelMesh,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r s t)
    (htau : 0 ≤ tau) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationFrozenResidualCompactifiedChordDeterminantGoodEvent
        n r M sourceMesh kernelMesh B A W H x y sectionEpsilon centeredEpsilon
          deviation tau)ᶜ ≤
      compactifiedChordDeterminantFailureChargeENNReal n r sourceMesh kernelMesh
        B A W H sectionEpsilon centeredEpsilon profileEpsilon deviation tau := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let S := initializationCompactifiedChordSourceUniformTailEvent
    n r sourceMesh x y sectionEpsilon
  let C : Set (InitializationCoordinate n r → ℝ) :=
    initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent M
      (limitingCompactifiedChordWeightedFiveTests x y) centeredEpsilon
  let R := initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
    n r kernelMesh B A W H deviation tau
  have hfrequency : μ (allInnerFrequencyUnitEvent n r)ᶜ = 0 := by
    exact ae_iff.mp (ae_mem_allInnerFrequencyUnitEvent n r)
  have hsource : μ S ≤ ENNReal.ofReal
      (compactifiedChordDeterminantSourceFailureCharge n sourceMesh sectionEpsilon) := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (initializationCompactifiedChordSourceUniformTailEvent_measureReal_le
        (Nat.pos_of_ne_zero hn) hsourceMesh x y sectionEpsilon hsectionEpsilon)
  have hcovariance : μ Cᶜ ≤
      ENNReal.ofReal
          (compactifiedChordDeterminantSingleCovarianceFailureCharge n centeredEpsilon) +
        ENNReal.ofReal
          (compactifiedChordDeterminantSingleCovarianceFailureCharge n centeredEpsilon) := by
    simpa only [C, compactifiedChordDeterminantSingleCovarianceFailureCharge] using
      (measure_initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent_compl_le
        M (limitingCompactifiedChordWeightedFiveTests x y) (B := 2)
          (by norm_num) (limitingCompactifiedChordWeightedFiveTests_norm_le_two x y)
          hcenteredEpsilon)
  have hreference : μ Rᶜ ≤
      ENNReal.ofReal
          (fullEntryGaussianFailureBudget n r B A W H +
            (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        ENNReal.ofReal
          (∑ s ∈ compactifiedChordSourceGrid kernelMesh,
            ∑ t ∈ compactifiedChordSourceGrid kernelMesh,
              initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
                n r s t profileEpsilon deviation +
            2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
    simpa only [R] using
      (initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent_compl_measure_le_calibrated
        k B A W H profileEpsilon deviation tau hn hr hkernelMesh hB hA hW hH
          hprofileEpsilon hdeviation hdeviation_lt_reference htau)
  change μ ((allInnerFrequencyUnitEvent n r ∩ Sᶜ ∩ C ∩ R)ᶜ) ≤ _
  rw [compl_inter, compl_inter, compl_inter, compl_compl]
  calc
    μ ((allInnerFrequencyUnitEvent n r)ᶜ ∪ S ∪ Cᶜ ∪ Rᶜ) ≤
        (μ (allInnerFrequencyUnitEvent n r)ᶜ + μ S + μ Cᶜ) + μ Rᶜ := by
      calc
        _ ≤ μ ((allInnerFrequencyUnitEvent n r)ᶜ ∪ S ∪ Cᶜ) + μ Rᶜ :=
          measure_union_le _ _
        _ ≤ (μ ((allInnerFrequencyUnitEvent n r)ᶜ ∪ S) + μ Cᶜ) + μ Rᶜ :=
          add_le_add (measure_union_le _ _) le_rfl
        _ ≤ (μ (allInnerFrequencyUnitEvent n r)ᶜ + μ S + μ Cᶜ) + μ Rᶜ :=
          add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ ≤ compactifiedChordDeterminantFailureChargeENNReal n r sourceMesh kernelMesh
        B A W H sectionEpsilon centeredEpsilon profileEpsilon deviation tau := by
      rw [hfrequency, zero_add]
      exact add_le_add (add_le_add hsource hcovariance) hreference

/-- Real-valued version of the explicit determinant-event failure ledger. -/
theorem measureReal_initializationFrozenResidualCompactifiedChordDeterminantGoodEvent_compl_le
    {n r M sourceMesh kernelMesh : ℕ} (k : Fin n)
    (B A W H x y sectionEpsilon centeredEpsilon profileEpsilon deviation tau : ℝ)
    (hn : n ≠ 0) (hr : 0 < r) (hsourceMesh : 0 < sourceMesh)
    (hkernelMesh : 0 < kernelMesh)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hcenteredEpsilon : 0 ≤ centeredEpsilon)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ s ∈ compactifiedChordSourceGrid kernelMesh,
      ∀ t ∈ compactifiedChordSourceGrid kernelMesh,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r s t)
    (htau : 0 ≤ tau) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationFrozenResidualCompactifiedChordDeterminantGoodEvent
        n r M sourceMesh kernelMesh B A W H x y sectionEpsilon centeredEpsilon
          deviation tau)ᶜ ≤
      compactifiedChordDeterminantFailureCharge n r sourceMesh kernelMesh
        B A W H sectionEpsilon centeredEpsilon profileEpsilon deviation tau := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let S := initializationCompactifiedChordSourceUniformTailEvent
    n r sourceMesh x y sectionEpsilon
  let C : Set (InitializationCoordinate n r → ℝ) :=
    initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent M
      (limitingCompactifiedChordWeightedFiveTests x y) centeredEpsilon
  let R := initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent
    n r kernelMesh B A W H deviation tau
  have hfrequency : μ.real (allInnerFrequencyUnitEvent n r)ᶜ = 0 := by
    change (μ (allInnerFrequencyUnitEvent n r)ᶜ).toReal = 0
    rw [show μ (allInnerFrequencyUnitEvent n r)ᶜ = 0 from
      ae_iff.mp (ae_mem_allInnerFrequencyUnitEvent n r)]
    rfl
  have hsource : μ.real S ≤
      compactifiedChordDeterminantSourceFailureCharge n sourceMesh sectionEpsilon := by
    exact initializationCompactifiedChordSourceUniformTailEvent_measureReal_le
      (Nat.pos_of_ne_zero hn) hsourceMesh x y sectionEpsilon hsectionEpsilon
  have hcovariance : μ.real Cᶜ ≤
      compactifiedChordDeterminantSingleCovarianceFailureCharge n centeredEpsilon +
        compactifiedChordDeterminantSingleCovarianceFailureCharge n centeredEpsilon := by
    have hcharge : 0 ≤
        compactifiedChordDeterminantSingleCovarianceFailureCharge n centeredEpsilon := by
      unfold compactifiedChordDeterminantSingleCovarianceFailureCharge
      positivity
    change (μ Cᶜ).toReal ≤
      compactifiedChordDeterminantSingleCovarianceFailureCharge n centeredEpsilon +
        compactifiedChordDeterminantSingleCovarianceFailureCharge n centeredEpsilon
    rw [← ENNReal.toReal_ofReal (add_nonneg hcharge hcharge)]
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2
    rw [ENNReal.ofReal_add hcharge hcharge]
    simpa only [C, compactifiedChordDeterminantSingleCovarianceFailureCharge] using
      (measure_initializationFrozenHiddenTaylorSineCosineCenteredCovarianceMatrixGoodEvent_compl_le
        M (limitingCompactifiedChordWeightedFiveTests x y) (B := 2)
          (by norm_num) (limitingCompactifiedChordWeightedFiveTests_norm_le_two x y)
          hcenteredEpsilon)
  have hreference : μ.real Rᶜ ≤
      compactifiedChordDeterminantReferenceFailureCharge
        n r kernelMesh B A W H profileEpsilon deviation tau := by
    have h :=
      initializationFrozenHiddenTaylorGaussianChordReferenceGoodEvent_compl_measureReal_le_calibrated
        k B A W H profileEpsilon deviation tau hn hr hkernelMesh hB hA hW hH
          hprofileEpsilon hdeviation hdeviation_lt_reference htau
    change μ.real Rᶜ ≤ _
    unfold compactifiedChordDeterminantReferenceFailureCharge
    convert h using 1
    simp_rw [Finset.sum_subtype (compactifiedChordSourceGrid kernelMesh) (fun _ ↦ Iff.rfl)]
  change μ.real ((allInnerFrequencyUnitEvent n r ∩ Sᶜ ∩ C ∩ R)ᶜ) ≤ _
  rw [compl_inter, compl_inter, compl_inter, compl_compl]
  calc
    μ.real ((allInnerFrequencyUnitEvent n r)ᶜ ∪ S ∪ Cᶜ ∪ Rᶜ) ≤
        (μ.real (allInnerFrequencyUnitEvent n r)ᶜ + μ.real S + μ.real Cᶜ) +
          μ.real Rᶜ := by
      calc
        _ ≤ μ.real ((allInnerFrequencyUnitEvent n r)ᶜ ∪ S ∪ Cᶜ) +
            μ.real Rᶜ := measureReal_union_le _ _
        _ ≤ (μ.real ((allInnerFrequencyUnitEvent n r)ᶜ ∪ S) + μ.real Cᶜ) +
            μ.real Rᶜ := add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ (μ.real (allInnerFrequencyUnitEvent n r)ᶜ + μ.real S + μ.real Cᶜ) +
            μ.real Rᶜ :=
          add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
    _ ≤ compactifiedChordDeterminantFailureCharge n r sourceMesh kernelMesh
        B A W H sectionEpsilon centeredEpsilon profileEpsilon deviation tau := by
      rw [hfrequency, zero_add]
      exact add_le_add (add_le_add hsource hcovariance) hreference

/-- The raw good-event inclusion bounds the determinant-event preimage
complement without any measurability premise on the target event. -/
theorem measure_frozenResidualFiveRowGramDeterminantEvent_preimage_compl_le
    {n r M sourceMesh kernelMesh : ℕ} (k : Fin n)
    (B A W H x y : ℝ) {sectionEpsilon centeredEpsilon profileEpsilon deviation tau rho d : ℝ}
    (hn : n ≠ 0) (hr : 0 < r) (hsourceMesh : 0 < sourceMesh)
    (hkernelMesh : 0 < kernelMesh)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hcenteredEpsilon : 0 ≤ centeredEpsilon)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ s ∈ compactifiedChordSourceGrid kernelMesh,
      ∀ t ∈ compactifiedChordSourceGrid kernelMesh,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r s t)
    (htau : 0 ≤ tau)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsectionError : 0 ≤ sectionEpsilon + 4 / (sourceMesh : ℝ))
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hrho : 0 ≤ rho)
    (hbudget : 8 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) +
      (centeredEpsilon + 4 *
        (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r kernelMesh tau))) ≤ rho)
    (hdet : d ≤ Matrix.det
      (initializationGaussianChordReferenceWeightedFiveTestMatrix n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y))) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      ((nonAmplitudeEnvironmentTuple n r) ⁻¹'
        (frozenResidualFiveRowGramDeterminantEvent n r M x y
          (d - 600 * rho * (2 + rho) ^ 4))ᶜ) ≤
      compactifiedChordDeterminantFailureChargeENNReal n r sourceMesh kernelMesh
        B A W H sectionEpsilon centeredEpsilon profileEpsilon deviation tau := by
  apply le_trans (measure_mono (Set.compl_subset_compl.mpr
    (initializationFrozenResidualCompactifiedChordDeterminantGoodEvent_subset_preimage
      hn B A W H x y hcenter hsectionError hdeviation htau hsmall hrho hbudget hdet)))
  exact measure_initializationFrozenResidualCompactifiedChordDeterminantGoodEvent_compl_le
    k B A W H x y sectionEpsilon centeredEpsilon profileEpsilon deviation tau hn hr
      hsourceMesh hkernelMesh hB hA hW hH hsectionEpsilon hcenteredEpsilon
      hprofileEpsilon hdeviation hdeviation_lt_reference htau

/-- Pushforward form of the determinant-event failure bound.  The sole extra
premise is measurability of the literal determinant event itself. -/
theorem measure_map_frozenResidualFiveRowGramDeterminantEvent_compl_le
    {n r M sourceMesh kernelMesh : ℕ} (k : Fin n)
    (B A W H x y : ℝ) {sectionEpsilon centeredEpsilon profileEpsilon deviation tau rho d : ℝ}
    (hdetMeasurable : MeasurableSet (frozenResidualFiveRowGramDeterminantEvent n r M x y
      (d - 600 * rho * (2 + rho) ^ 4)))
    (hn : n ≠ 0) (hr : 0 < r) (hsourceMesh : 0 < sourceMesh)
    (hkernelMesh : 0 < kernelMesh)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hsectionEpsilon : 0 ≤ sectionEpsilon)
    (hcenteredEpsilon : 0 ≤ centeredEpsilon)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ s ∈ compactifiedChordSourceGrid kernelMesh,
      ∀ t ∈ compactifiedChordSourceGrid kernelMesh,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r s t)
    (htau : 0 ≤ tau)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsectionError : 0 ≤ sectionEpsilon + 4 / (sourceMesh : ℝ))
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hrho : 0 ≤ rho)
    (hbudget : 8 * (sectionEpsilon + 4 / (sourceMesh : ℝ)) +
      (centeredEpsilon + 4 *
        (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r kernelMesh tau))) ≤ rho)
    (hdet : d ≤ Matrix.det
      (initializationGaussianChordReferenceWeightedFiveTestMatrix n r
        (uniformSineFeatureLimitCompactifiedChordCompactSection x y))) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r))
      (frozenResidualFiveRowGramDeterminantEvent n r M x y
        (d - 600 * rho * (2 + rho) ^ 4))ᶜ ≤
      compactifiedChordDeterminantFailureChargeENNReal n r sourceMesh kernelMesh
        B A W H sectionEpsilon centeredEpsilon profileEpsilon deviation tau := by
  rw [Measure.map_apply]
  · exact measure_frozenResidualFiveRowGramDeterminantEvent_preimage_compl_le
      k B A W H x y hn hr hsourceMesh hkernelMesh hB hA hW hH hsectionEpsilon
        hcenteredEpsilon hprofileEpsilon hdeviation hdeviation_lt_reference htau hcenter
        hsectionError hsmall hrho hbudget hdet
  · exact measurable_pi_lambda _ fun q ↦ measurable_pi_apply (q : InitializationCoordinate n r)
  · exact hdetMeasurable.compl

end

end MMNNTrain
