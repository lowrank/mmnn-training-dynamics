import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCovarianceMarkov
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineL2Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Basis-free Gram energy for the centered frozen cosine covariance

The finite-coordinate Hilbert--Schmidt energy can be expressed using only
pairwise inner products of frozen cosine rows. This removes the
environment-dependent orthonormal basis from the event's formula.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

private theorem finite_covariance_energy_eq_gram
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (row : ι → κ → ℝ) :
    (∑ i : κ, ∑ j : κ, (∑ k : ι, w k * row k i * row k j) ^ 2) =
      ∑ k : ι, ∑ l : ι, w k * w l * (∑ i : κ, row k i * row l i) ^ 2 := by
  calc
    _ = ∑ i : κ, ∑ j : κ, ∑ k : ι, ∑ l : ι,
        w k * w l * row k i * row l i * row k j * row l j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ k : ι, ∑ l : ι, ∑ i : κ, ∑ j : κ,
        w k * w l * row k i * row l i * row k j * row l j := by
      calc
        _ = ∑ i : κ, ∑ k : ι, ∑ j : κ, ∑ l : ι,
            w k * w l * row k i * row l i * row k j * row l j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = ∑ k : ι, ∑ i : κ, ∑ j : κ, ∑ l : ι,
            w k * w l * row k i * row l i * row k j * row l j := by
          rw [Finset.sum_comm]
        _ = ∑ k : ι, ∑ i : κ, ∑ l : ι, ∑ j : κ,
            w k * w l * row k i * row l i * row k j * row l j := by
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = ∑ k : ι, ∑ l : ι, ∑ i : κ, ∑ j : κ,
            w k * w l * row k i * row l i * row k j * row l j := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_comm]
    _ = ∑ k : ι, ∑ l : ι, w k * w l *
        (∑ i : κ, row k i * row l i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The centered covariance's basis-free squared Hilbert--Schmidt energy,
written only in terms of frozen cosine-row inner products. -/
noncomputable def frozenCenteredCosineCovarianceGramEnergy
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (z : InitializationCoordinate n r → ℝ) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin n,
    ((n : ℝ)⁻¹ *
      (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3)) *
    ((n : ℝ)⁻¹ *
      (initializationStandardizedOutputAmplitudeVector n r z l ^ 2 - 1 / 3)) *
    (inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A l)) ^ 2

/-- The Gram formula equals the established finite-coordinate covariance
energy for every frozen environment and every initialized amplitude. -/
theorem frozenCenteredCosineCovarianceGramEnergy_eq_coordinateMatrixEnergy
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ) (z : InitializationCoordinate n r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)] :
    frozenCenteredCosineCovarianceGramEnergy n r M e A z =
      initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
        (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
        (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z := by
  let U := frozenHiddenTaylorCosineFeatureSpan n r M e A
  let b := stdOrthonormalBasis ℝ U
  let row := frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A
  let w : Fin n → ℝ := fun k ↦ (n : ℝ)⁻¹ *
    (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3)
  have hgram (k l : Fin n) :
      ∑ i : Fin (Module.finrank ℝ U), row k i * row l i =
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k)
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A l) := by
    let x : U := ⟨outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2
      n r M e A k, frozenHiddenTaylorCosineFeatureL2_mem_span n r M e A k⟩
    let y : U := ⟨outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2
      n r M e A l, frozenHiddenTaylorCosineFeatureL2_mem_span n r M e A l⟩
    calc
      ∑ i : Fin (Module.finrank ℝ U), row k i * row l i =
          ∑ i, inner ℝ x (b i) * inner ℝ (b i) y := by
        apply Finset.sum_congr rfl
        intro i _
        change inner ℝ (b i) x * inner ℝ (b i) y = _
        rw [real_inner_comm (b i) x]
      _ = inner ℝ x y := b.sum_inner_mul_inner x y
      _ = _ := Submodule.coe_inner U x y
  have hmatrix :
      initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
        (Module.finrank ℝ U) row z =
        ∑ i : Fin (Module.finrank ℝ U), ∑ j : Fin (Module.finrank ℝ U),
          (∑ k : Fin n, w k * row k i * row k j) ^ 2 := by
    unfold initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy
      initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [w]
    ring
  rw [hmatrix, finite_covariance_energy_eq_gram w row]
  unfold frozenCenteredCosineCovarianceGramEnergy
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hgram k l]

/-- The same basis-free Gram energy on a frozen non-amplitude fibre, with the
standardized output amplitude supplied explicitly. -/
noncomputable def frozenHiddenTaylorConditionalCenteredCosineGramEnergy
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin n,
    ((n : ℝ)⁻¹ * ((EuclideanSpace.equiv (Fin n) ℝ xi k) ^ 2 - 1 / 3)) *
    ((n : ℝ)⁻¹ * ((EuclideanSpace.equiv (Fin n) ℝ xi l) ^ 2 - 1 / 3)) *
    (inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) l)) ^ 2

/-- The Gram energy is Borel in the complete non-amplitude environment and
the standardized amplitude; no measurable choice of a basis is involved. -/
theorem measurable_uncurry_frozenHiddenTaylorConditionalCenteredCosineGramEnergy
    {n r M : ℕ} :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      frozenHiddenTaylorConditionalCenteredCosineGramEnergy n r M ex.1 ex.2) := by
  let _ : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
    borel (Lp ℝ 2 normalizedIntervalMeasure)
  let _ : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (Lp ℝ 2 normalizedIntervalMeasure) := by infer_instance
  unfold frozenHiddenTaylorConditionalCenteredCosineGramEnergy
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro l _
  have hcoordinate (j : Fin n) :
      Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        (EuclideanSpace.equiv (Fin n) ℝ ex.2) j) :=
    (measurable_euclideanInitialAmplitude_coordinate j).comp measurable_snd
  have hrow (j : Fin n) :
      Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r ex.1))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r ex.1)) j) :=
    (continuous_frozenHiddenTaylorConditionalCosineFeatureL2 j).measurable.comp measurable_fst
  have hinner : Measurable (fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
        inner ℝ
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r ex.1))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r ex.1)) k)
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r ex.1))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r ex.1)) l)) :=
    Measurable.inner (𝕜 := ℝ) (hrow k) (hrow l)
  exact ((measurable_const.mul (((hcoordinate k).pow_const 2).sub measurable_const)).mul
    (measurable_const.mul (((hcoordinate l).pow_const 2).sub measurable_const))).mul
      (hinner.pow_const 2)

/-- At an initialized sample the raw Gram formula is exactly the conditional
formula evaluated at its exposed non-amplitude environment and standardized
output amplitude. -/
theorem frozenCenteredCosineCovarianceGramEnergy_eq_conditional
    {n r M : ℕ} (z : InitializationCoordinate n r → ℝ) :
    frozenCenteredCosineCovarianceGramEnergy n r M
      (outerWeightMatrixEnvironmentTuple n r z)
      (initializationOuterWeightMatrix n r z) z =
      frozenHiddenTaylorConditionalCenteredCosineGramEnergy n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
  have hrow (k : Fin n) :
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r z)
        (initializationOuterWeightMatrix n r z) k =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z))) k := by
    simpa only [nonAmplitudeEnvironmentAmplitudeLift_reconstruct] using
      (frozenCosineFeatureL2_amplitudeLift_eq_nonAmplitudeLift
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) M k)
  unfold frozenCenteredCosineCovarianceGramEnergy
    frozenHiddenTaylorConditionalCenteredCosineGramEnergy
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [initializationStandardizedOutputAmplitudeEuclideanVector,
    (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply, hrow k, hrow l]

/-- On each fixed non-amplitude fibre, the jointly measurable Gram formula
is exactly the coordinate energy used by the finite-rank Markov theorem. -/
theorem frozenHiddenTaylorConditionalCenteredCosineGramEnergy_eq_coordinateEnergy
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) :
    let _ : FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) :=
      finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
    frozenHiddenTaylorConditionalCenteredCosineGramEnergy n r M e xi =
      frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e xi := by
  let e0 := outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)
  let A0 := initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)
  let _ : FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e0 A0) :=
    finiteDimensional_frozenHiddenTaylorCosineFeatureSpan n r M e0 A0
  let z := nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)
  have hxi : initializationStandardizedOutputAmplitudeEuclideanVector n r z = xi :=
    initializationStandardizedOutputAmplitudeEuclideanVector_amplitudeLift hn e xi
  have hraw : frozenHiddenTaylorConditionalCenteredCosineGramEnergy n r M e xi =
      frozenCenteredCosineCovarianceGramEnergy n r M e0 A0 z := by
    unfold frozenHiddenTaylorConditionalCenteredCosineGramEnergy
      frozenCenteredCosineCovarianceGramEnergy
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [← hxi]
    rfl
  calc
    frozenHiddenTaylorConditionalCenteredCosineGramEnergy n r M e xi =
        frozenCenteredCosineCovarianceGramEnergy n r M e0 A0 z := hraw
    _ = initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
          (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e0 A0))
          (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e0 A0) z :=
      frozenCenteredCosineCovarianceGramEnergy_eq_coordinateMatrixEnergy n r M e0 A0 z
    _ = frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) :=
      (frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy_eq_raw n r M e z).symm
    _ = frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e xi := by rw [hxi]

end

end MMNNTrain
