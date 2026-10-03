import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldUniformBallTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldFiniteGridPositiveVarianceTail

/-!
# Uniform initialized matrix-field tail with a positive variance cap

The fixed Gaussian variance is enlarged to one positive cap before the finite
grid union.  This remains valid when a grid point has zero exact variance.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- The deterministic grid transfer, separated from the probabilistic estimate.
It can also be reused for other finite-grid tail estimates. -/
theorem initializationPostKickMatrixFieldBallBadEvent_subset_fineGridUnion
    (n r : ℕ) (hn : n ≠ 0)
    (R B T H : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hH : 0 < H)
    (Env : Set (NonAmplitudeEnvironment n r))
    (hrow : ∀ e ∈ Env, ∀ k,
      ∑ i, postKickMatrixEnvironmentOuterWeight e k i ^ 2 ≤ 1) :
    initializationPostKickMatrixFieldBallBadEvent n r R T H ⊆
      {sample | nonAmplitudeEnvironmentTuple n r sample ∉ Env} ∪
      ((initializationStandardizedOutputAmplitudeEnergyShellEvent n r B)ᶜ ∪
        {sample | ∃ s : hiddenSiteBallGridIndex r R
            (postKickMatrixFieldFineMesh n (B ^ 2) H),
          ∃ v : fineUnitSphereGridIndex r
            (postKickMatrixFieldFineMesh n (B ^ 2) H),
            T ≤ |postKickAnchoredMatrixFieldQuadratic
              (decodeInitialization sample).1.outerWeight
              (decodeInitialization sample).1.outerBias
              (hiddenSiteBallGridNode r R
                (postKickMatrixFieldFineMesh n (B ^ 2) H) s)
              (fineUnitSphereGridFunction r
                (postKickMatrixFieldFineMesh n (B ^ 2) H) v)
              (initializationOutputAmplitudeVector n r sample)|}) := by
  let mesh := postKickMatrixFieldFineMesh n (B ^ 2) H
  let shell := initializationStandardizedOutputAmplitudeEnergyShellEvent n r B
  intro sample hbad
  rcases hbad with ⟨z, u, hz, hu, hbad⟩
  by_cases he : nonAmplitudeEnvironmentTuple n r sample ∈ Env
  · by_cases hs : sample ∈ shell
    · right
      right
      by_contra hnotGrid
      have hrow' : ∀ k,
          ∑ i, (decodeInitialization sample).1.outerWeight k i ^ 2 ≤ 1 := by
        intro k
        simpa only [postKickMatrixEnvironmentOuterWeight,
          nonAmplitudeEnvironmentTuple, decodeInitialization_outerWeight] using
          hrow (nonAmplitudeEnvironmentTuple n r sample) he k
      have henergy : ∑ k, initializationOutputAmplitudeVector n r sample k ^ 2 ≤
          B ^ 2 :=
        initializationOutputAmplitude_energy_le_of_standardizedEnergyShell
          hn hB sample hs
      have hgrid (s : hiddenSiteBallGridIndex r R mesh)
          (v : fineUnitSphereGridIndex r mesh) :
          |postKickAnchoredMatrixFieldQuadratic
            (decodeInitialization sample).1.outerWeight
            (decodeInitialization sample).1.outerBias
            (hiddenSiteBallGridNode r R mesh s)
            (fineUnitSphereGridFunction r mesh v)
            (initializationOutputAmplitudeVector n r sample)| ≤ T := by
        have hnot : ¬ T ≤ |postKickAnchoredMatrixFieldQuadratic
            (decodeInitialization sample).1.outerWeight
            (decodeInitialization sample).1.outerBias
            (hiddenSiteBallGridNode r R mesh s)
            (fineUnitSphereGridFunction r mesh v)
            (initializationOutputAmplitudeVector n r sample)| := by
          intro h
          exact hnotGrid ⟨s, v, h⟩
        exact le_of_lt (lt_of_not_ge hnot)
      have hcap := postKickAnchoredMatrixField_le_of_calibratedFineGrid
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias
        (initializationOutputAmplitudeVector n r sample)
        hR hH hrow' henergy hgrid z u hz hu
      exact (not_lt_of_ge hcap) hbad
    · right
      left
      exact hs
  · left
    exact he

/-- The zero-exact-variance-safe uniform hidden-ball tail.  All Gaussian
grid points use the same positive variance cap `V`. -/
theorem initializationPostKickMatrixFieldBallBadEvent_measure_le_of_variance_cap
    (n r : ℕ) (hn : n ≠ 0)
    (R B T H : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hH : 0 < H)
    (Env : Set (NonAmplitudeEnvironment n r)) (hEnv : MeasurableSet Env)
    (hrow : ∀ e ∈ Env, ∀ k,
      ∑ i, postKickMatrixEnvironmentOuterWeight e k i ^ 2 ≤ 1)
    (V : ℝ≥0) (hV : 0 < V)
    (hproxy : ∀ e ∈ Env,
      ∀ s : hiddenSiteBallGridIndex r R (postKickMatrixFieldFineMesh n (B ^ 2) H),
      ∀ v : fineUnitSphereGridIndex r (postKickMatrixFieldFineMesh n (B ^ 2) H),
        postKickInitializedMatrixFieldVarianceProxy
          (postKickMatrixEnvironmentOuterWeight e)
          (postKickMatrixEnvironmentOuterBias e)
          (hiddenSiteBallGridNode r R (postKickMatrixFieldFineMesh n (B ^ 2) H) s)
          (fineUnitSphereGridFunction r (postKickMatrixFieldFineMesh n (B ^ 2) H) v) ≤
            V) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationPostKickMatrixFieldBallBadEvent n r R T H) ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)) Envᶜ +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationStandardizedOutputAmplitudeEnergyShellEvent n r B)ᶜ +
      (((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r)) Envᶜ +
        ENNReal.ofReal
          (((hiddenSiteBallGridResolution r R
            (postKickMatrixFieldFineMesh n (B ^ 2) H) + 1) ^ r *
              Fintype.card
                (fineUnitSphereGridIndex r (postKickMatrixFieldFineMesh n (B ^ 2) H)) :
                  ℕ) * (2 * Real.exp (-T ^ 2 / (2 * (V : ℝ)))))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let mesh := postKickMatrixFieldFineMesh n (B ^ 2) H
  let shell := initializationStandardizedOutputAmplitudeEnergyShellEvent n r B
  let gridBad : Set (InitializationCoordinate n r → ℝ) :=
    {sample | ∃ s : hiddenSiteBallGridIndex r R mesh,
      ∃ v : fineUnitSphereGridIndex r mesh,
        T ≤ |postKickAnchoredMatrixFieldQuadratic
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias
          (hiddenSiteBallGridNode r R mesh s)
          (fineUnitSphereGridFunction r mesh v)
          (initializationOutputAmplitudeVector n r sample)|}
  have hX : Measurable X := by
    dsimp [X, nonAmplitudeEnvironmentTuple]
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply _
  have hsubset : initializationPostKickMatrixFieldBallBadEvent n r R T H ⊆
      {sample | X sample ∉ Env} ∪ (shellᶜ ∪ gridBad) :=
    initializationPostKickMatrixFieldBallBadEvent_subset_fineGridUnion
      n r hn R B T H hR hB hH Env hrow
  have hmap : μ {sample | X sample ∉ Env} = (μ.map X) Envᶜ := by
    change μ (X ⁻¹' Envᶜ) = (μ.map X) Envᶜ
    exact (Measure.map_apply hX hEnv.compl).symm
  have hgridTail : μ gridBad ≤
      (μ.map X) Envᶜ +
        ENNReal.ofReal
          (((hiddenSiteBallGridResolution r R mesh + 1) ^ r *
            Fintype.card (fineUnitSphereGridIndex r mesh) : ℕ) *
              (2 * Real.exp (-T ^ 2 / (2 * (V : ℝ))))) := by
    simpa only [hiddenSiteBallGridIndex_card] using
      (postKickInitializedMatrixField_finiteGrid_absTail_of_variance_le
        (hiddenSiteBallGridNode r R mesh)
        (fineUnitSphereGridFunction r mesh)
        Env hEnv T hT V hV hproxy)
  calc
    μ (initializationPostKickMatrixFieldBallBadEvent n r R T H) ≤
        μ ({sample | X sample ∉ Env} ∪ (shellᶜ ∪ gridBad)) :=
      measure_mono hsubset
    _ ≤ μ {sample | X sample ∉ Env} + μ (shellᶜ ∪ gridBad) :=
      measure_union_le _ _
    _ ≤ μ {sample | X sample ∉ Env} + (μ shellᶜ + μ gridBad) :=
      add_le_add le_rfl (measure_union_le _ _)
    _ ≤ (μ.map X) Envᶜ + μ shellᶜ +
        ((μ.map X) Envᶜ +
          ENNReal.ofReal
            (((hiddenSiteBallGridResolution r R mesh + 1) ^ r *
              Fintype.card (fineUnitSphereGridIndex r mesh) : ℕ) *
                (2 * Real.exp (-T ^ 2 / (2 * (V : ℝ)))))) := by
      rw [hmap]
      simpa only [add_assoc] using add_le_add le_rfl (add_le_add le_rfl hgridTail)

#print axioms initializationPostKickMatrixFieldBallBadEvent_subset_fineGridUnion
#print axioms initializationPostKickMatrixFieldBallBadEvent_measure_le_of_variance_cap

end

end MMNNTrain
