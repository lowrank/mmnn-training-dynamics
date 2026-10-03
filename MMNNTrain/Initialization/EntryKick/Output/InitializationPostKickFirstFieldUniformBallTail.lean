import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFirstFieldFiniteGridTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickFirstFieldBallGridTransfer
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationPhysicalAmplitudeEnergyShell

/-!
# Uniform initialized first-field tail on a hidden-value ball

The conditional Gaussian estimate is taken only on a deterministic paired
grid. The deterministic off-grid modulus then permits a hidden site chosen
after observing the initialization.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Failure of the first-field cap at a possibly sample-dependent hidden
site and a unit test direction. -/
def initializationPostKickFirstFieldBallBadEvent (n r : ℕ)
    (R T H : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {sample | ∃ z u : Fin r → ℝ,
    (∑ i, z i ^ 2) ≤ R ^ 2 ∧ (∑ i, u i ^ 2) = 1 ∧
      T + H < |postKickAnchoredResponseProjection
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias z u
        (initializationOutputAmplitudeVector n r sample)|}

/-- The concrete row-fourth event, amplitude shell, and positive-variance
finite-grid Gaussian tail control the whole hidden ball. -/
theorem initializationPostKickFirstFieldBallBadEvent_measure_le_rowGood
    (n r : ℕ) (hn : n ≠ 0) (hr : 0 < r)
    (R B T H : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hH : 0 < H) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationPostKickFirstFieldBallBadEvent n r R T H) ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r))
            (outerRowFourthEnvironmentGoodEvent n r)ᶜ +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
          (initializationStandardizedOutputAmplitudeEnergyShellEvent n r B)ᶜ +
      (((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (nonAmplitudeEnvironmentTuple n r))
            (outerRowFourthEnvironmentGoodEvent n r)ᶜ +
        ENNReal.ofReal
          ((Fintype.card
            (hiddenSiteBallGridIndex r R
              (postKickMatrixFieldFineMesh n (B ^ 2) H) ×
              fineUnitSphereGridIndex r
                (postKickMatrixFieldFineMesh n (B ^ 2) H)) : ℕ) *
            (2 * Real.exp (-T ^ 2 / (2 * (1 / (r : ℝ))))))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Env := outerRowFourthEnvironmentGoodEvent n r
  let mesh := postKickMatrixFieldFineMesh n (B ^ 2) H
  let shell := initializationStandardizedOutputAmplitudeEnergyShellEvent n r B
  let gridBad : Set (InitializationCoordinate n r → ℝ) :=
    {sample | ∃ s : hiddenSiteBallGridIndex r R mesh,
      ∃ v : fineUnitSphereGridIndex r mesh,
        T ≤ |postKickAnchoredResponseProjection
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias
          (hiddenSiteBallGridNode r R mesh s)
          (fineUnitSphereGridFunction r mesh v)
          (initializationOutputAmplitudeVector n r sample)|}
  have hX : Measurable X := by
    dsimp [X, nonAmplitudeEnvironmentTuple]
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply _
  have hsubset : initializationPostKickFirstFieldBallBadEvent n r R T H ⊆
      {sample | X sample ∉ Env} ∪ (shellᶜ ∪ gridBad) := by
    intro sample hbad
    rcases hbad with ⟨z, u, hz, hu, hbad⟩
    by_cases he : X sample ∈ Env
    · by_cases hs : sample ∈ shell
      · right
        right
        by_contra hnotGrid
        have hrow : ∀ k,
            ∑ i, (decodeInitialization sample).1.outerWeight k i ^ 2 ≤ 1 := by
          intro k
          have hk := he.1 k
          change (∑ i, (decodeInitialization sample).1.outerWeight k i ^ 2) ≤ 1 at hk
          exact hk
        have henergy : ∑ k, initializationOutputAmplitudeVector n r sample k ^ 2 ≤
            B ^ 2 :=
          initializationOutputAmplitude_energy_le_of_standardizedEnergyShell
            hn hB sample hs
        have hgrid (s : hiddenSiteBallGridIndex r R mesh)
            (v : fineUnitSphereGridIndex r mesh) :
            |postKickAnchoredResponseProjection
              (decodeInitialization sample).1.outerWeight
              (decodeInitialization sample).1.outerBias
              (hiddenSiteBallGridNode r R mesh s)
              (fineUnitSphereGridFunction r mesh v)
              (initializationOutputAmplitudeVector n r sample)| ≤ T := by
          have hnot : ¬ T ≤ |postKickAnchoredResponseProjection
              (decodeInitialization sample).1.outerWeight
              (decodeInitialization sample).1.outerBias
              (hiddenSiteBallGridNode r R mesh s)
              (fineUnitSphereGridFunction r mesh v)
              (initializationOutputAmplitudeVector n r sample)| := by
            intro h
            exact hnotGrid ⟨s, v, h⟩
          exact le_of_lt (lt_of_not_ge hnot)
        have hcap := postKickAnchoredResponseProjection_le_of_calibratedFineGrid
          (decodeInitialization sample).1.outerWeight
          (decodeInitialization sample).1.outerBias
          (initializationOutputAmplitudeVector n r sample)
          hR hH hrow henergy hgrid z u hz hu
        exact (not_lt_of_ge hcap) hbad
      · right
        left
        exact hs
    · left
      exact he
  have hmap : μ {sample | X sample ∉ Env} = (μ.map X) Envᶜ := by
    change μ (X ⁻¹' Envᶜ) = (μ.map X) Envᶜ
    exact (Measure.map_apply hX
      (measurableSet_outerRowFourthEnvironmentGoodEvent n r).compl).symm
  have hgridTail : μ gridBad ≤
      (μ.map X) Envᶜ +
        ENNReal.ofReal
          ((Fintype.card (hiddenSiteBallGridIndex r R mesh ×
            fineUnitSphereGridIndex r mesh) : ℕ) *
              (2 * Real.exp (-T ^ 2 / (2 * (1 / (r : ℝ)))))) := by
    simpa only [Fintype.card_prod, μ, X, Env, gridBad, mesh] using
      (postKickInitializedFirstField_finiteGrid_absTail_of_rowFourthEnvironment
        (n := n) (r := r) (by omega) hr
        (hiddenSiteBallGridNode r R mesh)
        (fineUnitSphereGridFunction r mesh)
        (fun v ↦ fineUnitSphereGridFunction_unit v) T hT)
  calc
    μ (initializationPostKickFirstFieldBallBadEvent n r R T H) ≤
        μ ({sample | X sample ∉ Env} ∪ (shellᶜ ∪ gridBad)) :=
      measure_mono hsubset
    _ ≤ μ {sample | X sample ∉ Env} + μ (shellᶜ ∪ gridBad) :=
      measure_union_le _ _
    _ ≤ μ {sample | X sample ∉ Env} + (μ shellᶜ + μ gridBad) :=
      add_le_add le_rfl (measure_union_le _ _)
    _ ≤ (μ.map X) Envᶜ + μ shellᶜ +
        ((μ.map X) Envᶜ +
          ENNReal.ofReal
            ((Fintype.card (hiddenSiteBallGridIndex r R mesh ×
              fineUnitSphereGridIndex r mesh) : ℕ) *
                (2 * Real.exp (-T ^ 2 / (2 * (1 / (r : ℝ))))))) := by
      rw [hmap]
      simpa only [add_assoc] using add_le_add le_rfl (add_le_add le_rfl hgridTail)

#print axioms initializationPostKickFirstFieldBallBadEvent_measure_le_rowGood

end

end MMNNTrain
