import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldFiniteGridTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixFieldFineGridTransfer
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationPhysicalAmplitudeEnergyShell

/-!
# Uniform initialized matrix-field tail on a hidden-value ball

The Gaussian estimate is applied only at deterministic grid nodes.  The
sample-dependent hidden site is introduced afterward, through deterministic
off-grid control on the same row and amplitude energy event.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Failure of a matrix-field cap at some, possibly initialization-dependent,
site in a Euclidean hidden ball and some unit test direction. -/
def initializationPostKickMatrixFieldBallBadEvent (n r : ℕ)
    (R T H : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {sample | ∃ z u : Fin r → ℝ,
    (∑ i, z i ^ 2) ≤ R ^ 2 ∧ (∑ i, u i ^ 2) = 1 ∧
      T + H < |postKickAnchoredMatrixFieldQuadratic
        (decodeInitialization sample).1.outerWeight
        (decodeInitialization sample).1.outerBias z u
        (initializationOutputAmplitudeVector n r sample)|}

/-- The conditional Gaussian finite-grid tail and deterministic fine-grid
transfer give a uniform bound, including adaptive hidden sites.  The row
environment charge occurs twice with this simple outer-union formulation;
it can be budgeted together with the amplitude-shell charge. -/
theorem initializationPostKickMatrixFieldBallBadEvent_measure_le
    (n r : ℕ) (hn : n ≠ 0)
    (R B T H q : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hH : 0 < H) (hq : 0 ≤ q)
    (Env : Set (NonAmplitudeEnvironment n r)) (hEnv : MeasurableSet Env)
    (hrow : ∀ e ∈ Env, ∀ k,
      ∑ i, postKickMatrixEnvironmentOuterWeight e k i ^ 2 ≤ 1)
    (hproxy : ∀ e ∈ Env,
      ∀ s : hiddenSiteBallGridIndex r R (postKickMatrixFieldFineMesh n (B ^ 2) H),
      ∀ v : fineUnitSphereGridIndex r (postKickMatrixFieldFineMesh n (B ^ 2) H),
        2 * Real.exp (-T ^ 2 /
          (2 * (postKickInitializedMatrixFieldVarianceProxy
            (postKickMatrixEnvironmentOuterWeight e)
            (postKickMatrixEnvironmentOuterBias e)
            (hiddenSiteBallGridNode r R (postKickMatrixFieldFineMesh n (B ^ 2) H) s)
            (fineUnitSphereGridFunction r (postKickMatrixFieldFineMesh n (B ^ 2) H) v)
              : ℝ))) ≤ q) :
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
                  ℕ) * q)) := by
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
      {sample | X sample ∉ Env} ∪ (shellᶜ ∪ gridBad) := by
    intro sample hbad
    rcases hbad with ⟨z, u, hz, hu, hbad⟩
    by_cases he : X sample ∈ Env
    · by_cases hs : sample ∈ shell
      · right
        right
        by_contra hnotGrid
        have hrow' : ∀ k,
            ∑ i, (decodeInitialization sample).1.outerWeight k i ^ 2 ≤ 1 := by
          intro k
          simpa only [X, postKickMatrixEnvironmentOuterWeight,
            nonAmplitudeEnvironmentTuple, decodeInitialization_outerWeight] using
            hrow (X sample) he k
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
  have hmap : μ {sample | X sample ∉ Env} = (μ.map X) Envᶜ := by
    change μ (X ⁻¹' Envᶜ) = (μ.map X) Envᶜ
    exact (Measure.map_apply hX hEnv.compl).symm
  have hgridTail : μ gridBad ≤
      (μ.map X) Envᶜ +
        ENNReal.ofReal
          (((hiddenSiteBallGridResolution r R mesh + 1) ^ r *
            Fintype.card (fineUnitSphereGridIndex r mesh) : ℕ) * q) := by
    exact postKickInitializedMatrixField_hiddenSiteGrid_absTail_measure_le
      R mesh (fineUnitSphereGridFunction r mesh) Env hEnv T q hT hq hproxy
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
              Fintype.card (fineUnitSphereGridIndex r mesh) : ℕ) * q)) := by
      rw [hmap]
      simpa only [add_assoc] using add_le_add le_rfl (add_le_add le_rfl hgridTail)

#print axioms initializationPostKickMatrixFieldBallBadEvent_measure_le

end

end MMNNTrain
