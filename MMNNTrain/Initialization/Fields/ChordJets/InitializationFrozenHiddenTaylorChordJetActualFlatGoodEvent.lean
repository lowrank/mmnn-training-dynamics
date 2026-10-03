import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorChordActualUniformMargin
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetNodeFlatSourceTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetGridNodeUnionTail
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetSharedTotalAmplitudeEnergyEvent

/-!
# Flat-source good event for the literal compactified chord score

The event intersects the chart `C¹` control with the complement of the
concrete sampled-normal node-small-ball union. This file is pathwise; its
probability is supplied by separate Gaussian tail estimates.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The flat source has chart control and avoids every concrete bad normal-grid node. -/
def frozenChordJetActualScoreFlatGoodSourceEvent
    {n r M : ℕ} (z : InitializationCoordinate n r → ℝ)
    (hn : 0 < n) (hfrequency : ∀ j,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r
          (outerWeightMatrixEnvironmentTuple n r z))).innerFrequency j| ≤ 1)
    (target : RealTrigPolynomial) (K energyFloor : ℝ) (N : ℕ) :
    Set (EuclideanSpace ℝ (Fin n × Fin r)) :=
  let e := outerWeightMatrixEnvironmentTuple n r z
  let A := initializationOuterWeightMatrix n r z
  let projected : Fin n → Fin r → ℝ := fun k ↦
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A k)
  let ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := (e, projected)
  frozenChordJetUniformC1GoodSourceEvent (M := M)
    (fixedParametersOfUniformFixedBlock (r := r)
      (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) hn hfrequency
    e projected target.eval target.continuous_eval K ∩
  (frozenChordGridNodeBadUnion N (fun q ↦
    {x | ‖chordNodeSampledNormalVector n r M ep target.eval q.1 q.2
      (chordNodeFlatMatrix n r x)‖ ^ 2 ≤ energyFloor / 100}))ᶜ

/-- Avoiding the concrete small-ball grid, together with chart control and
the scaled-factorial shared event, gives a uniform literal actual-score margin. -/
theorem norm_actualCompactifiedChordScore_uniformLower_on_flatGoodSourceEvent
    {n r M N : ℕ} (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L K chartBound margin : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hK : 0 < K) (hL : 1 ≤ L)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfloor : 0 ≤ energyFloor)
    (hthreshold : 9 * Real.sqrt (6 * K) ≤ chartBound)
    (hmesh : chartBound * (4 / N) ≤
      Real.sqrt (energyFloor / 100) - margin)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L)
    (hx : outerWeightMatrixEuclideanCoordinates n r
      (initializationOuterWeightMatrix n r z) ∈
        frozenChordJetActualScoreFlatGoodSourceEvent (M := M) z hn
          (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
            hn.ne' target z hz.1).1 target K energyFloor N) :
    ∀ p : CompactifiedChordEndpoint,
      margin - Real.sqrt (r : ℝ) *
          initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H (B + target.coefficientSum) 1 ≤
        ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2‖ := by
  let e := outerWeightMatrixEnvironmentTuple n r z
  let actualA := initializationOuterWeightMatrix n r z
  let projected : Fin n → Fin r → ℝ := fun k ↦
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (actualA k)
  let ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) := (e, projected)
  let x := outerWeightMatrixEuclideanCoordinates n r actualA
  have hfrequency :=
    (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
      hn.ne' target z hz.1).1
  have hchart : x ∈ frozenChordJetUniformC1GoodSourceEvent (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) hn hfrequency
      e projected target.eval target.continuous_eval K := hx.1
  have hgrid : ∀ q ∈ compactifiedChordEndpointGrid N,
      Real.sqrt (energyFloor / 100) ≤
        ‖(WithLp.toLp 2 (fun i : Fin r ↦
          frozenChordSampledNormalJet (M := M)
            (fixedParametersOfUniformFixedBlock (r := r)
              (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
            e projected target.eval x i 0 q) : EuclideanSpace ℝ (Fin r))‖ := by
    intro q hq
    have hnot : ¬ ‖chordNodeSampledNormalVector n r M ep target.eval q.1 q.2
        (chordNodeFlatMatrix n r x)‖ ^ 2 ≤ energyFloor / 100 := by
      intro hbad
      exact hx.2 ⟨q, hq, hbad⟩
    have hmatrix : chordNodeFlatMatrix n r x = actualA := by
      funext k i
      rfl
    rw [hmatrix] at hnot
    have hnorm : chordNodeSampledNormalVector n r M ep target.eval q.1 q.2 actualA =
        (WithLp.toLp 2 (fun i : Fin r ↦
          frozenChordSampledNormalJet (M := M)
            (fixedParametersOfUniformFixedBlock (r := r)
              (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
            e projected target.eval x i 0 q) : EuclideanSpace ℝ (Fin r)) := rfl
    rw [hnorm] at hnot
    have hsq := Real.sq_sqrt (div_nonneg hfloor (by norm_num : (0 : ℝ) ≤ 100))
    nlinarith [Real.sqrt_nonneg (energyFloor / 100),
      norm_nonneg (WithLp.toLp 2 (fun i : Fin r ↦
        frozenChordSampledNormalJet (M := M)
          (fixedParametersOfUniformFixedBlock (r := r)
            (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e))
          e projected target.eval x i 0 q) : EuclideanSpace ℝ (Fin r))]
  have hscaled : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent
      n r B A W H L := hz.1.2.2.2.2
  exact norm_actualCompactifiedChordScore_uniformLower_of_sampledNormalGrid
    B A W H target z hn hN hK hL hcenter hB hA hW hH hfrequency
    hchart hthreshold hgrid hmesh hscaled

end

end MMNNTrain
