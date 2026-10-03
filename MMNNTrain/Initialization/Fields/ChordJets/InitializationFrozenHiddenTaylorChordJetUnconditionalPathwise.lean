import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetActualFlatChartProjectionBridge
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetExposedChartConditionalTail

/-!
# Realized chart and grid event bridge

Avoiding the selected normal-matrix chart failure and the original outer-matrix
sampled-node failure gives the existing flat-source good event pointwise.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The exposed chart and original outer-matrix grid good outcomes give the
flat-source good event used by the deterministic score interpolation. -/
theorem mem_frozenChordJetActualScoreFlatGoodSourceEvent_of_selectedGood
    {n r M N : ℕ} (hn : 0 < n) (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L K : ℝ}
    (hR : 0 ≤ residualCap) (hcalibration : 10 * residualCap ^ 2 ≤ 3 * K)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L)
    (hchart : (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd ∉ frozenChordJetSelectedNormalMatrixChartBadEvent (M := M)
        hn (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)
        (mem_frozenChordJetExposedChartBudgetEvent_of_augmentedSharedEvent
          hn.ne' target hR hcalibration z hz).1 target K)
    (hgrid : ¬ ∃ q ∈ compactifiedChordEndpointGrid N,
      ‖chordNodeSampledNormalVector n r M
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) target.eval q.1 q.2
        (initializationOuterWeightMatrix n r z)‖ ^ 2 ≤ energyFloor / 100) :
    outerWeightMatrixEuclideanCoordinates n r
      (initializationOuterWeightMatrix n r z) ∈
        frozenChordJetActualScoreFlatGoodSourceEvent (M := M) z hn
          (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
            hn.ne' target z hz.1).1 target K energyFloor N := by
  let e := outerWeightMatrixEnvironmentTuple n r z
  let A := initializationOuterWeightMatrix n r z
  let projected : Fin n → Fin r → ℝ := fun k ↦
    (outerWeightMatrixEnvironmentHiddenTaylorProjectionMatrix n r M e).mulVec (A k)
  let ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) :=
    (e, projected)
  let x := outerWeightMatrixEuclideanCoordinates n r A
  have hfrequency :=
    (initializationCompactifiedActualScoreSharedEnergyBandEvent_chart_caps
      hn.ne' target z hz.1).1
  change x ∈ frozenChordJetUniformC1GoodSourceEvent (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) hn hfrequency
      e projected target.eval target.continuous_eval K ∩
    (frozenChordGridNodeBadUnion N (fun q ↦
      {y | ‖chordNodeSampledNormalVector n r M ep target.eval q.1 q.2
        (chordNodeFlatMatrix n r y)‖ ^ 2 ≤ energyFloor / 100}))ᶜ
  constructor
  · change ‖frozenChordJetChartSynthesis (M := M)
      (fixedParametersOfUniformFixedBlock (r := r)
        (uniformFixedBlockFromOuterWeightMatrixEnvironment n r e)) hn hfrequency
      e projected target.eval target.continuous_eval
        (chordJetNormalSourceProjection n r M e x)‖ ^ 2 < 6 * K
    have hproj : projected =
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst := by
      funext k i
      rfl
    rw [hproj]
    rw [chordJetNormalSourceProjection_actualOuter_eq_selectedNormalMatrix]
    exact lt_of_not_ge hchart
  · intro hbad
    rcases hbad with ⟨q, hq, hqbad⟩
    apply hgrid
    refine ⟨q, hq, ?_⟩
    change ‖chordNodeSampledNormalVector n r M ep target.eval q.1 q.2
      (chordNodeFlatMatrix n r x)‖ ^ 2 ≤ energyFloor / 100 at hqbad
    have hmatrix : chordNodeFlatMatrix n r x = A := by
      funext k i
      rfl
    rw [hmatrix] at hqbad
    have hproj : projected =
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst := by
      funext k i
      rfl
    dsimp only [ep] at hqbad
    rw [hproj] at hqbad
    exact hqbad

/-- The same realized good outcomes imply a uniform lower bound for the
literal actual compactified chord score. -/
theorem norm_actualCompactifiedChordScore_uniformLower_of_selectedGood
    {n r M N : ℕ} (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L K chartBound margin : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hK : 0 < K) (hL : 1 ≤ L)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfloor : 0 ≤ energyFloor) (hR : 0 ≤ residualCap)
    (hcalibration : 10 * residualCap ^ 2 ≤ 3 * K)
    (hthreshold : 9 * Real.sqrt (6 * K) ≤ chartBound)
    (hmesh : chartBound * (4 / N) ≤ Real.sqrt (energyFloor / 100) - margin)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationFrozenChordJetSharedTotalAmplitudeEnergyEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L)
    (hchart : (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
        n r M z).snd ∉ frozenChordJetSelectedNormalMatrixChartBadEvent (M := M)
        hn (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst)
        (mem_frozenChordJetExposedChartBudgetEvent_of_augmentedSharedEvent
          hn.ne' target hR hcalibration z hz).1 target K)
    (hgrid : ¬ ∃ q ∈ compactifiedChordEndpointGrid N,
      ‖chordNodeSampledNormalVector n r M
        (outerWeightMatrixEnvironmentTuple n r z,
          (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
            n r M z).fst) target.eval q.1 q.2
        (initializationOuterWeightMatrix n r z)‖ ^ 2 ≤ energyFloor / 100) :
    ∀ p : CompactifiedChordEndpoint,
      margin - Real.sqrt (r : ℝ) *
          initializationFullEntryScaledFactorialCauchyHiddenTaylorScoreComparisonEnvelope
            n r M A L W H (B + target.coefficientSum) 1 ≤
        ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2‖ := by
  exact norm_actualCompactifiedChordScore_uniformLower_on_flatGoodSourceEvent
    target hn hN hK hL hcenter hB hA hW hH hfloor hthreshold hmesh z hz
      (mem_frozenChordJetActualScoreFlatGoodSourceEvent_of_selectedGood
        hn target hR hcalibration z hz hchart hgrid)

#print axioms mem_frozenChordJetActualScoreFlatGoodSourceEvent_of_selectedGood
#print axioms norm_actualCompactifiedChordScore_uniformLower_of_selectedGood

end

end MMNNTrain
