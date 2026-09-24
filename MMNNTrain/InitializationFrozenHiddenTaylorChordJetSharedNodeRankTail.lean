import MMNNTrain.InitializationFrozenHiddenTaylorChordJetNodeRankTail

/-!
# Fixed-node rank tail on the shared initialization energy event

The shared event supplies the actual zeroth chord coefficient-energy floor.
Positive floor and normal-rank separation make the exact conditional
isotropic variance strictly positive, so the rank-dimensional node tail
applies without an additional variance certificate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- At every chord node, the shared initialization event gives the
rank-dimensional conditional normal-basis lower tail. -/
theorem measureReal_chordNode_normalBasis_energyFloor_le_on_sharedEvent
    {n r M : ℕ} (target : RealTrigPolynomial)
    {energyFloor amplitudeCap residualCap B A W H L : ℝ}
    (henergyFloor : 0 < energyFloor) (hrank : 2 * (M + 3) < r)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationCompactifiedActualScoreSharedEnergyBandEvent
      n r M target energyFloor amplitudeCap residualCap B A W H L)
    (p : CompactifiedChordEndpoint) :
    let ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) :=
      (outerWeightMatrixEnvironmentTuple n r z,
        (initializationOuterWeightMatrixEnvironmentHiddenTaylorProjectionPairFunctional
          n r M z).fst)
    (chordNodeNormalBasisKernel n r M ep target.eval p.1.1 p.1.2 ep).real
      {y | ∑ i, (y i) ^ 2 ≤ energyFloor / 100} ≤
        Real.exp (-(r : ℝ) / 32) := by
  intro ep
  let energy : ℝ := ∑ k, chordNodeCoefficient (M := M)
    ep.1 ep.2 target.eval p.1.1 p.1.2 k ^ 2
  have hfloor : energyFloor ≤ energy := by
    simpa only [energy, chordNodeCoefficient, ep] using
      frozenChordCoefficient_zero_energy_ge_on_sharedEvent target z hz p
  have henergyNonneg : 0 ≤ energy := by
    dsimp only [energy]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have henergyPos : 0 < energy := lt_of_lt_of_le henergyFloor hfloor
  have hr : 0 < r := by omega
  let variance : NNReal := outerWeightVariance r * ⟨energy, henergyNonneg⟩
  have houterPos : 0 < outerWeightVariance r := by
    rw [outerWeightVariance]
    positivity
  have hvariancePos : 0 < variance := by
    dsimp only [variance]
    exact mul_pos houterPos (by exact_mod_cast henergyPos)
  have hvariance : (variance : ℝ) = (outerWeightVariance r : ℝ) * energy := by
    rfl
  exact measureReal_chordNode_normalBasis_energyFloor_le n r M ep
    target.eval p.1.1 p.1.2 hrank variance hvariancePos
    (by simpa only [energy] using hvariance) energyFloor hfloor

#print axioms measureReal_chordNode_normalBasis_energyFloor_le_on_sharedEvent

end

end MMNNTrain
