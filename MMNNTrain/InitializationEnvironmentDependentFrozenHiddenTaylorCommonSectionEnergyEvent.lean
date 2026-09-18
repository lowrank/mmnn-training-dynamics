import MMNNTrain.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionNormalGram

/-!
Measurable scalar-energy events for replicated source sections.

The normal-volume atlas uses an arbitrary measurable conditioning event.  This
module supplies the literal Borel event on which the common coefficient energy
lies in a prescribed interval, so a future conditional amplitude tail can be
inserted without any hidden measurability step.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The scalar common coefficient energy is measurable in the exposed
outer-weight environment and hidden-Taylor phase. -/
theorem measurable_initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2)) :
    Measurable (fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target v ep) := by
  unfold initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
  apply Finset.measurable_sum
  intro k _
  exact (measurable_outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient
    n r M 5 v htarget hvmeas 0 k).pow 2

/-- The Borel event on which the replicated-section coefficient energy lies
between a lower and an upper scalar threshold. -/
def initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (energyFloor energyCeiling : ℝ) :
    Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  {ep | energyFloor ≤
      initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target v ep ∧
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target v ep ≤
      energyCeiling}

/-- Every literal common-energy band is measurable. -/
theorem measurableSet_initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (energyFloor energyCeiling : ℝ) :
    MeasurableSet
      (initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
        n r M target v energyFloor energyCeiling) := by
  change MeasurableSet ((fun ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ) ↦
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy n r M target v ep) ⁻¹'
      Icc energyFloor energyCeiling)
  exact measurableSet_Icc.preimage
    (measurable_initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
      n r M v htarget hvmeas)

/-- Membership in the common-energy band supplies its lower floor. -/
theorem commonSectionEnergyFloor_of_mem_energyBand
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (energyFloor energyCeiling : ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hep : ep ∈ initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
      n r M target v energyFloor energyCeiling) :
    energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
      n r M target v ep := by
  exact hep.1

/-- Membership in the common-energy band supplies its upper ceiling. -/
theorem commonSectionEnergyCeiling_of_mem_energyBand
    (n r M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (energyFloor energyCeiling : ℝ)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hep : ep ∈ initializationEnvironmentDependentFrozenCommonSectionEnergyBandEvent
      n r M target v energyFloor energyCeiling) :
    initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
      n r M target v ep ≤ energyCeiling := by
  exact hep.2

end

end MMNNTrain
