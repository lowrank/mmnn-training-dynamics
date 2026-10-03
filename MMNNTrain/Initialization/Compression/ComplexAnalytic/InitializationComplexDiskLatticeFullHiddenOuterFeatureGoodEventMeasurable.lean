import MMNNTrain.Initialization.ProbabilityBounds.InitializationHalfProbabilityStrictComplementFiberMarkovTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure

/-!
Measurability closure for the complex disk-lattice full-hidden outer-feature
event.  The probability ledgers in the preceding modules are real-valued; the
two public results here supply the measurable-set interface needed to pass to
the corresponding ENNReal complement charges.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem measurableSet_hiddenBiasAbsTailEvent
    (n r : ℕ) (i : Fin r) (b : ℝ) :
    MeasurableSet (hiddenBiasAbsTailEvent n r i b) := by
  rw [hiddenBiasAbsTailEvent]
  change MeasurableSet ((fun z : InitializationCoordinate n r → ℝ ↦
    ‖z (.hiddenBias i)‖) ⁻¹' Set.Ici b)
  exact measurableSet_Ici.preimage (measurable_pi_apply _).norm

private theorem measurableSet_allHiddenBiasAbsTailEvent
    (n r : ℕ) (b : ℝ) :
    MeasurableSet (allHiddenBiasAbsTailEvent n r b) := by
  rw [allHiddenBiasAbsTailEvent]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_hiddenBiasAbsTailEvent n r i b

private theorem measurableSet_hiddenWeightRowEnergyTailEvent
    (n r : ℕ) (i : Fin r) (energyBound : ℝ) :
    MeasurableSet (hiddenWeightRowEnergyTailEvent n r i energyBound) := by
  rw [hiddenWeightRowEnergyTailEvent]
  apply measurableSet_le measurable_const
  apply Finset.measurable_sum
  intro j _
  exact (measurable_pi_apply _).pow_const 2

private theorem measurableSet_allHiddenWeightRowEnergyTailEvent
    (n r : ℕ) (energyBound : ℝ) :
    MeasurableSet (allHiddenWeightRowEnergyTailEvent n r energyBound) := by
  rw [allHiddenWeightRowEnergyTailEvent]
  exact MeasurableSet.iUnion fun i ↦
    measurableSet_hiddenWeightRowEnergyTailEvent n r i energyBound

private theorem measurable_initializationCenteredComplexHiddenCoordinate_decode
    (n r : ℕ) (i : Fin r) (ζ : ℂ) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ζ z) := by
  have hrow : Measurable (initializationHiddenWeightRowVector n r i) := by
    unfold initializationHiddenWeightRowVector
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply _
  rw [show (fun z : InitializationCoordinate n r → ℝ ↦
      initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ζ z) =
      (fun z ↦ uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ
        (initializationUniformFixedBlock n r z)
        (initializationHiddenWeightRowVector n r i z)) by
      funext z
      rw [initializationCenteredComplexHiddenCoordinate_eq_sum]
      rfl]
  exact (measurable_uniformFixedBlockCenteredComplexHiddenCoordinate n r i ζ).comp
    ((measurable_initializationUniformFixedBlock n r).prodMk hrow)

private theorem measurableSet_initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent
    (n r : ℕ) (sites : Finset ℂ) (nodeBound : ℝ) :
    MeasurableSet
      (initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent n r sites nodeBound) := by
  rw [initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent]
  apply MeasurableSet.biUnion (Finset.countable_toSet sites)
  intro ζ hζ
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_le measurable_const
    (measurable_initializationCenteredComplexHiddenCoordinate_decode n r i ζ).norm

private theorem measurableSet_initializationComplexHiddenFiniteSiteEnergyMeshBadEvent
    (n r : ℕ) (sites : Finset ℂ) (nodeBound energyBound : ℝ) :
    MeasurableSet (initializationComplexHiddenFiniteSiteEnergyMeshBadEvent
      n r sites nodeBound energyBound) := by
  rw [initializationComplexHiddenFiniteSiteEnergyMeshBadEvent]
  exact
    (measurableSet_initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent
      n r sites nodeBound).union
      (measurableSet_allHiddenWeightRowEnergyTailEvent n r energyBound)

private theorem measurableSet_initializationComplexDiskLatticeEnergyMeshBadEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound : ℝ) :
    MeasurableSet
      (initializationComplexDiskLatticeEnergyMeshBadEvent n r R N nodeBound energyBound) := by
  rw [initializationComplexDiskLatticeEnergyMeshBadEvent]
  exact measurableSet_initializationComplexHiddenFiniteSiteEnergyMeshBadEvent
    n r (complexDiskLatticeMesh R N) nodeBound energyBound

private theorem measurableSet_initializationComplexDiskLatticeEnergyGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound : ℝ) :
    MeasurableSet
      (initializationComplexDiskLatticeEnergyGoodEvent n r R N nodeBound energyBound) := by
  rw [initializationComplexDiskLatticeEnergyGoodEvent]
  exact
    ((measurableSet_uniformFixedBlockInnerFrequencyUnitEvent n).preimage
      (measurable_initializationUniformFixedBlock n r)).inter
      (measurableSet_initializationComplexDiskLatticeEnergyMeshBadEvent
        n r R N nodeBound energyBound).compl

private theorem measurableSet_initializationComplexDiskLatticeFullHiddenGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound : ℝ) :
    MeasurableSet
      (initializationComplexDiskLatticeFullHiddenGoodEvent
        n r R N nodeBound energyBound biasBound) := by
  rw [initializationComplexDiskLatticeFullHiddenGoodEvent]
  exact
    (measurableSet_initializationComplexDiskLatticeEnergyGoodEvent
      n r R N nodeBound energyBound).inter
      (measurableSet_allHiddenBiasAbsTailEvent n r biasBound).compl

/-- Public measurability interface for the calibrated full-hidden disk event. -/
theorem measurableSet_initializationComplexDiskLatticeFullHiddenGoodEvent_public
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound : ℝ) :
    MeasurableSet
      (initializationComplexDiskLatticeFullHiddenGoodEvent
        n r R N nodeBound energyBound biasBound) :=
  measurableSet_initializationComplexDiskLatticeFullHiddenGoodEvent
    n r R N nodeBound energyBound biasBound

private theorem measurable_complexHiddenCoordinate_decode
    (n r : ℕ) (i : Fin r) (ζ : ℂ) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      complexHiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i ζ) := by
  change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
    (z (.hiddenBias i) : ℂ) + ∑ j, (z (.hiddenWeight i j) : ℂ) *
      Complex.sin ((z (.innerFrequency j) : ℂ) * ζ + (z (.innerPhase j) : ℂ)))
  refine (Complex.measurable_ofReal.comp (measurable_pi_apply _)).add ?_
  apply Finset.measurable_sum
  intro j _
  refine (Complex.measurable_ofReal.comp (measurable_pi_apply _)).mul ?_
  exact Complex.measurable_sin.comp
    ((Complex.measurable_ofReal.comp (measurable_pi_apply _)).mul measurable_const |>.add
      (Complex.measurable_ofReal.comp (measurable_pi_apply _)))

private theorem measurable_initializationOuterWeightRowComplexHiddenCoordinateNorm
    (n r : ℕ) (k : Fin n) (ζ : ℂ) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      ∑ i, (z (.outerWeight k i) : ℂ) *
        complexHiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i ζ) := by
  apply Finset.measurable_sum
  intro i _
  exact (Complex.measurable_ofReal.comp (measurable_pi_apply _)).mul
    (measurable_complexHiddenCoordinate_decode n r i ζ)

private theorem measurableSet_initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
    (n r : ℕ) (k : Fin n) (ζ : ℂ) (ε : ℝ) :
    MeasurableSet
      (initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent n r k ζ ε) := by
  rw [initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent]
  exact measurableSet_le measurable_const
    (measurable_initializationOuterWeightRowComplexHiddenCoordinateNorm n r k ζ).norm

private theorem measurableSet_initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound : ℝ)
    (k : Fin n) (ε : ℝ) :
    MeasurableSet
      (initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
        n r R N nodeBound energyBound biasBound k ε) := by
  rw [initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent]
  apply MeasurableSet.biUnion (Finset.countable_toSet (complexDiskLatticeMesh R N))
  intro ζ hζ
  exact
    (measurableSet_initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound).inter
      (measurableSet_initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
        n r k ζ ε)

private theorem measurableSet_initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε : ℝ) :
    MeasurableSet
      (initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
        n r R N nodeBound energyBound biasBound ε) := by
  rw [initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent]
  exact MeasurableSet.iUnion fun k ↦
    measurableSet_initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
      n r R N nodeBound energyBound biasBound k ε

private theorem measurableSet_initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ) :
    MeasurableSet
      (initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
        n r R N nodeBound energyBound biasBound ε W) := by
  rw [initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent]
  exact
    ((measurableSet_initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound).inter
      (measurableSet_initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
        n r R N nodeBound energyBound biasBound ε).compl).inter
      (measurableSet_outerWeightMatrixAbsTailEvent n r W).compl

/-- The full hidden outer-feature disk event is measurable. -/
theorem measurableSet_initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ) :
    MeasurableSet
      (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
        n r R N nodeBound energyBound biasBound ε W) := by
  rw [initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent]
  exact
    (measurableSet_initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
      n r R N nodeBound energyBound biasBound ε W).inter
      (measurableSet_allUniformFixedBlockEvent n r)

/-- The radius-seven tail-calibrated specialization is measurable. -/
theorem measurableSet_initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent
    (n r N : ℕ) (δ : ℝ) :
    MeasurableSet
      (initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent n r N δ) := by
  simpa only [initializationComplexDiskLatticeFullHiddenOuterFeatureTailCalibratedEvent] using
    measurableSet_initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent n r 7 N
      (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
      (complexDiskLatticeEnergyThreshold n r (δ / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOutputTailThreshold n N
        (initializationComplexDiskLatticeFullHiddenEnvelope n 7 N
          (complexDiskLatticeNodeThreshold r 7 N (δ / 2))
          (complexDiskLatticeEnergyThreshold n r (δ / 2))
          (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δ)) δ)
      (initializationComplexDiskLatticeFullHiddenOuterFeatureOuterWeightTailThreshold n r δ)

end

end MMNNTrain
