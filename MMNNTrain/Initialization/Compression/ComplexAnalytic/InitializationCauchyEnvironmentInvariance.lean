import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10CauchyEnvelope

/-!
Non-amplitude invariance of the radius-seven Cauchy good event.

The Cauchy certificate depends only on fixed coordinates, hidden biases and
weights, output bias, and outer weights.  This file transports its membership
across samples that differ only in the output-amplitude block, which is the
missing link between the raw probability ledger and the conditional
non-amplitude environment.
-/

namespace MMNNTrain

open Set

noncomputable section

private theorem coordinate_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z')
    (c : InitializationCoordinate n r) (hc : ∀ k : Fin n, c ≠ .outputAmplitude k) :
    z c = z' c :=
  h c hc

private theorem hiddenWeight_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (i : Fin r) (j : Fin n) :
    z (.hiddenWeight i j) = z' (.hiddenWeight i j) :=
  coordinate_eq_of_agreeOnNonAmplitudeCoordinates h _ (by intro k; simp)

private theorem hiddenBias_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (i : Fin r) :
    z (.hiddenBias i) = z' (.hiddenBias i) :=
  coordinate_eq_of_agreeOnNonAmplitudeCoordinates h _ (by intro k; simp)

private theorem outerWeight_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (k : Fin n) (i : Fin r) :
    z (.outerWeight k i) = z' (.outerWeight k i) :=
  coordinate_eq_of_agreeOnNonAmplitudeCoordinates h _ (by intro l; simp)

private theorem innerFrequency_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (j : Fin n) :
    z (.innerFrequency j) = z' (.innerFrequency j) :=
  coordinate_eq_of_agreeOnNonAmplitudeCoordinates h _ (by intro k; simp)

private theorem innerPhase_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (j : Fin n) :
    z (.innerPhase j) = z' (.innerPhase j) :=
  coordinate_eq_of_agreeOnNonAmplitudeCoordinates h _ (by intro k; simp)

private theorem outerBias_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (k : Fin n) :
    z (.outerBias k) = z' (.outerBias k) :=
  coordinate_eq_of_agreeOnNonAmplitudeCoordinates h _ (by intro l; simp)

/-- The compact uniformly initialized fixed block is unchanged after an
output-amplitude-only modification. -/
theorem initializationUniformFixedBlock_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') :
    initializationUniformFixedBlock n r z = initializationUniformFixedBlock n r z' := by
  apply Prod.ext
  · funext j
    exact innerFrequency_eq_of_agreeOnNonAmplitudeCoordinates h j
  apply Prod.ext
  · funext j
    exact innerPhase_eq_of_agreeOnNonAmplitudeCoordinates h j
  · funext k
    exact outerBias_eq_of_agreeOnNonAmplitudeCoordinates h k

/-- The centered complex hidden coordinate is insensitive to the complete
output-amplitude block. -/
theorem initializationCenteredComplexHiddenCoordinate_decode_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (i : Fin r) (ζ : ℂ) :
    initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ζ z =
      initializationCenteredComplexHiddenCoordinate (decodeInitialization z').1 i ζ z' := by
  have hfixed : (decodeInitialization z).1 = (decodeInitialization z').1 :=
    decodeInitialization_fixed_eq_of_agreeOnNonAmplitudeCoordinates z z' h
  rw [initializationCenteredComplexHiddenCoordinate_eq_sum,
    initializationCenteredComplexHiddenCoordinate_eq_sum, hfixed]
  apply Finset.sum_congr rfl
  intro j _
  rw [hiddenWeight_eq_of_agreeOnNonAmplitudeCoordinates h i j]

private theorem mem_initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent_of_agree
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (sites : Finset ℂ) (ε : ℝ)
    (hz : z ∈ initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent n r sites ε) :
    z' ∈ initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent n r sites ε := by
  rcases (mem_initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent_iff
    sites ε z).mp hz with ⟨ζ, hζ, i, htail⟩
  refine (mem_initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent_iff
    sites ε z').mpr ⟨ζ, hζ, i, ?_⟩
  simpa only [initializationCenteredComplexHiddenCoordinate_decode_eq_of_agreeOnNonAmplitudeCoordinates
    h i ζ] using htail

private theorem mem_allHiddenWeightRowEnergyTailEvent_of_agree
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (energyBound : ℝ)
    (hz : z ∈ allHiddenWeightRowEnergyTailEvent n r energyBound) :
    z' ∈ allHiddenWeightRowEnergyTailEvent n r energyBound := by
  simp only [allHiddenWeightRowEnergyTailEvent, Set.mem_iUnion] at hz ⊢
  rcases hz with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  change energyBound ≤ ∑ j, z' (.hiddenWeight i j) ^ 2
  change energyBound ≤ ∑ j, z (.hiddenWeight i j) ^ 2 at hi
  simpa only [hiddenWeight_eq_of_agreeOnNonAmplitudeCoordinates h] using hi

private theorem mem_initializationComplexDiskLatticeEnergyMeshBadEvent_of_agree
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z')
    (R : ℝ) (N : ℕ) (nodeBound energyBound : ℝ)
    (hz : z ∈ initializationComplexDiskLatticeEnergyMeshBadEvent
      n r R N nodeBound energyBound) :
    z' ∈ initializationComplexDiskLatticeEnergyMeshBadEvent
      n r R N nodeBound energyBound := by
  change z ∈ initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent
      n r (complexDiskLatticeMesh R N) nodeBound ∪
      allHiddenWeightRowEnergyTailEvent n r energyBound at hz
  change z' ∈ initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent
      n r (complexDiskLatticeMesh R N) nodeBound ∪
      allHiddenWeightRowEnergyTailEvent n r energyBound
  rcases hz with hnode | henergy
  · exact Or.inl
      (mem_initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent_of_agree
        h _ _ hnode)
  · exact Or.inr (mem_allHiddenWeightRowEnergyTailEvent_of_agree h _ henergy)

private theorem mem_initializationComplexDiskLatticeEnergyGoodEvent_of_agree
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z')
    (R : ℝ) (N : ℕ) (nodeBound energyBound : ℝ)
    (hz : z ∈ initializationComplexDiskLatticeEnergyGoodEvent n r R N nodeBound energyBound) :
    z' ∈ initializationComplexDiskLatticeEnergyGoodEvent n r R N nodeBound energyBound := by
  have hrev : initializationAgreesOnNonAmplitudeCoordinates z' z :=
    fun c hc ↦ (h c hc).symm
  constructor
  · change initializationUniformFixedBlock n r z' ∈
      uniformFixedBlockInnerFrequencyUnitEvent n
    rw [← initializationUniformFixedBlock_eq_of_agreeOnNonAmplitudeCoordinates h]
    exact hz.1
  · intro hbad
    exact hz.2
      (mem_initializationComplexDiskLatticeEnergyMeshBadEvent_of_agree
        hrev R N nodeBound energyBound hbad)

private theorem mem_allHiddenBiasAbsTailEvent_of_agree
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (biasBound : ℝ)
    (hz : z ∈ allHiddenBiasAbsTailEvent n r biasBound) :
    z' ∈ allHiddenBiasAbsTailEvent n r biasBound := by
  rcases (mem_allHiddenBiasAbsTailEvent_iff n r biasBound z).mp hz with ⟨i, hi⟩
  refine (mem_allHiddenBiasAbsTailEvent_iff n r biasBound z').mpr ⟨i, ?_⟩
  simpa only [hiddenBias_eq_of_agreeOnNonAmplitudeCoordinates h i] using hi

private theorem mem_initializationComplexDiskLatticeFullHiddenGoodEvent_of_agree
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z')
    (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound : ℝ)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound) :
    z' ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound := by
  have hrev : initializationAgreesOnNonAmplitudeCoordinates z' z :=
    fun c hc ↦ (h c hc).symm
  constructor
  · exact mem_initializationComplexDiskLatticeEnergyGoodEvent_of_agree
      h R N nodeBound energyBound hz.1
  · intro hbias
    exact hz.2 (mem_allHiddenBiasAbsTailEvent_of_agree hrev biasBound hbias)

private theorem outerRowHiddenPairing_eq_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (k : Fin n) (ζ : ℂ) :
    ∑ i, (z (.outerWeight k i) : ℂ) *
        complexHiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i ζ =
      ∑ i, (z' (.outerWeight k i) : ℂ) *
        complexHiddenCoordinate (decodeInitialization z').1 (decodeInitialization z').2 i ζ := by
  have hfixed : (decodeInitialization z).1 = (decodeInitialization z').1 :=
    decodeInitialization_fixed_eq_of_agreeOnNonAmplitudeCoordinates z z' h
  have htrainable :=
    decodeInitialization_nonAmplitudeTrainable_eq_of_agreeOnNonAmplitudeCoordinates z z' h
  apply Finset.sum_congr rfl
  intro i _
  rw [outerWeight_eq_of_agreeOnNonAmplitudeCoordinates h k i, hfixed]
  unfold complexHiddenCoordinate
  simp only [htrainable.2.1, htrainable.2.2]

private theorem mem_initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent_of_agree
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z')
    (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε : ℝ)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
      n r R N nodeBound energyBound biasBound ε) :
    z' ∈ initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
      n r R N nodeBound energyBound biasBound ε := by
  rcases (mem_initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent_iff
    n r R N nodeBound energyBound biasBound ε z).mp hz with ⟨k, ζ, hζ, hgood, htail⟩
  refine (mem_initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent_iff
    n r R N nodeBound energyBound biasBound ε z').mpr ⟨k, ζ, hζ, ?_, ?_⟩
  · exact mem_initializationComplexDiskLatticeFullHiddenGoodEvent_of_agree
      h R N nodeBound energyBound biasBound hgood
  · simpa only [outerRowHiddenPairing_eq_of_agreeOnNonAmplitudeCoordinates h k ζ] using htail

private theorem mem_outerWeightMatrixAbsTailEvent_of_agree
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z') (W : ℝ)
    (hz : z ∈ outerWeightMatrixAbsTailEvent n r W) :
    z' ∈ outerWeightMatrixAbsTailEvent n r W := by
  rcases (mem_outerWeightMatrixAbsTailEvent_iff n r W z).mp hz with ⟨k, i, hi⟩
  refine (mem_outerWeightMatrixAbsTailEvent_iff n r W z').mpr ⟨k, i, ?_⟩
  simpa only [outerWeight_eq_of_agreeOnNonAmplitudeCoordinates h k i] using hi

private theorem mem_allUniformFixedBlockEvent_of_agree
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z')
    (hz : z ∈ allUniformFixedBlockEvent n r) : z' ∈ allUniformFixedBlockEvent n r := by
  change (∀ j : Fin n, z (.innerFrequency j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin n, z (.innerPhase j) ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∀ k : Fin n, z (.outerBias k) ∈ Set.Icc (-Real.pi) Real.pi at hz
  change (∀ j : Fin n, z' (.innerFrequency j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin n, z' (.innerPhase j) ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∀ k : Fin n, z' (.outerBias k) ∈ Set.Icc (-Real.pi) Real.pi
  simpa only [innerFrequency_eq_of_agreeOnNonAmplitudeCoordinates h,
    innerPhase_eq_of_agreeOnNonAmplitudeCoordinates h,
    outerBias_eq_of_agreeOnNonAmplitudeCoordinates h] using hz

/-- The complete raw Cauchy event is invariant under changing only output
amplitudes. -/
theorem mem_fullHiddenOuterFeatureGoodEvent_of_agreeOnNonAmplitudeCoordinates
    {n r : ℕ} {z z' : InitializationCoordinate n r → ℝ}
    (h : initializationAgreesOnNonAmplitudeCoordinates z z')
    (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r R N nodeBound energyBound biasBound ε W) :
    z' ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r R N nodeBound energyBound biasBound ε W := by
  have hrev : initializationAgreesOnNonAmplitudeCoordinates z' z :=
    fun c hc ↦ (h c hc).symm
  constructor
  · constructor
    · constructor
      · exact mem_initializationComplexDiskLatticeFullHiddenGoodEvent_of_agree
          h R N nodeBound energyBound biasBound hz.1.1.1
      · intro htail
        exact hz.1.1.2
          (mem_initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent_of_agree
            hrev R N nodeBound energyBound biasBound ε htail)
    · intro htail
      exact hz.1.2 (mem_outerWeightMatrixAbsTailEvent_of_agree hrev W htail)
  · exact mem_allUniformFixedBlockEvent_of_agree h hz.2

/-- A raw Cauchy-good sample induces a good conditional non-amplitude
environment through its canonical zero-amplitude lift. -/
theorem mem_initializationDirectTaylorH10CauchyEnvironmentEvent_of_rawGoodEvent
    {n r : ℕ} (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r 7 N nodeBound energyBound biasBound ε W) :
    nonAmplitudeEnvironmentTuple n r z ∈ initializationDirectTaylorH10CauchyEnvironmentEvent
      n r N nodeBound energyBound biasBound ε W := by
  unfold initializationDirectTaylorH10CauchyEnvironmentEvent
  apply mem_fullHiddenOuterFeatureGoodEvent_of_agreeOnNonAmplitudeCoordinates
    (z := z)
  · intro c hc
    exact (nonAmplitudeEnvironmentLift_agreesOnNonAmplitudeCoordinates
      (nonAmplitudeEnvironmentTuple n r z) z rfl c hc).symm
  · exact hz

end

end MMNNTrain
