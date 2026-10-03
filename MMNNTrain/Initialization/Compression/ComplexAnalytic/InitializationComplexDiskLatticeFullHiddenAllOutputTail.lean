import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterRowFiniteUnionTail

/-!
Finite simultaneous disk-lattice control over all initialized output rows.

The event remains a finite union of fixed lattice-node tails.  It does not
give a continuum disk estimate, an outer sine/field bound, or an adaptive
statement.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The literal finite output-row/lattice-node event.  Each row event already
contains the full-hidden disk-lattice good event. -/
def initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound : ℝ)
    (ε : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  ⋃ k : Fin n,
    initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
      n r R N nodeBound energyBound biasBound k ε

/-- Membership in the full-output finite event has literal output-row and
disk-lattice-node witnesses. -/
theorem mem_initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent_iff
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound : ℝ)
    (ε : ℝ) (z : InitializationCoordinate n r → ℝ) :
    z ∈ initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
      n r R N nodeBound energyBound biasBound ε ↔
      ∃ k : Fin n, ∃ ζ ∈ complexDiskLatticeMesh R N,
        z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound ∧
        ε ≤ ‖∑ i, (z (.outerWeight k i) : ℂ) *
          complexHiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i ζ‖ := by
  constructor
  · intro hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    obtain ⟨ζ, hζ, hgood, htail⟩ :=
      mem_initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent_iff
        n r R N nodeBound energyBound biasBound k ε z |>.mp hk
    exact ⟨k, ζ, hζ, hgood, htail⟩
  · rintro ⟨k, ζ, hζ, hgood, htail⟩
    apply Set.mem_iUnion.mpr
    refine ⟨k, ?_⟩
    exact
      mem_initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent_iff
        n r R N nodeBound energyBound biasBound k ε z |>.mpr
          ⟨ζ, hζ, hgood, htail⟩

/-- The all-output finite lattice event costs `n` times the mesh cardinality
times the common one-row, one-node full-hidden tail cap. -/
theorem initialization_complexDiskLatticeFullHiddenAllOutputNormTail_measure_le
    (n r : ℕ) (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (hr : r ≠ 0) (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (hbiasBound : 0 ≤ biasBound) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
        n r R N nodeBound energyBound biasBound ε) ≤
      (n : ENNReal) * ((complexDiskLatticeMesh R N).card : ENNReal) *
        ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
          (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
            n R N nodeBound energyBound biasBound) ^ 2 / 3)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let q : ENNReal := ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
    (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
      n R N nodeBound energyBound biasBound) ^ 2 / 3))) )
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
          n r R N nodeBound energyBound biasBound ε) =
        μ (⋃ k : Fin n,
          initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
            n r R N nodeBound energyBound biasBound k ε) := by rfl
    _ ≤ ∑ k : Fin n, μ
        (initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
          n r R N nodeBound energyBound biasBound k ε) :=
      measure_iUnion_fintype_le μ (fun k : Fin n =>
        initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
          n r R N nodeBound energyBound biasBound k ε)
    _ ≤ ∑ _k : Fin n,
        ((complexDiskLatticeMesh R N).card : ENNReal) * q := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [μ, q] using
        initialization_complexDiskLatticeFullHiddenOuterWeightRowNormTail_measure_le_card
          n r R nodeBound energyBound biasBound N k hr hR hN hnodeBound
          hbiasBound hε
    _ = (n : ENNReal) * ((complexDiskLatticeMesh R N).card : ENNReal) * q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]
    _ = (n : ENNReal) * ((complexDiskLatticeMesh R N).card : ENNReal) *
        ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
          (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
            n R N nodeBound energyBound biasBound) ^ 2 / 3)))) := by rfl

/-- The exact full-hidden disk/bias ledger minus the finite all-output tail
gives a real lower bound for avoiding that finite event. -/
theorem initialization_complexDiskLatticeFullHiddenGoodEvent_inter_allOutputNormTail_compl_measureReal_lower
    (n r : ℕ) (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (hn : n ≠ 0) (hr : r ≠ 0)
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    {ε : ℝ} (hε : 0 ≤ ε) :
    1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal -
        2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
          (2 * (trainableVariance n : ℝ))) -
        (n : ℝ) * (complexDiskLatticeMesh R N).card *
          (4 * Real.exp (-(ε / 2) ^ 2 /
            (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
              n R N nodeBound energyBound biasBound) ^ 2 / 3)))) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound ∩
          (initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
            n r R N nodeBound energyBound biasBound ε)ᶜ) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let good := initializationComplexDiskLatticeFullHiddenGoodEvent
    n r R N nodeBound energyBound biasBound
  let tail := initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
    n r R N nodeBound energyBound biasBound ε
  let c : ℝ := 4 * Real.exp (-(ε / 2) ^ 2 /
    (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
      n R N nodeBound energyBound biasBound) ^ 2 / 3)))
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  letI : IsProbabilityMeasure μ := hμprob
  have hgood : 1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal -
        2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
          (2 * (trainableVariance n : ℝ))) ≤ μ.real good := by
    simpa only [μ, good] using
      initialization_complexDiskLattice_fullHiddenGoodEvent_measureReal_lower
        n r R N hn hnodeBound henergyBound hbiasBound
  have htailENN : μ tail ≤ (n : ENNReal) *
      ((complexDiskLatticeMesh R N).card : ENNReal) * ENNReal.ofReal c := by
    simpa only [μ, tail, c] using
      initialization_complexDiskLatticeFullHiddenAllOutputNormTail_measure_le
        n r R nodeBound energyBound biasBound N hr hR hN hnodeBound
        hbiasBound hε
  have htail : μ.real tail ≤
      (n : ℝ) * (complexDiskLatticeMesh R N).card * c := by
    change (μ tail).toReal ≤
      (n : ℝ) * (complexDiskLatticeMesh R N).card * c
    calc
      (μ tail).toReal ≤ ((n : ENNReal) *
          ((complexDiskLatticeMesh R N).card : ENNReal) * ENNReal.ofReal c).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
            ENNReal.ofReal_ne_top) htailENN
      _ = (n : ℝ) * (complexDiskLatticeMesh R N).card * c := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)]
        simp
  simpa only [μ, good, tail, c, sub_sub] using
    (measureReal_inter_compl_lower_of_measure_le μ good tail hgood htail)

end

end MMNNTrain
