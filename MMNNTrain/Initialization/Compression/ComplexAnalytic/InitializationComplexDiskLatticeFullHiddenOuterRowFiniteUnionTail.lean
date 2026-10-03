import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterRowTail

/-!
Finite complex-disk-lattice control for one initialized outer-weight row.

Only the literal finite-node union is considered here.  This does not extend
the bound from the lattice to the full disk and makes no outer-field or
adaptive assertion.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The finite disk-lattice event on which the fixed initialized outer row
has a large pairing with the actual hidden-coordinate vector at at least one
lattice node. -/
def initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound : ℝ)
    (k : Fin n) (ε : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  ⋃ ζ ∈ complexDiskLatticeMesh R N,
    initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound ∩
    initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
      n r k ζ ε

/-- Membership in the finite outer-row event has a literal disk-lattice node
witness, together with the full-hidden event and the corresponding row tail. -/
theorem mem_initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent_iff
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound : ℝ)
    (k : Fin n) (ε : ℝ) (z : InitializationCoordinate n r → ℝ) :
    z ∈ initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
      n r R N nodeBound energyBound biasBound k ε ↔
      ∃ ζ ∈ complexDiskLatticeMesh R N,
        z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound ∧
        ε ≤ ‖∑ i, (z (.outerWeight k i) : ℂ) *
          complexHiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i ζ‖ := by
  simp only [initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent,
    mem_iUnion, mem_inter_iff,
    initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent,
    mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, hζ, hgood, htail⟩
    exact ⟨ζ, hζ, hgood, htail⟩
  · rintro ⟨ζ, hζ, hgood, htail⟩
    exact ⟨ζ, hζ, hgood, htail⟩

/-- The literal finite disk-lattice union for one fixed outer row costs the
sum of its full-hidden fixed-node norm-tail caps. -/
theorem initialization_complexDiskLatticeFullHiddenOuterWeightRowNormTail_measure_le_sum
    (n r : ℕ) (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (k : Fin n) (hr : r ≠ 0)
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (hbiasBound : 0 ≤ biasBound) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
        n r R N nodeBound energyBound biasBound k ε) ≤
      ∑ _ζ ∈ complexDiskLatticeMesh R N,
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
        (initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
          n r R N nodeBound energyBound biasBound k ε) =
        μ (⋃ ζ ∈ complexDiskLatticeMesh R N,
          initializationComplexDiskLatticeFullHiddenGoodEvent
            n r R N nodeBound energyBound biasBound ∩
          initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
            n r k ζ ε) := by rfl
    _ ≤ ∑ ζ ∈ complexDiskLatticeMesh R N, μ
        (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound ∩
          initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
            n r k ζ ε) :=
      measure_biUnion_finset_le (complexDiskLatticeMesh R N) (fun ζ =>
        initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound ∩
        initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
          n r k ζ ε)
    _ ≤ ∑ _ζ ∈ complexDiskLatticeMesh R N, q := by
      apply Finset.sum_le_sum
      intro ζ hζ
      simpa only [μ, q] using
        initialization_complexDiskLatticeFullHiddenGoodEvent_outerWeightRowComplexHiddenCoordinate_norm_tail_measure_le
          n r R nodeBound energyBound biasBound N k ζ hr hR hN hnodeBound
          hbiasBound (norm_le_of_mem_complexDiskLatticeMesh hζ) hε
    _ = ∑ _ζ ∈ complexDiskLatticeMesh R N,
        ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
          (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
            n R N nodeBound energyBound biasBound) ^ 2 / 3)))) := by rfl

/-- The preceding finite-node ledger can equivalently be written as the mesh
cardinality times its common fixed-node cap. -/
theorem initialization_complexDiskLatticeFullHiddenOuterWeightRowNormTail_measure_le_card
    (n r : ℕ) (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (k : Fin n) (hr : r ≠ 0)
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (hbiasBound : 0 ≤ biasBound) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
        n r R N nodeBound energyBound biasBound k ε) ≤
      ((complexDiskLatticeMesh R N).card : ENNReal) *
        ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
          (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
            n R N nodeBound energyBound biasBound) ^ 2 / 3)))) := by
  let q : ENNReal := ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
    (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
      n R N nodeBound energyBound biasBound) ^ 2 / 3))) )
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
          n r R N nodeBound energyBound biasBound k ε) ≤
        ∑ _ζ ∈ complexDiskLatticeMesh R N, q := by
      simpa only [q] using
        initialization_complexDiskLatticeFullHiddenOuterWeightRowNormTail_measure_le_sum
          n r R nodeBound energyBound biasBound N k hr hR hN hnodeBound
          hbiasBound hε
    _ = ((complexDiskLatticeMesh R N).card : ENNReal) * q := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = ((complexDiskLatticeMesh R N).card : ENNReal) *
        ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
          (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
            n R N nodeBound energyBound biasBound) ^ 2 / 3)))) := by rfl

/-- The full-hidden disk/bias ledger together with the finite lattice union
leaves the corresponding real lower bound on simultaneous nodewise outer-row
tail avoidance.  It is still only a finite-node statement. -/
theorem initialization_complexDiskLatticeFullHiddenGoodEvent_inter_outerWeightRowComplexHiddenCoordinate_finiteNormTail_compl_measureReal_lower
    (n r : ℕ) (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (hn : n ≠ 0) (k : Fin n) (hr : r ≠ 0)
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    {ε : ℝ} (hε : 0 ≤ ε) :
    1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal -
        2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
          (2 * (trainableVariance n : ℝ))) -
        (complexDiskLatticeMesh R N).card *
          (4 * Real.exp (-(ε / 2) ^ 2 /
            (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
              n R N nodeBound energyBound biasBound) ^ 2 / 3)))) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound ∩
          (initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
            n r R N nodeBound energyBound biasBound k ε)ᶜ) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let good := initializationComplexDiskLatticeFullHiddenGoodEvent
    n r R N nodeBound energyBound biasBound
  let tail := initializationComplexDiskLatticeFullHiddenOuterWeightRowNormTailEvent
    n r R N nodeBound energyBound biasBound k ε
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
  have htailENN : μ tail ≤
      ((complexDiskLatticeMesh R N).card : ENNReal) * ENNReal.ofReal c := by
    simpa only [μ, tail, c] using
      initialization_complexDiskLatticeFullHiddenOuterWeightRowNormTail_measure_le_card
        n r R nodeBound energyBound biasBound N k hr hR hN hnodeBound
        hbiasBound hε
  have htail : μ.real tail ≤ (complexDiskLatticeMesh R N).card * c := by
    change (μ tail).toReal ≤ (complexDiskLatticeMesh R N).card * c
    calc
      (μ tail).toReal ≤
          (((complexDiskLatticeMesh R N).card : ENNReal) * ENNReal.ofReal c).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) htailENN
      _ = (complexDiskLatticeMesh R N).card * c := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        simp
  simpa only [μ, good, tail, c, sub_sub] using
    (measureReal_inter_compl_lower_of_measure_le μ good tail hgood htail)

end

end MMNNTrain
