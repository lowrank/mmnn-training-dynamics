import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterRowMeshTransfer
import MMNNTrain.Initialization.EntryEvent.InitializationAllOuterWeightTails
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
An economical probability closure for the explicit two-layer outer-row
modulus used by the disk mesh transfer.

The full hidden event already caps every hidden-weight row energy.  Intersect
it with the complement of the maximum outer-weight entry tail, rather than
introducing a new product-tail argument.  Cauchy--Schwarz then gives a
uniform two-layer modulus.  The resulting probability ledger is a direct
finite union bound and does not use independence.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- The full-hidden and finite all-output lattice event, augmented by a
maximum-entry bound for the initialized outer-weight matrix. -/
def initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound ∩
    (initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
      n r R N nodeBound energyBound biasBound ε)ᶜ) ∩
    (outerWeightMatrixAbsTailEvent n r W)ᶜ

/-- On the preceding event, the already controlled hidden-row energies and
the outer matrix maximum give a uniform disk estimate for every output row. -/
theorem norm_initializationOuterWeightRowComplexHiddenCoordinate_le_of_mem_fullHiddenOuterModulusGoodEvent
    {n r : ℕ} (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
      n r R N nodeBound energyBound biasBound ε W)
    (k : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
      (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ζ‖ ≤
      ε + ((r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R)) *
        (2 * R / N) := by
  have hgood : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound := hz.1.1
  have hall : z ∉ initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
      n r R N nodeBound energyBound biasBound ε := hz.1.2
  have houter : z ∉ outerWeightMatrixAbsTailEvent n r W := hz.2
  have henergyBad : z ∉ initializationComplexDiskLatticeEnergyMeshBadEvent
      n r R N nodeBound energyBound := by
    have hgood' := hgood
    change z ∈ initializationComplexDiskLatticeEnergyGoodEvent
      n r R N nodeBound energyBound ∩ _ at hgood'
    have henergyGood := hgood'.1
    change z ∈ _ ∩
      (initializationComplexDiskLatticeEnergyMeshBadEvent
        n r R N nodeBound energyBound)ᶜ at henergyGood
    exact henergyGood.2
  have henergyTail : z ∉ allHiddenWeightRowEnergyTailEvent n r energyBound := by
    intro htail
    apply henergyBad
    change z ∉ initializationActualCenteredComplexHiddenFiniteSiteNormTailEvent
      n r (complexDiskLatticeMesh R N) nodeBound ∪
      allHiddenWeightRowEnergyTailEvent n r energyBound at henergyBad
    exact Or.inr htail
  have hhidden : ∀ i : Fin r,
      ∑ j, |(decodeInitialization z).2.hiddenWeight i j| * Real.exp R ≤
        √energyBound * √(n : ℝ) * Real.exp R := by
    intro i
    have hrow : z ∉ hiddenWeightRowEnergyTailEvent n r i energyBound := by
      intro htail
      apply henergyTail
      exact Set.mem_iUnion.mpr ⟨i, htail⟩
    have henergy : ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2 ≤
        energyBound := by
      change ¬ energyBound ≤
        ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 at hrow
      have hlt : ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 <
          energyBound := lt_of_not_ge hrow
      simpa only [decodeInitialization_hiddenWeight, sq_abs] using hlt.le
    have hC : 0 ≤ Real.exp R := (Real.exp_pos _).le
    calc
      ∑ j, |(decodeInitialization z).2.hiddenWeight i j| * Real.exp R ≤
          √(∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2) *
            √(∑ _j : Fin n, (Real.exp R) ^ 2) := by
        simpa using Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ)
          (fun j => |(decodeInitialization z).2.hiddenWeight i j|)
          (fun _j => Real.exp R)
      _ ≤ √energyBound * √(∑ _j : Fin n, (Real.exp R) ^ 2) := by
        gcongr
      _ = √energyBound * √(n : ℝ) * Real.exp R := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs,
          abs_of_nonneg hC]
        ring
  have houterEntry : ∀ (k : Fin n) (i : Fin r), |z (.outerWeight k i)| ≤ W := by
    intro k' i
    have hnot : ¬ W ≤ |z (.outerWeight k' i)| := by
      intro hle
      apply houter
      exact mem_outerWeightMatrixAbsTailEvent_iff n r W z |>.mpr ⟨k', i, hle⟩
    exact (lt_of_not_ge hnot).le
  have hmodulus : ∀ k : Fin n,
      ∑ i, |z (.outerWeight k i)| *
        (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * Real.exp R) ≤
        (r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R) := by
    intro k'
    have htarget_nonneg : 0 ≤ √energyBound * √(n : ℝ) * Real.exp R := by
      positivity
    calc
      ∑ i, |z (.outerWeight k' i)| *
          (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * Real.exp R) ≤
          ∑ i, |z (.outerWeight k' i)| *
            (√energyBound * √(n : ℝ) * Real.exp R) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hhidden i) (abs_nonneg _)
      _ ≤ ∑ _i : Fin r, W * (√energyBound * √(n : ℝ) * Real.exp R) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (houterEntry k' i) htarget_nonneg
      _ = (r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
  exact
    norm_initializationOuterWeightRowComplexHiddenCoordinate_le_of_mem_fullHiddenGoodEvent_of_not_mem_allOutputNormTail
      R N nodeBound energyBound biasBound ε
      ((r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R)) hR hN hgood hall
      hmodulus k hζ

/-- The exact real-measure ledger for the economical outer-modulus event:
the previous full-hidden/all-output lower bound less the raw outer-matrix
entry-tail union bound. -/
theorem initialization_complexDiskLatticeFullHiddenOuterModulusGoodEvent_measureReal_lower
    (n r : ℕ) (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (hn : n ≠ 0) (hr : r ≠ 0)
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    {ε W : ℝ} (hε : 0 ≤ ε) (hW : 0 ≤ W) :
    1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal -
        2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
          (2 * (trainableVariance n : ℝ))) -
        (n : ℝ) * (complexDiskLatticeMesh R N).card *
          (4 * Real.exp (-(ε / 2) ^ 2 /
            (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
              n R N nodeBound energyBound biasBound) ^ 2 / 3)))) -
        (∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
          n r R N nodeBound energyBound biasBound ε W) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationComplexDiskLatticeFullHiddenGoodEvent
    n r R N nodeBound energyBound biasBound ∩
    (initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
      n r R N nodeBound energyBound biasBound ε)ᶜ
  let tail := outerWeightMatrixAbsTailEvent n r W
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  letI : IsProbabilityMeasure μ := hμprob
  have hgood : 1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal -
        2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
          (2 * (trainableVariance n : ℝ))) -
        (n : ℝ) * (complexDiskLatticeMesh R N).card *
          (4 * Real.exp (-(ε / 2) ^ 2 /
            (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
              n R N nodeBound energyBound biasBound) ^ 2 / 3)))) ≤ μ.real good := by
    simpa only [μ, good] using
      initialization_complexDiskLatticeFullHiddenGoodEvent_inter_allOutputNormTail_compl_measureReal_lower
        n r R nodeBound energyBound biasBound N hn hr hR hN hnodeBound henergyBound
        hbiasBound hε
  have htail : μ.real tail ≤
      ∑ _k : Fin n, ∑ _i : Fin r,
        2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ))) := by
    simpa only [μ, tail] using initialization_outerWeight_matrix_absTail_measure_le n r hW
  simpa only [μ, good, tail, initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent,
    sub_sub] using
    (measureReal_inter_compl_lower_of_measure_le μ good tail hgood htail)

end

end MMNNTrain
