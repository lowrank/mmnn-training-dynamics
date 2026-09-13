import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowMeshTransfer
import MMNNTrain.InitializationOuterWeightRowEnergyTail
import MMNNTrain.MeasureRealIntersectionTailLowerBound

/-!
An outer-row-energy refinement of the finite complex-disk event.

The usual lattice tail controls every outer pairing at the mesh nodes.  Here
the mesh transfer uses an `ℓ²` bound on each initialized outer row and the
already available `ℓ²` hidden-row bound, so the disk modulus is
`sqrt σ * sqrt r` rather than the coordinatewise `r * W` endpoint.  The
outer-row energy tail is still only the finite scalar-coordinate union bound;
no chi-square, adaptive, or all-order analytic claim is made.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- Full hidden-disk control and all finite output lattice-node tail
avoidance, augmented by a simultaneous outer-row squared-energy cap. -/
def initializationComplexDiskLatticeFullHiddenOuterRowEnergyGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound ∩
    (initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
      n r R N nodeBound energyBound biasBound ε)ᶜ) ∩
    (allOuterWeightRowEnergyTailEvent n r σ)ᶜ

/-- The row-energy event supplies a simultaneous disk bound for every actual
initialized outer-row/hidden-coordinate pairing.  Its two Cauchy--Schwarz
steps retain the outer row energy as `σ`; the finite lattice tail continues
to supply the node value `ε`. -/
theorem norm_initializationOuterWeightRowComplexHiddenCoordinate_le_of_mem_fullHiddenOuterRowEnergyGoodEvent
    {n r : ℕ} (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyGoodEvent
      n r R N nodeBound energyBound biasBound ε σ)
    (k : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
      (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ζ‖ ≤
      ε + (√σ * √(r : ℝ) *
        (√energyBound * √(n : ℝ) * Real.exp R)) * (2 * R / N) := by
  have hgood : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound := hz.1.1
  have hall : z ∉ initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
      n r R N nodeBound energyBound biasBound ε := hz.1.2
  have houter : z ∉ allOuterWeightRowEnergyTailEvent n r σ := hz.2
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
  have houterEnergy : ∀ k : Fin n,
      ∑ i, |z (.outerWeight k i)| ^ 2 ≤ σ := by
    intro k'
    have hrow : z ∉ outerWeightRowEnergyTailEvent n r k' σ := by
      intro htail
      apply houter
      exact Set.mem_iUnion.mpr ⟨k', htail⟩
    change ¬ σ ≤ ∑ i, z (.outerWeight k' i : InitializationCoordinate n r) ^ 2 at hrow
    have hlt : ∑ i, z (.outerWeight k' i : InitializationCoordinate n r) ^ 2 < σ :=
      lt_of_not_ge hrow
    simpa only [sq_abs] using hlt.le
  have hmodulus : ∀ k : Fin n,
      ∑ i, |z (.outerWeight k i)| *
        (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * Real.exp R) ≤
        √σ * √(r : ℝ) *
          (√energyBound * √(n : ℝ) * Real.exp R) := by
    intro k'
    let C : ℝ := √energyBound * √(n : ℝ) * Real.exp R
    have hC : 0 ≤ C := by
      dsimp only [C]
      positivity
    calc
      ∑ i, |z (.outerWeight k' i)| *
          (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * Real.exp R) ≤
          ∑ i, |z (.outerWeight k' i)| * C := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hhidden i) (abs_nonneg _)
      _ ≤ √(∑ i, |z (.outerWeight k' i)| ^ 2) *
          √(∑ _i : Fin r, C ^ 2) := by
        simpa only [C] using Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ)
          (fun i => |z (.outerWeight k' i)|) (fun _i => C)
      _ ≤ √σ * √(∑ _i : Fin r, C ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact Real.sqrt_le_sqrt (houterEnergy k')
      _ = √σ * √(r : ℝ) * C := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
          abs_of_nonneg hC]
        ring
      _ = √σ * √(r : ℝ) *
          (√energyBound * √(n : ℝ) * Real.exp R) := by rfl
  exact
    norm_initializationOuterWeightRowComplexHiddenCoordinate_le_of_mem_fullHiddenGoodEvent_of_not_mem_allOutputNormTail
      R N nodeBound energyBound biasBound ε
      (√σ * √(r : ℝ) * (√energyBound * √(n : ℝ) * Real.exp R))
      hR hN hgood hall hmodulus k hζ

/-- The same explicit finite ledger as the full-hidden/lattice event,
followed by the all-outer-row energy charge, gives a probability lower bound
for the row-energy disk event. -/
theorem initialization_complexDiskLatticeFullHiddenOuterRowEnergyGoodEvent_measureReal_lower
    (n r : ℕ) (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (hn : n ≠ 0) (hr : r ≠ 0)
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ) :
    1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal -
        2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
          (2 * (trainableVariance n : ℝ))) -
        (n : ℝ) * (complexDiskLatticeMesh R N).card *
          (4 * Real.exp (-(ε / 2) ^ 2 /
            (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
              n R N nodeBound energyBound biasBound) ^ 2 / 3)))) -
        2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * σ / 2)) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterRowEnergyGoodEvent
          n r R N nodeBound energyBound biasBound ε σ) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationComplexDiskLatticeFullHiddenGoodEvent
    n r R N nodeBound energyBound biasBound ∩
    (initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
      n r R N nodeBound energyBound biasBound ε)ᶜ
  let tail := allOuterWeightRowEnergyTailEvent n r σ
  have hμprob : IsProbabilityMeasure μ := by
    dsimp only [μ]
    infer_instance
  let _ : IsProbabilityMeasure μ := hμprob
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
      2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * σ / 2)) := by
    simpa only [μ, tail] using
      initialization_allOuterWeight_row_energy_tail_measureReal_le_two_mul_n_mul_r_mul_exp
        n r hr hσ
  simpa only [μ, good, tail,
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyGoodEvent, sub_sub] using
    (measureReal_inter_compl_lower_of_measure_le μ good tail hgood htail)

end

end MMNNTrain
