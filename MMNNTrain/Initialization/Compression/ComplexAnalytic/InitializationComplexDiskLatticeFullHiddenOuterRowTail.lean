import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterWeightRowParametricEnvironmentTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightRowComplexHiddenCoordinateEnvironmentBound
import MMNNTrain.Scaffold.Probability.Conditioning.MeasureRealIntersectionTailLowerBound

/-!
The fixed-point outer-row tail on the full hidden disk-lattice event.

This composes the deterministic full-hidden envelope with the complementary
outer-row conditional Gaussian bound.  It is a one-row, fixed-complex-point
statement; it supplies neither a mesh union nor an outer field or adaptive
estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- The literal norm-tail event for one initialized outer-weight row paired
with the actual complex hidden-coordinate vector at a fixed complex point. -/
def initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
    (n r : ℕ) (k : Fin n) (ζ : ℂ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ε ≤ ‖∑ i, (z (.outerWeight k i) : ℂ) *
    complexHiddenCoordinate (decodeInitialization z).1
      (decodeInitialization z).2 i ζ‖}

/-- On the full hidden disk-lattice event, the literal one-row outer-weight
pairing at a fixed point has the common envelope Gaussian norm tail. -/
theorem initialization_complexDiskLatticeFullHiddenGoodEvent_outerWeightRowComplexHiddenCoordinate_norm_tail_measure_le
    (n r : ℕ) (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (k : Fin n) (ζ : ℂ) (hr : r ≠ 0)
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (hbiasBound : 0 ≤ biasBound)
    (hζ : ‖ζ‖ ≤ R) {ε : ℝ} (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationComplexDiskLatticeFullHiddenGoodEvent
        n r R N nodeBound energyBound biasBound ∩
        initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
          n r k ζ ε) ≤
      ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
          n R N nodeBound energyBound biasBound) ^ 2 / 3)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let X := outerWeightRowEnvironmentTuple n r k
  let H := initializationComplexDiskLatticeFullHiddenEnvelope
    n R N nodeBound energyBound biasBound
  let A := outerWeightRowComplexHiddenCoordinateEnvironmentBoundEvent
    n r k ζ H
  have hH : 0 < H := by
    dsimp [H, initializationComplexDiskLatticeFullHiddenEnvelope]
    have hterm : 0 ≤
        (√energyBound * √(n : ℝ) * Real.exp R) * (2 * R / N) := by
      positivity
    linarith
  have hA : MeasurableSet A := by
    dsimp [A]
    exact measurableSet_outerWeightRowComplexHiddenCoordinateEnvironmentBoundEvent
      n r k ζ H
  have hcoeff : ∀ e ∈ A, ∀ i,
      ‖outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ e i‖ ≤ H := by
    intro e he i
    exact he i
  have hinter :=
    initialization_complexOuterWeightRowParametricLinearFunctional_norm_tail_inter_environment_measure_le
      n r k (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ)
      (measurable_outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ)
      A hA hr hH hε hcoeff
  have hsubset :
      initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound ∩
        initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
          n r k ζ ε ⊆
      {z | X z ∈ A ∧ ε ≤ ‖complexOuterWeightRowLinearFunctional r
        (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ (X z))
        (initializationOuterWeightRowVector n r k z)‖} := by
    rintro z ⟨hz, htail⟩
    constructor
    · exact mem_outerWeightRowComplexHiddenCoordinateEnvironmentBoundEvent_of_mem_initializationComplexDiskLatticeFullHiddenGoodEvent
        R nodeBound energyBound biasBound N hR hN hz k hζ
    · change ε ≤ ‖∑ i, (z (.outerWeight k i) : ℂ) *
          complexHiddenCoordinate (decodeInitialization z).1
            (decodeInitialization z).2 i ζ‖ at htail
      simpa only [X, complexOuterWeightRowLinearFunctional,
        initializationOuterWeightRowVector,
        outerWeightRowComplexHiddenCoordinateCoefficient_apply_environment] using htail
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  letI : IsProbabilityMeasure μ := hμprob
  have hX : Measurable X := by
    dsimp [X]
    unfold outerWeightRowEnvironmentTuple
    exact measurable_pi_lambda _
      (fun j => measurable_pi_apply (j : InitializationCoordinate n r))
  letI : IsProbabilityMeasure (μ.map X) :=
    Measure.isProbabilityMeasure_map hX.aemeasurable
  calc
    (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound ∩
          initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
            n r k ζ ε) =
        μ (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound ∩
          initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
            n r k ζ ε) := by rfl
    _ ≤ μ {z | X z ∈ A ∧ ε ≤ ‖complexOuterWeightRowLinearFunctional r
        (outerWeightRowComplexHiddenCoordinateCoefficient n r k ζ (X z))
        (initializationOuterWeightRowVector n r k z)‖} := measure_mono hsubset
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (H ^ 2 / 3)))) * μ.map X A := by
      simpa only [μ, X, H, A] using hinter
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * (H ^ 2 / 3)))) * 1 := by
      gcongr
      exact prob_le_one
    _ = ENNReal.ofReal (4 * Real.exp (-(ε / 2) ^ 2 /
        (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
          n R N nodeBound energyBound biasBound) ^ 2 / 3)))) := by
      simp only [H, mul_one]

/-- Combining the exact full-hidden disk/bias ledger with the fixed-point
outer-row tail leaves the corresponding explicit real probability lower
bound.  The subtracted tail is only `FullGood ∩ Tail`, not a global tail. -/
theorem initialization_complexDiskLatticeFullHiddenGoodEvent_inter_outerWeightRowComplexHiddenCoordinate_norm_tail_compl_measureReal_lower
    (n r : ℕ) (R nodeBound energyBound biasBound : ℝ) (N : ℕ)
    (hn : n ≠ 0) (k : Fin n) (ζ : ℂ) (hr : r ≠ 0)
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 < nodeBound)
    (henergyBound : 0 ≤ energyBound) (hbiasBound : 0 ≤ biasBound)
    (hζ : ‖ζ‖ ≤ R) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - (initializationComplexDiskLatticeEnergyFailureBudget
      n r R N nodeBound energyBound).toReal -
        2 * (r : ℝ) * Real.exp (-biasBound ^ 2 /
          (2 * (trainableVariance n : ℝ))) -
        4 * Real.exp (-(ε / 2) ^ 2 /
          (2 * ((initializationComplexDiskLatticeFullHiddenEnvelope
            n R N nodeBound energyBound biasBound) ^ 2 / 3))) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound ∩
          (initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
            n r k ζ ε)ᶜ) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let good := initializationComplexDiskLatticeFullHiddenGoodEvent
    n r R N nodeBound energyBound biasBound
  let tail := initializationOuterWeightRowComplexHiddenCoordinateNormTailEvent
    n r k ζ ε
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
  have htailENN : μ (good ∩ tail) ≤ ENNReal.ofReal c := by
    simpa only [μ, good, tail, c] using
      initialization_complexDiskLatticeFullHiddenGoodEvent_outerWeightRowComplexHiddenCoordinate_norm_tail_measure_le
        n r R nodeBound energyBound biasBound N k ζ hr hR hN hnodeBound
        hbiasBound hζ hε
  have htail : μ.real (good ∩ tail) ≤ c := by
    change (μ (good ∩ tail)).toReal ≤ c
    calc
      (μ (good ∩ tail)).toReal ≤ (ENNReal.ofReal c).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top htailENN
      _ = c := ENNReal.toReal_ofReal (by positivity)
  have hinter := measureReal_inter_compl_lower_of_measure_le μ good
    (good ∩ tail) hgood htail
  have hsets : good ∩ (good ∩ tail)ᶜ = good ∩ tailᶜ := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨hgoodz, hnot⟩
      exact ⟨hgoodz, fun htailz => hnot ⟨hgoodz, htailz⟩⟩
    · rintro ⟨hgoodz, hnot⟩
      exact ⟨hgoodz, fun hgoodtail => hnot hgoodtail.2⟩
  rw [hsets] at hinter
  simpa only [μ, good, tail, c, sub_sub] using hinter

end

end MMNNTrain
