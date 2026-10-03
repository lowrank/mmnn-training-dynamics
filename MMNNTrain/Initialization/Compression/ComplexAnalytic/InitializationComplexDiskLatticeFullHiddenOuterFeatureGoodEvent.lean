import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAllUniformSupport

/-!
The compactly supported fixed outer-bias block added to the economical
full-hidden outer-modulus event.

The preceding event controls the complex outer-weight/hidden pairing on the
whole disk.  The almost-sure outer-bias support then turns it into a direct
outer phase, sine-feature, and cosine-response envelope.  This is only an
initialization event: it supplies neither a field sum nor a dynamical rate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The outer-modulus event together with the probability-one compact fixed
support event. -/
def initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
    n r R N nodeBound energyBound biasBound ε W ∩ allUniformFixedBlockEvent n r

/-- The initialized complex outer phase is controlled by an outer-bias bound
and a direct bound for its weighted hidden-coordinate pairing. -/
theorem norm_complexOuterPhase_le_of_outerWeightRowHiddenPairing_le
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (k : Fin n) (ζ : ℂ) (B D : ℝ)
    (hbias : |fixed.outerBias k| ≤ B)
    (hpairing : ‖complexOuterWeightRowHiddenPairing fixed trainable
      (fun i => fixed.outerWeight k i) ζ‖ ≤ D) :
    ‖complexOuterPhase fixed trainable k ζ‖ ≤ B + D := by
  unfold complexOuterPhase
  calc
    ‖(fixed.outerBias k : ℂ) + ∑ i,
        (fixed.outerWeight k i : ℂ) * complexHiddenCoordinate fixed trainable i ζ‖ ≤
        ‖(fixed.outerBias k : ℂ)‖ + ‖∑ i,
          (fixed.outerWeight k i : ℂ) * complexHiddenCoordinate fixed trainable i ζ‖ :=
      norm_add_le _ _
    _ = |fixed.outerBias k| + ‖complexOuterWeightRowHiddenPairing fixed trainable
          (fun i => fixed.outerWeight k i) ζ‖ := by
      simp only [complexOuterWeightRowHiddenPairing, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ B + D := add_le_add hbias hpairing

/-- Membership in the packaged event gives the disk-uniform initialized
complex outer-phase bound. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_complexOuterPhase_bound
    {n r : ℕ} (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r R N nodeBound energyBound biasBound ε W)
    (k : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterPhase (decodeInitialization z).1 (decodeInitialization z).2 k ζ‖ ≤
      Real.pi +
        (ε + ((r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R)) *
          (2 * R / N)) := by
  have hmodulus : z ∈ initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
      n r R N nodeBound energyBound biasBound ε W := hz.1
  have huniform : z ∈ allUniformFixedBlockEvent n r := hz.2
  have hpairing : ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
      (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ζ‖ ≤
      ε + ((r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R)) *
        (2 * R / N) :=
    norm_initializationOuterWeightRowComplexHiddenCoordinate_le_of_mem_fullHiddenOuterModulusGoodEvent
      R N nodeBound energyBound biasBound ε W hR hN hmodulus k hζ
  have hpairing' : ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
      (decodeInitialization z).2 (fun i => (decodeInitialization z).1.outerWeight k i) ζ‖ ≤
      ε + ((r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R)) *
        (2 * R / N) := by
    simpa only [decodeInitialization_outerWeight] using hpairing
  have hbias : |(decodeInitialization z).1.outerBias k| ≤ Real.pi := by
    change (∀ j : Fin n, z (.innerFrequency j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin n, z (.innerPhase j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : Fin n, z (.outerBias k) ∈ Set.Icc (-Real.pi) Real.pi at huniform
    simpa only [decodeInitialization_outerBias] using (abs_le.mpr (huniform.2.2 k))
  exact norm_complexOuterPhase_le_of_outerWeightRowHiddenPairing_le
    (decodeInitialization z).1 (decodeInitialization z).2 k ζ Real.pi
    (ε + ((r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R)) *
      (2 * R / N)) hbias hpairing'

/-- The corresponding disk-uniform initialized complex outer-sine envelope. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_complexOuterFeature_bound
    {n r : ℕ} (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r R N nodeBound energyBound biasBound ε W)
    (k : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterFeature (decodeInitialization z).1 (decodeInitialization z).2 k ζ‖ ≤
      Real.exp (Real.pi +
        (ε + ((r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R)) *
          (2 * R / N))) := by
  unfold complexOuterFeature
  calc
    ‖Complex.sin (complexOuterPhase (decodeInitialization z).1
        (decodeInitialization z).2 k ζ)‖ ≤
        Real.exp ‖complexOuterPhase (decodeInitialization z).1
          (decodeInitialization z).2 k ζ‖ :=
      norm_complex_sin_le_exp_norm _
    _ ≤ Real.exp (Real.pi +
        (ε + ((r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R)) *
          (2 * R / N))) := by
      gcongr
      exact initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_complexOuterPhase_bound
        R N nodeBound energyBound biasBound ε W hR hN hz k hζ

/-- The same event controls each initialized cosine--outer-weight response
column on the disk. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_complexOuterWeightCosineFeature_bound
    {n r : ℕ} (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r R N nodeBound energyBound biasBound ε W)
    (k : Fin n) (i : Fin r) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterWeightCosineFeature (decodeInitialization z).1
      (decodeInitialization z).2 k i ζ‖ ≤
      W * Real.exp (Real.pi +
        (ε + ((r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R)) *
          (2 * R / N))) := by
  have hmodulus : z ∈ initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
      n r R N nodeBound energyBound biasBound ε W := hz.1
  have houter : |(decodeInitialization z).1.outerWeight k i| ≤ W := by
    have hnot : ¬ W ≤ |z (.outerWeight k i)| := by
      intro hle
      exact hmodulus.2
        (mem_outerWeightMatrixAbsTailEvent_iff n r W z |>.mpr ⟨k, i, hle⟩)
    simpa only [decodeInitialization_outerWeight] using (lt_of_not_ge hnot).le
  have hphase :=
    initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent_complexOuterPhase_bound
      R N nodeBound energyBound biasBound ε W hR hN hz k hζ
  unfold complexOuterWeightCosineFeature
  calc
    ‖((decodeInitialization z).1.outerWeight k i : ℂ) *
        Complex.cos (complexOuterPhase (decodeInitialization z).1
          (decodeInitialization z).2 k ζ)‖ =
        |(decodeInitialization z).1.outerWeight k i| *
          ‖Complex.cos (complexOuterPhase (decodeInitialization z).1
            (decodeInitialization z).2 k ζ)‖ := by
      rw [norm_mul]
      simp
    _ ≤ |(decodeInitialization z).1.outerWeight k i| *
        Real.exp |(complexOuterPhase (decodeInitialization z).1
          (decodeInitialization z).2 k ζ).im| := by
      gcongr
      exact norm_complex_cos_le_exp_abs_im _
    _ ≤ |(decodeInitialization z).1.outerWeight k i| *
        Real.exp (Real.pi +
          (ε + ((r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R)) *
            (2 * R / N))) := by
      gcongr
      exact (Complex.abs_im_le_norm _).trans hphase
    _ ≤ W * Real.exp (Real.pi +
          (ε + ((r : ℝ) * W * (√energyBound * √(n : ℝ) * Real.exp R)) *
            (2 * R / N))) := by
      exact mul_le_mul_of_nonneg_right houter (Real.exp_pos _).le

/-- Adding the almost-sure fixed support changes the outer-modulus event only
on a null set. -/
theorem ae_eq_initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ) :
    initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r R N nodeBound energyBound biasBound ε W =ᵐ[
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))]
      initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
        n r R N nodeBound energyBound biasBound ε W := by
  filter_upwards [ae_mem_allUniformFixedBlockEvent n r] with z hz
  apply propext
  change (z ∈ initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
      n r R N nodeBound energyBound biasBound ε W ∧ z ∈ allUniformFixedBlockEvent n r) ↔
    z ∈ initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
      n r R N nodeBound energyBound biasBound ε W
  exact ⟨And.left, fun hmodulus => ⟨hmodulus, hz⟩⟩

/-- The packaged feature event has the same real probability as the
outer-modulus event. -/
theorem initialization_complexDiskLatticeFullHiddenOuterFeatureGoodEvent_measure_eq_outerModulusGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε W : ℝ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
        n r R N nodeBound energyBound biasBound ε W) =
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationComplexDiskLatticeFullHiddenOuterModulusGoodEvent
          n r R N nodeBound energyBound biasBound ε W) :=
  measureReal_congr
    (ae_eq_initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
      n r R N nodeBound energyBound biasBound ε W)

/-- The exact outer-modulus probability ledger is retained after adjoining
the probability-one fixed support event. -/
theorem initialization_complexDiskLatticeFullHiddenOuterFeatureGoodEvent_measureReal_lower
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
        (initializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent
          n r R N nodeBound energyBound biasBound ε W) := by
  rw [initialization_complexDiskLatticeFullHiddenOuterFeatureGoodEvent_measure_eq_outerModulusGoodEvent]
  exact initialization_complexDiskLatticeFullHiddenOuterModulusGoodEvent_measureReal_lower
    n r R nodeBound energyBound biasBound N hn hr hR hN hnodeBound henergyBound
    hbiasBound hε hW

end

end MMNNTrain
