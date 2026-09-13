import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterRowEnergyGoodEvent
import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureGoodEvent

/-!
The outer-feature consequences of the row-energy disk event.

The row-energy event controls the weighted hidden pairing with the sharper
`sqrt σ * sqrt r` modulus.  Adjoining the compact fixed support supplies the
outer-bias cap, while one nonnegative summand of the row energy bounds an
individual response coefficient by `sqrt σ`.  This is deterministic disk
propagation only: it adds no probability, Cauchy-tail, or training-rate claim.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The row-energy disk event together with the compact fixed support needed
to control initialized outer biases. -/
def initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
    (n r : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationComplexDiskLatticeFullHiddenOuterRowEnergyGoodEvent
    n r R N nodeBound energyBound biasBound ε σ ∩ allUniformFixedBlockEvent n r

/-- The deterministic disk envelope for one initialized outer phase under
the outer-row squared-energy cap. -/
def initializationComplexDiskLatticeFullHiddenOuterRowEnergyPhaseEnvelope
    (n r : ℕ) (R : ℝ) (N : ℕ) (energyBound ε σ : ℝ) : ℝ :=
  Real.pi +
    (ε + (√σ * √(r : ℝ) *
      (√energyBound * √(n : ℝ) * Real.exp R)) * (2 * R / N))

/-- A single initialized outer coefficient is bounded by the square root of
its row-energy cap. -/
theorem abs_initializationOuterWeight_le_sqrt_of_mem_fullHiddenOuterRowEnergyGoodEvent
    {n r : ℕ} (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyGoodEvent
      n r R N nodeBound energyBound biasBound ε σ)
    (k : Fin n) (i : Fin r) :
    |(decodeInitialization z).1.outerWeight k i| ≤ √σ := by
  have hrow : z ∉ outerWeightRowEnergyTailEvent n r k σ := by
    intro htail
    exact hz.2 (Set.mem_iUnion.mpr ⟨k, htail⟩)
  have hsum : ∑ j, z (.outerWeight k j : InitializationCoordinate n r) ^ 2 ≤ σ := by
    change ¬ σ ≤ ∑ j, z (.outerWeight k j : InitializationCoordinate n r) ^ 2 at hrow
    exact (lt_of_not_ge hrow).le
  apply Real.le_sqrt_of_sq_le
  calc
    |(decodeInitialization z).1.outerWeight k i| ^ 2 =
        z (.outerWeight k i : InitializationCoordinate n r) ^ 2 := by
      simp only [decodeInitialization_outerWeight, sq_abs]
    _ ≤ ∑ j, z (.outerWeight k j : InitializationCoordinate n r) ^ 2 :=
      Finset.single_le_sum
        (f := fun j => z (.outerWeight k j : InitializationCoordinate n r) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ ≤ σ := hsum

/-- Membership in the row-energy feature event gives the sharper disk bound
for an initialized complex outer phase. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_complexOuterPhase_bound
    {n r : ℕ} (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r R N nodeBound energyBound biasBound ε σ)
    (k : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterPhase (decodeInitialization z).1 (decodeInitialization z).2 k ζ‖ ≤
      initializationComplexDiskLatticeFullHiddenOuterRowEnergyPhaseEnvelope
        n r R N energyBound ε σ := by
  have hpairing : ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
      (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ζ‖ ≤
      ε + (√σ * √(r : ℝ) *
        (√energyBound * √(n : ℝ) * Real.exp R)) * (2 * R / N) :=
    norm_initializationOuterWeightRowComplexHiddenCoordinate_le_of_mem_fullHiddenOuterRowEnergyGoodEvent
      R N nodeBound energyBound biasBound ε σ hR hN hz.1 k hζ
  have hpairing' : ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
      (decodeInitialization z).2 (fun i => (decodeInitialization z).1.outerWeight k i) ζ‖ ≤
      ε + (√σ * √(r : ℝ) *
        (√energyBound * √(n : ℝ) * Real.exp R)) * (2 * R / N) := by
    simpa only [decodeInitialization_outerWeight] using hpairing
  have huniform : z ∈ allUniformFixedBlockEvent n r := hz.2
  have hbias : |(decodeInitialization z).1.outerBias k| ≤ Real.pi := by
    change (∀ j : Fin n, z (.innerFrequency j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin n, z (.innerPhase j) ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : Fin n, z (.outerBias k) ∈ Set.Icc (-Real.pi) Real.pi at huniform
    simpa only [decodeInitialization_outerBias] using (abs_le.mpr (huniform.2.2 k))
  simpa only [initializationComplexDiskLatticeFullHiddenOuterRowEnergyPhaseEnvelope] using
    norm_complexOuterPhase_le_of_outerWeightRowHiddenPairing_le
      (decodeInitialization z).1 (decodeInitialization z).2 k ζ Real.pi
      (ε + (√σ * √(r : ℝ) *
        (√energyBound * √(n : ℝ) * Real.exp R)) * (2 * R / N)) hbias hpairing'

/-- The same row-energy event gives the resulting disk envelope for the
initialized outer sine feature. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_complexOuterFeature_bound
    {n r : ℕ} (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r R N nodeBound energyBound biasBound ε σ)
    (k : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterFeature (decodeInitialization z).1 (decodeInitialization z).2 k ζ‖ ≤
      Real.exp (initializationComplexDiskLatticeFullHiddenOuterRowEnergyPhaseEnvelope
        n r R N energyBound ε σ) := by
  unfold complexOuterFeature
  calc
    ‖Complex.sin (complexOuterPhase (decodeInitialization z).1
        (decodeInitialization z).2 k ζ)‖ ≤
        Real.exp ‖complexOuterPhase (decodeInitialization z).1
          (decodeInitialization z).2 k ζ‖ :=
      norm_complex_sin_le_exp_norm _
    _ ≤ Real.exp (initializationComplexDiskLatticeFullHiddenOuterRowEnergyPhaseEnvelope
        n r R N energyBound ε σ) := by
      gcongr
      exact initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_complexOuterPhase_bound
        R N nodeBound energyBound biasBound ε σ hR hN hz k hζ

/-- The row-energy cap also bounds each cosine--outer-weight response column
by `sqrt σ` times the common outer-feature envelope. -/
theorem initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_complexOuterWeightCosineFeature_bound
    {n r : ℕ} (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε σ : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent
      n r R N nodeBound energyBound biasBound ε σ)
    (k : Fin n) (i : Fin r) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterWeightCosineFeature (decodeInitialization z).1
      (decodeInitialization z).2 k i ζ‖ ≤
      √σ * Real.exp (initializationComplexDiskLatticeFullHiddenOuterRowEnergyPhaseEnvelope
        n r R N energyBound ε σ) := by
  have hweight : |(decodeInitialization z).1.outerWeight k i| ≤ √σ :=
    abs_initializationOuterWeight_le_sqrt_of_mem_fullHiddenOuterRowEnergyGoodEvent
      R N nodeBound energyBound biasBound ε σ hz.1 k i
  have hphase :=
    initializationComplexDiskLatticeFullHiddenOuterRowEnergyFeatureGoodEvent_complexOuterPhase_bound
      R N nodeBound energyBound biasBound ε σ hR hN hz k hζ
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
        Real.exp (initializationComplexDiskLatticeFullHiddenOuterRowEnergyPhaseEnvelope
          n r R N energyBound ε σ) := by
      gcongr
      exact (Complex.abs_im_le_norm _).trans hphase
    _ ≤ √σ * Real.exp (initializationComplexDiskLatticeFullHiddenOuterRowEnergyPhaseEnvelope
          n r R N energyBound ε σ) :=
      mul_le_mul_of_nonneg_right hweight (Real.exp_pos _).le

end

end MMNNTrain
