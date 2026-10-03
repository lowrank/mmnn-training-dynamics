import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenGoodEvent
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexOuterEnvelope

/-!
Deterministic outer-layer propagation from the actual full hidden complex
disk event.  Bounds for the relevant outer bias and outer-row `ℓ¹` norm are
deliberately external inputs; no coordinatewise outer tail is introduced.
-/

namespace MMNNTrain

noncomputable section

/-- The full hidden-coordinate envelope supplied by the complex disk-lattice
event: its centred mesh/energy contribution plus the restored hidden bias. -/
def initializationComplexDiskLatticeFullHiddenEnvelope
    (n : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound : ℝ) : ℝ :=
  nodeBound +
    (√energyBound * √(n : ℝ) * Real.exp R) * (2 * R / N) + biasBound

/-- The explicit full hidden-coordinate envelope is nonnegative under the
natural nonnegative node and hidden-bias thresholds. -/
theorem initializationComplexDiskLatticeFullHiddenEnvelope_nonneg
    (n : ℕ) (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound : ℝ)
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 ≤ nodeBound)
    (hbiasBound : 0 ≤ biasBound) :
    0 ≤ initializationComplexDiskLatticeFullHiddenEnvelope
      n R N nodeBound energyBound biasBound := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold initializationComplexDiskLatticeFullHiddenEnvelope
  positivity

/-- On the full hidden complex disk event, external bounds on one outer bias
and its outer-row `ℓ¹` norm yield the corresponding uniform outer-phase
envelope. -/
theorem initializationComplexDiskLatticeFullHiddenGoodEvent_complexOuterPhase_bound
    {n r : ℕ} (R nodeBound energyBound biasBound B W : ℝ) (N : ℕ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 ≤ nodeBound)
    (hbiasBound : 0 ≤ biasBound)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    (k : Fin n) (hbias : |(decodeInitialization z).1.outerBias k| ≤ B)
    (houter : (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤ W)
    (ζ : ℂ) (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterPhase (decodeInitialization z).1 (decodeInitialization z).2 k ζ‖ ≤
      B + W * initializationComplexDiskLatticeFullHiddenEnvelope
        n R N nodeBound energyBound biasBound := by
  have hH : 0 ≤ initializationComplexDiskLatticeFullHiddenEnvelope
      n R N nodeBound energyBound biasBound :=
    initializationComplexDiskLatticeFullHiddenEnvelope_nonneg
      n R N nodeBound energyBound biasBound hR hN hnodeBound hbiasBound
  apply norm_complexOuterPhase_le_of_norm_le
    (decodeInitialization z).1 (decodeInitialization z).2 k hH
  · intro w hw i
    simpa only [initializationComplexDiskLatticeFullHiddenEnvelope] using
      initializationComplexDiskLatticeFullHiddenGoodEvent_complexHiddenCoordinate_bound
        R nodeBound energyBound biasBound N hR hN hz i hw
  · exact hbias
  · exact houter
  · exact hζ

/-- The same full hidden disk event and external outer-row data give a
uniform complex outer-sine envelope. -/
theorem initializationComplexDiskLatticeFullHiddenGoodEvent_complexOuterFeature_bound
    {n r : ℕ} (R nodeBound energyBound biasBound B W : ℝ) (N : ℕ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 ≤ nodeBound)
    (hbiasBound : 0 ≤ biasBound)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    (k : Fin n) (hbias : |(decodeInitialization z).1.outerBias k| ≤ B)
    (houter : (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤ W)
    (ζ : ℂ) (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterFeature (decodeInitialization z).1 (decodeInitialization z).2 k ζ‖ ≤
      Real.exp (B + W * initializationComplexDiskLatticeFullHiddenEnvelope
        n R N nodeBound energyBound biasBound) := by
  have hH : 0 ≤ initializationComplexDiskLatticeFullHiddenEnvelope
      n R N nodeBound energyBound biasBound :=
    initializationComplexDiskLatticeFullHiddenEnvelope_nonneg
      n R N nodeBound energyBound biasBound hR hN hnodeBound hbiasBound
  apply norm_complexOuterFeature_le_exp_of_norm_le
    (decodeInitialization z).1 (decodeInitialization z).2 k hH
  · intro w hw i
    simpa only [initializationComplexDiskLatticeFullHiddenEnvelope] using
      initializationComplexDiskLatticeFullHiddenGoodEvent_complexHiddenCoordinate_bound
        R nodeBound energyBound biasBound N hR hN hz i hw
  · exact hbias
  · exact houter
  · exact hζ

/-- The corresponding full hidden disk envelope for one cosine--outer-weight
response column. -/
theorem initializationComplexDiskLatticeFullHiddenGoodEvent_complexOuterWeightCosineFeature_bound
    {n r : ℕ} (R nodeBound energyBound biasBound B W : ℝ) (N : ℕ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N) (hnodeBound : 0 ≤ nodeBound)
    (hbiasBound : 0 ≤ biasBound)
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    (k : Fin n) (i : Fin r)
    (hbias : |(decodeInitialization z).1.outerBias k| ≤ B)
    (houter : (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤ W)
    (ζ : ℂ) (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterWeightCosineFeature (decodeInitialization z).1
      (decodeInitialization z).2 k i ζ‖ ≤
      |(decodeInitialization z).1.outerWeight k i| *
        Real.exp (B + W * initializationComplexDiskLatticeFullHiddenEnvelope
          n R N nodeBound energyBound biasBound) := by
  have hH : 0 ≤ initializationComplexDiskLatticeFullHiddenEnvelope
      n R N nodeBound energyBound biasBound :=
    initializationComplexDiskLatticeFullHiddenEnvelope_nonneg
      n R N nodeBound energyBound biasBound hR hN hnodeBound hbiasBound
  apply norm_complexOuterWeightCosineFeature_le_exp_of_norm_le
    (decodeInitialization z).1 (decodeInitialization z).2 k i hH
  · intro w hw j
    simpa only [initializationComplexDiskLatticeFullHiddenEnvelope] using
      initializationComplexDiskLatticeFullHiddenGoodEvent_complexHiddenCoordinate_bound
        R nodeBound energyBound biasBound N hR hN hz j hw
  · exact hbias
  · exact houter
  · exact hζ

end

end MMNNTrain
