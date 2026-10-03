import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeHilbertTaylorTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryEvent
import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreHilbertApproximation

/-!
Deterministic coefficient-event control of the direct initialized Hilbert
Taylor tail.  The bound is intentionally a finite ordered-partition envelope:
it removes all random coefficients without introducing a new Sobolev API.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A coefficient-uniform envelope for one outer-phase derivative. -/
def entryOuterPhaseDerivativeEnvelope (n r : ℕ) (W H : ℝ) (m : ℕ) : ℝ :=
  (r : ℝ) * W * ((n : ℝ) * H * (2 : ℝ) ^ m)

/-- The coefficient-uniform outer-phase envelope is nonnegative under
nonnegative coordinate thresholds. -/
theorem entryOuterPhaseDerivativeEnvelope_nonneg (n r : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (m : ℕ) :
    0 ≤ entryOuterPhaseDerivativeEnvelope n r W H m := by
  unfold entryOuterPhaseDerivativeEnvelope
  positivity

private theorem abs_two_mul_pow_le_two_pow {u : ℝ} (hu : |u| ≤ 1) (m : ℕ) :
    |2 * u| ^ m ≤ (2 : ℝ) ^ m := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    (2 * |u|) ^ m ≤ (2 * 1) ^ m :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hu (by norm_num)) m
    _ = (2 : ℝ) ^ m := by norm_num

/-- Uniform coordinate bounds imply the coefficient-uniform bound for every
actual outer-phase derivative envelope. -/
theorem outerPhaseDerivativeEnvelope_le_entryOuterPhaseDerivativeEnvelope
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    {W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (houter : ∀ k i, |fixed.outerWeight k i| ≤ W)
    (hhidden : ∀ i j, |trainable.hiddenWeight i j| ≤ H)
    (k : Fin n) (m : ℕ) :
    outerPhaseDerivativeEnvelope fixed trainable k m ≤
      entryOuterPhaseDerivativeEnvelope n r W H m := by
  unfold outerPhaseDerivativeEnvelope entryOuterPhaseDerivativeEnvelope
  calc
    (∑ i, |fixed.outerWeight k i| *
        ∑ j, |trainable.hiddenWeight i j| * |2 * fixed.innerFrequency j| ^ m) ≤
        ∑ i, W * ∑ j, H * (2 : ℝ) ^ m := by
      apply Finset.sum_le_sum
      intro i _
      have hinner_nonneg : 0 ≤ ∑ j, |trainable.hiddenWeight i j| *
          |2 * fixed.innerFrequency j| ^ m :=
        Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (by positivity)
      apply mul_le_mul (houter k i)
        (Finset.sum_le_sum fun j _ =>
          mul_le_mul (hhidden i j) (abs_two_mul_pow_le_two_pow (hfrequency j) m)
            (by positivity) hH)
        hinner_nonneg hW
    _ = (r : ℝ) * W * ((n : ℝ) * H * (2 : ℝ) ^ m) := by
      simp
      ring

/-- Apply the phase bound termwise to the ordered-partition envelope for an
outer sine feature. -/
def entryOuterFeatureDerivativeEnvelope (n r : ℕ) (W H : ℝ) (m : ℕ) : ℝ :=
  ∑ c : OrderedFinpartition m, ∏ j,
    entryOuterPhaseDerivativeEnvelope n r W H (c.partSize j)

/-- The coefficient-uniform outer-feature envelope is nonnegative. -/
theorem entryOuterFeatureDerivativeEnvelope_nonneg (n r : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H) (m : ℕ) :
    0 ≤ entryOuterFeatureDerivativeEnvelope n r W H m := by
  unfold entryOuterFeatureDerivativeEnvelope
  exact Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun j _ =>
    entryOuterPhaseDerivativeEnvelope_nonneg n r hW hH (c.partSize j)

/-- Uniform coordinate bounds control every actual outer-feature derivative
envelope by a deterministic finite ordered-partition expression. -/
theorem outerFeatureDerivativeEnvelope_le_entryOuterFeatureDerivativeEnvelope
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    {W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (houter : ∀ k i, |fixed.outerWeight k i| ≤ W)
    (hhidden : ∀ i j, |trainable.hiddenWeight i j| ≤ H)
    (k : Fin n) (m : ℕ) :
    outerFeatureDerivativeEnvelope fixed trainable k m ≤
      entryOuterFeatureDerivativeEnvelope n r W H m := by
  unfold outerFeatureDerivativeEnvelope entryOuterFeatureDerivativeEnvelope
  apply Finset.sum_le_sum
  intro c _
  refine Finset.prod_le_prod (fun j _ =>
    outerPhaseDerivativeEnvelope_nonneg fixed trainable k (c.partSize j)) ?_
  intro j _
  exact outerPhaseDerivativeEnvelope_le_entryOuterPhaseDerivativeEnvelope
    fixed trainable hW hH hfrequency houter hhidden k (c.partSize j)

/-- The deterministic output-plus-response Taylor-tail scalar after replacing
all initialized random coefficients by their full-entry thresholds. -/
def entryInitializedAmplitudeTaylorTailEnvelope (n r : ℕ)
    (A W H : ℝ) (M : ℕ) : ℝ :=
  (∑ _k : Fin n, A *
    (entryOuterFeatureDerivativeEnvelope n r W H (M + 1) / M.factorial)) +
  ∑ _i : Fin r, ∑ _k : Fin n, A *
    (W * entryOuterFeatureDerivativeEnvelope n r W H (M + 1) / M.factorial)

/-- On the pre-existing full entry event, the actual initialized Hilbert
Taylor tail is bounded by a deterministic threshold-only envelope. -/
theorem fullEntryEvent_norm_sub_initialAmplitudeL2HilbertLinearMap_initializedAmplitudeTaylorHilbertCandidate_le
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) :
    ‖initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) -
        initializedAmplitudeTaylorHilbertCandidate z M‖ ≤
      entryInitializedAmplitudeTaylorTailEnvelope n r A W H M := by
  have hfixed := fullEntryEvent_decoded_fixed_mem_compactUniformFixedBlock
    B A W H z hz
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    intro j
    exact abs_le.mpr (hfixed.1 j)
  have houter := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz
  have hhidden : ∀ i j, |(decodeInitialization z).2.hiddenWeight i j| ≤ H := by
    intro i j
    exact le_of_lt ((fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz).2.2 i j)
  have hamplitude : ∀ k, |(initializationOutputAmplitudeVector n r z) k| ≤ A := by
    intro k
    simpa only [initializationOutputAmplitudeVector, decodeInitialization_outputAmplitude] using
      (fullEntryEvent_decoded_outputBlock_bounds B A W H z hz).2 k
  have hfeature (k : Fin n) :
      outerFeatureDerivativeEnvelope (decodeInitialization z).1
        (decodeInitialization z).2 k (M + 1) ≤
        entryOuterFeatureDerivativeEnvelope n r W H (M + 1) :=
    outerFeatureDerivativeEnvelope_le_entryOuterFeatureDerivativeEnvelope
      (decodeInitialization z).1 (decodeInitialization z).2 hW hH hfrequency houter hhidden
      k (M + 1)
  have hfactorial : 0 ≤ (M.factorial : ℝ) := by positivity
  refine (norm_sub_initialAmplitudeL2HilbertLinearMap_initializedAmplitudeTaylorHilbertCandidate_le
    z M).trans ?_
  unfold entryInitializedAmplitudeTaylorTailEnvelope
  apply add_le_add
  · apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul (hamplitude k)
      (div_le_div_of_nonneg_right (hfeature k) hfactorial)
      (div_nonneg
        (outerFeatureDerivativeEnvelope_nonneg (decodeInitialization z).1
          (decodeInitialization z).2 k (M + 1)) (by positivity)) hA
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro k _
    have hresponse :
        outerWeightCosineDerivativeEnvelope (decodeInitialization z).1
          (decodeInitialization z).2 k i (M + 1) ≤
        W * entryOuterFeatureDerivativeEnvelope n r W H (M + 1) := by
      unfold outerWeightCosineDerivativeEnvelope
      exact mul_le_mul (houter k i) (hfeature k)
        (outerFeatureDerivativeEnvelope_nonneg (decodeInitialization z).1
          (decodeInitialization z).2 k (M + 1)) hW
    apply mul_le_mul (hamplitude k)
      (div_le_div_of_nonneg_right hresponse hfactorial)
      (div_nonneg
        (outerWeightCosineDerivativeEnvelope_nonneg (decodeInitialization z).1
          (decodeInitialization z).2 k i (M + 1)) (by positivity)) hA

/-- On the full entry event, the actual finite shifted-Legendre Hilbert
projection has the same deterministic Taylor-tail bound as its explicit
polynomial candidate. -/
theorem fullEntryEvent_norm_sub_initialAmplitudeL2HilbertStarProjection_le
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (M : ℕ) :
    ‖initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) -
        shiftedLegendreL2HilbertStarProjection r M
          (initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
            (initializationOutputAmplitudeVector n r z))‖ ≤
      entryInitializedAmplitudeTaylorTailEnvelope n r A W H M := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  let _ : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
    FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)
  change ‖initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) -
        (shiftedLegendreL2HilbertSubspace r M).starProjection
          (initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
            (initializationOutputAmplitudeVector n r z))‖ ≤ _
  calc
    ‖initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
        (initializationOutputAmplitudeVector n r z) -
        (shiftedLegendreL2HilbertSubspace r M).starProjection
          (initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
            (initializationOutputAmplitudeVector n r z))‖ ≤
        ‖initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
          (initializationOutputAmplitudeVector n r z) -
          initializedAmplitudeTaylorHilbertCandidate z M‖ := by
      simpa only [initializedAmplitudeTaylorHilbertCandidate] using
        (norm_sub_shiftedLegendreL2HilbertStarProjection_le_polynomialCandidate
          (initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
            (initializationOutputAmplitudeVector n r z))
          (initializedAmplitudeTaylorPolynomialCandidate z M)
          (initializedAmplitudeTaylorPolynomialCandidate_mem_degreeLE z M))
    _ ≤ entryInitializedAmplitudeTaylorTailEnvelope n r A W H M :=
      fullEntryEvent_norm_sub_initialAmplitudeL2HilbertLinearMap_initializedAmplitudeTaylorHilbertCandidate_le
        B A W H hA hW hH z hz M

/-- The concrete sample event on which the actual finite Hilbert projection
has the deterministic Taylor-tail envelope. -/
def initializedAmplitudeL2TaylorTailGoodEvent (n r : ℕ)
    (A W H : ℝ) (M : ℕ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ‖initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
      (initializationOutputAmplitudeVector n r z) -
      shiftedLegendreL2HilbertStarProjection r M
        (initialAmplitudeL2HilbertLinearMap (nonAmplitudeEnvironmentTuple n r z)
          (initializationOutputAmplitudeVector n r z))‖ ≤
    entryInitializedAmplitudeTaylorTailEnvelope n r A W H M}

/-- Full entry is contained in the concrete projected Taylor-tail event. -/
theorem fullEntryEvent_subset_initializedAmplitudeL2TaylorTailGoodEvent
    {n r : ℕ} (B A W H : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (M : ℕ) :
    fullEntryEvent n r B A W H ⊆
      initializedAmplitudeL2TaylorTailGoodEvent n r A W H M := by
  intro z hz
  exact fullEntryEvent_norm_sub_initialAmplitudeL2HilbertStarProjection_le
    B A W H hA hW hH z hz M

/-- The pre-existing finite Gaussian-union probability lower bound transfers
to the concrete normalized-`L²` projected Taylor-tail event. -/
theorem initialization_initializedAmplitudeL2TaylorTailGoodEvent_measure_lower_bound
    (n r : ℕ) {B A W H : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (M : ℕ) :
    1 -
      (((2 * Real.exp (-B ^ 2 / (2 * (trainableVariance n : ℝ)) ) +
          ∑ _k : Fin n, 2 * Real.exp (-A ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ∑ _k : Fin n, ∑ _i : Fin r,
          2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      (2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))) +
        (∑ _i : Fin r, 2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ)))) +
        ∑ _i : Fin r, ∑ _j : Fin n,
          2 * Real.exp (-H ^ 2 / (2 * (trainableVariance n : ℝ))))) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializedAmplitudeL2TaylorTailGoodEvent n r A W H M) :=
  (initialization_fullEntry_measure_lower_bound n r hB hA hW hH).trans
    (measureReal_mono
      (fullEntryEvent_subset_initializedAmplitudeL2TaylorTailGoodEvent
        B A W H hA hW hH M))

end

end MMNNTrain
