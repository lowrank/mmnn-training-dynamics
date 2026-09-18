import MMNNTrain.InitializationCompactifiedChordQuadraticRemainder
import MMNNTrain.InitializationFullEntryEvent

/-!
Frozen-environment amplitude bounds for the compactified quadratic score
remainder.

Unlike the full-entry specialization, these estimates keep the non-amplitude
environment and the output-amplitude vector separate.  This is exactly the
form required after conditioning on the environment and restricting the
Gaussian amplitude sample to a tail-complement event.
-/

namespace MMNNTrain

noncomputable section

/-- If every output amplitude is at most `A` and every frozen outer weight is
at most `W`, then a compactified quadratic-score coordinate is at most
`n² A² W`.  The fixed block supplies only the unit-frequency hypothesis. -/
theorem abs_initialHiddenKickCompactifiedChordQuadraticRemainder_le_of_amplitude_bound
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y A W : ℝ) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (hA : 0 ≤ A) (hweight : ∀ l i, |initialOuterWeightFromEnvironment e l i| ≤ W)
    (i : Fin r) (a : Fin n → ℝ) (hamplitude : ∀ k, |a k| ≤ A) :
    |initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a| ≤
      (n : ℝ) ^ 2 * A ^ 2 * W := by
  have hsum : (∑ k, |a k|) ≤ (n : ℝ) * A := by
    calc
      (∑ k, |a k|) ≤ ∑ _k : Fin n, A := by
        apply Finset.sum_le_sum
        intro k _
        exact hamplitude k
      _ = (n : ℝ) * A := by simp
  have hweighted : (∑ l, |a l| * |initialOuterWeightFromEnvironment e l i|) ≤
      (n : ℝ) * A * W := by
    calc
      (∑ l, |a l| * |initialOuterWeightFromEnvironment e l i|) ≤
          ∑ _l : Fin n, A * W := by
        apply Finset.sum_le_sum
        intro l _
        exact mul_le_mul (hamplitude l) (hweight l i) (abs_nonneg _) hA
      _ = (n : ℝ) * A * W := by simp
  calc
    |initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a| ≤
        (∑ k, |a k|) * ∑ l, |a l| * |initialOuterWeightFromEnvironment e l i| :=
      abs_initialHiddenKickCompactifiedChordQuadraticRemainder_le
        hn e fixed x y hfrequency i a
    _ ≤ ((n : ℝ) * A) * ((n : ℝ) * A * W) := by
      apply mul_le_mul hsum hweighted
      · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      · exact mul_nonneg (by positivity) hA
    _ = (n : ℝ) ^ 2 * A ^ 2 * W := by ring

/-- The frozen-environment coordinate estimate has the corresponding full
row Euclidean energy envelope. -/
theorem sum_sq_initialHiddenKickCompactifiedChordQuadraticRemainder_le_of_amplitude_bound
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y A W : ℝ) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (hA : 0 ≤ A) (hweight : ∀ l i, |initialOuterWeightFromEnvironment e l i| ≤ W)
    (a : Fin n → ℝ) (hamplitude : ∀ k, |a k| ≤ A) :
    (∑ i, (initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a) ^ 2) ≤
      (r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2 := by
  calc
    (∑ i, (initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a) ^ 2) ≤
        ∑ _i : Fin r, ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hcoordinate :=
        abs_initialHiddenKickCompactifiedChordQuadraticRemainder_le_of_amplitude_bound
          hn e fixed x y A W hfrequency hA hweight i a hamplitude
      have hbound_nonneg : 0 ≤ (n : ℝ) ^ 2 * A ^ 2 * W :=
        (abs_nonneg _).trans hcoordinate
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hbound_nonneg).mpr hcoordinate
    _ = (r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2 := by simp

/-- On a full-entry frozen environment, the same quadratic-remainder bound
holds for any sample outside the output-amplitude tail, not just for the
particular amplitude used to define that environment. -/
theorem
    fullEntryEvent_sum_sq_compactifiedRemainder_le_of_not_mem_allOutputTail
    {n r : ℕ} (hn : 0 < n) (B A W H : ℝ) (hA : 0 ≤ A)
    (z ζ : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (hζ : ζ ∉ allOutputAmplitudeAbsTailEvent n r A) (x y : ℝ) :
    (∑ i, (initialHiddenKickCompactifiedChordQuadraticRemainder
      (nonAmplitudeEnvironmentTuple n r z) (decodeInitialization z).1 x y i
      (initializationOutputAmplitudeVector n r ζ)) ^ 2) ≤
      (r : ℝ) * ((n : ℝ) ^ 2 * A ^ 2 * W) ^ 2 := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)
  have hweight : ∀ l i,
      |initialOuterWeightFromEnvironment (nonAmplitudeEnvironmentTuple n r z) l i| ≤ W := by
    intro l i
    rw [initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple]
    exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz l i
  have hamplitude : ∀ k, |initializationOutputAmplitudeVector n r ζ k| ≤ A := by
    intro k
    apply le_of_lt
    apply lt_of_not_ge
    intro hk
    apply hζ
    exact (mem_allOutputAmplitudeAbsTailEvent_iff n r A ζ).2 ⟨k, hk⟩
  exact sum_sq_initialHiddenKickCompactifiedChordQuadraticRemainder_le_of_amplitude_bound
    hn (nonAmplitudeEnvironmentTuple n r z) (decodeInitialization z).1 x y A W hfrequency hA
    hweight (initializationOutputAmplitudeVector n r ζ) hamplitude

end

end MMNNTrain
