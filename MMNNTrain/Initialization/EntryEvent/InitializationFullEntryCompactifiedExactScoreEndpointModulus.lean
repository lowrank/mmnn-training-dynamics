import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordScoreEnergySplice
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryBounds
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedFiniteNet
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryTangentBounds
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChordEndpointMesh
import MMNNTrain.Model.Target.NormalizedIntegralBounds

/-!
An explicit endpoint modulus for the literal nonlinear compactified score.

Unlike a continuity-only argument, this records the quantitative constant
needed by a finite endpoint net.  On full entry, the score integrand is the
initialized residual times the initialized hidden tangent coefficient.  Their
respective envelopes, together with the compactified kernel's endpoint
modulus, give the result directly, including the diagonal chart.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- On full entry, one coordinate of the exact compactified score is
Lipschitz in the two endpoints with the explicit `ell¹` modulus. -/
theorem fullEntryEvent_abs_initialHiddenKickCompactifiedChordScore_sub_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : 0 < n) (x y x' y' : ℝ) (i : Fin r) :
    |initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i -
      initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x' y' i| ≤
      (B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W) *
        (|x - x'| + |y - y'|) := by
  let fixed := (decodeInitialization z).1
  let trainable := (decodeInitialization z).2
  let residualWeight : ℝ → ℝ := fun u ↦
    residual fixed trainable target.eval u * hiddenTangentCoefficient fixed trainable i u
  let chord : ℝ → ℝ := innerKernelCompactifiedChord fixed x y
  let chord' : ℝ → ℝ := innerKernelCompactifiedChord fixed x' y'
  have hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1 := by
    intro j
    exact abs_le.mpr
      ((fullEntryEvent_decoded_fixed_mem_compactUniformFixedBlock B A W H z hz).1 j)
  have hcontinuousWeight : Continuous residualWeight :=
    (continuous_residual fixed trainable target.continuous_eval).mul
      (continuous_hiddenTangentCoefficient fixed trainable i)
  have hint : Integrable (fun u ↦ residualWeight u * chord u) normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact (hcontinuousWeight.mul
      (continuous_innerKernelCompactifiedChord_right fixed x y)).integrableOn_Icc.smul_measure
      (by norm_num)
  have hint' : Integrable (fun u ↦ residualWeight u * chord' u) normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact (hcontinuousWeight.mul
      (continuous_innerKernelCompactifiedChord_right fixed x' y')).integrableOn_Icc.smul_measure
      (by norm_num)
  have hresidual (u : ℝ) :
      |residual fixed trainable target.eval u| ≤
        B + (n : ℝ) * A + target.coefficientSum := by
    simpa only [fixed, trainable] using
      fullEntryEvent_abs_decodedInitialization_residual_le B A W H hB hA z hz target u
  have htangent (u : ℝ) :
      |hiddenTangentCoefficient fixed trainable i u| ≤ (n : ℝ) * A * W := by
    simpa only [fixed, trainable] using
      fullEntryEvent_abs_hiddenTangentCoefficient_le_scalar B A W H hA hW z hz i u
  have hkernel (u : ℝ) : |chord u - chord' u| ≤ |x - x'| + |y - y'| := by
    exact abs_innerKernelCompactifiedChord_sub_le_of_abs_innerFrequency_le_one
      fixed hn x y x' y' u hfrequency
  have hweight_eq (u : ℝ) :
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target.eval u +
          initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) u
            (initializationOutputAmplitudeVector n r z)) *
        initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i u
          (initializationOutputAmplitudeVector n r z) = residualWeight u := by
    rw [← residual_decodeInitialization_eq_initialResidualOffset_add_amplitudeField,
      initialHiddenResponseLinearMap_apply_nonAmplitudeEnvironmentTuple]
  unfold initialHiddenKickCompactifiedChordScore initialHiddenKickScore
  simp_rw [hweight_eq]
  change |(∫ u, residualWeight u * chord u ∂normalizedIntervalMeasure) -
    ∫ u, residualWeight u * chord' u ∂normalizedIntervalMeasure| ≤ _
  rw [← integral_sub hint hint']
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro u
  have hresidualBound : 0 ≤ B + (n : ℝ) * A + target.coefficientSum :=
    add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg n) hA))
      target.coefficientSum_nonneg
  have htangentBound : 0 ≤ (n : ℝ) * A * W :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hA) hW
  rw [show residualWeight u * chord u - residualWeight u * chord' u =
      residualWeight u * (chord u - chord' u) by ring, abs_mul]
  calc
    |residualWeight u| * |chord u - chord' u| =
        (|residual fixed trainable target.eval u| *
          |hiddenTangentCoefficient fixed trainable i u|) * |chord u - chord' u| := by
      simp only [residualWeight, abs_mul]
    _ ≤ ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) *
          (|x - x'| + |y - y'|) := by
      apply mul_le_mul
      · exact mul_le_mul (hresidual u) (htangent u) (abs_nonneg _) hresidualBound
      · exact hkernel u
      · exact abs_nonneg _
      · exact mul_nonneg hresidualBound htangentBound
    _ = _ := by ring

/-- Euclidean-row form of the exact endpoint modulus. -/
theorem fullEntryEvent_norm_initialHiddenKickCompactifiedChordScoreEuclideanVector_sub_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : 0 < n) (x y x' y' : ℝ) :
    ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y -
      initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x' y'‖ ≤
      Real.sqrt (r : ℝ) *
        ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) *
          (|x - x'| + |y - y'|) := by
  let C := (B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)
  let d := |x - x'| + |y - y'|
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg
      (add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg n) hA))
        target.coefficientSum_nonneg)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hA) hW)
  have hd : 0 ≤ d := by
    dsimp only [d]
    positivity
  have hcoordinate (i : Fin r) :
      |(initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y -
        initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x' y') i| ≤
        C * d := by
    change |initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i -
      initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x' y' i| ≤ C * d
    simpa only [C, d] using fullEntryEvent_abs_initialHiddenKickCompactifiedChordScore_sub_le
        B A W H hB hA hW z hz target hn x y x' y' i
  have hnormsq :
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y -
        initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x' y'‖ ^ 2 ≤
        (r : ℝ) * (C * d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i, ‖(initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y -
        initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x' y') i‖ ^ 2 ≤
          ∑ _i : Fin r, (C * d) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate i) 2
      _ = (r : ℝ) * (C * d) ^ 2 := by simp [mul_comm]
  have hright : 0 ≤ Real.sqrt (r : ℝ) * C * d := by positivity
  have hsqrt : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg r)
  change _ ≤ Real.sqrt (r : ℝ) * C * d
  nlinarith [norm_nonneg
    (initialHiddenKickCompactifiedChordScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y -
    initialHiddenKickCompactifiedChordScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x' y')]

/-- Consequently the explicit endpoint grid is a quantitative finite net for
the literal exact score itself on full entry. -/
theorem fullEntryEvent_compactifiedChordEndpointGrid_exactScore_cover
    {n r N : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : 0 < n) (hN : 0 < N) :
    ∀ k : CompactifiedChordEndpoint,
      ∃ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
        ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
            (nonAmplitudeEnvironmentTuple n r z) target.eval
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 k.1.1 k.1.2 -
          initialHiddenKickCompactifiedChordScoreEuclideanVector
            (nonAmplitudeEnvironmentTuple n r z) target.eval
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 p.1.1 p.1.2‖ ≤
          Real.sqrt (r : ℝ) *
            ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) *
              (4 / N) := by
  intro k
  rcases compactifiedChordEndpointGrid_covers hN k.1.1 k.2.1 k.1.2 k.2.2 with
    ⟨q, hq, hq₁, hq₂, hqdist⟩
  refine ⟨⟨q, hq⟩, ?_⟩
  have hfactor : 0 ≤ Real.sqrt (r : ℝ) *
      ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg
        (add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg n) hA))
          target.coefficientSum_nonneg)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hA) hW))
  exact (fullEntryEvent_norm_initialHiddenKickCompactifiedChordScoreEuclideanVector_sub_le
    B A W H hB hA hW z hz target hn k.1.1 k.1.2 q.1 q.2).trans
      (mul_le_mul_of_nonneg_left hqdist hfactor)

/-- Deterministic event form of the exact-score finite-net reduction.  Thus
fixed-grid small-ball tails can be union-bounded after inflating the radius by
the displayed endpoint modulus. -/
theorem fullEntryEvent_inter_exists_compactifiedChordEndpoint_exactScore_small_subset_iUnion_grid
    {n r N : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (target : RealTrigPolynomial) (hn : 0 < n) (hN : 0 < N) (u : ℝ) :
    fullEntryEvent n r B A W H ∩
        {z | ∃ k : CompactifiedChordEndpoint,
          ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
            (nonAmplitudeEnvironmentTuple n r z) target.eval
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
              k.1.1 k.1.2‖ ≤ u} ⊆
      ⋃ p : {q : ℝ × ℝ // q ∈ compactifiedChordEndpointGrid N},
        {z | ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
            p.1.1 p.1.2‖ ≤
          u + Real.sqrt (r : ℝ) *
            ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) *
              (4 / N)} := by
  intro z hz
  rcases hz with ⟨hentry, k, hk⟩
  rcases fullEntryEvent_compactifiedChordEndpointGrid_exactScore_cover
      B A W H hB hA hW z hentry target hn hN k with ⟨p, hp⟩
  refine Set.mem_iUnion.2 ⟨p, ?_⟩
  let score := initialHiddenKickCompactifiedChordScoreEuclideanVector
    (nonAmplitudeEnvironmentTuple n r z) target.eval
    (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
  calc
    ‖score p.1.1 p.1.2‖ =
        ‖(score p.1.1 p.1.2 - score k.1.1 k.1.2) + score k.1.1 k.1.2‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖score p.1.1 p.1.2 - score k.1.1 k.1.2‖ + ‖score k.1.1 k.1.2‖ :=
      norm_add_le _ _
    _ = ‖score k.1.1 k.1.2 - score p.1.1 p.1.2‖ + ‖score k.1.1 k.1.2‖ := by
      rw [norm_sub_rev]
    _ ≤ Real.sqrt (r : ℝ) *
          ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) *
            (4 / N) + u := add_le_add hp hk
    _ = u + Real.sqrt (r : ℝ) *
          ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) *
            (4 / N) := by ring

end

end MMNNTrain
