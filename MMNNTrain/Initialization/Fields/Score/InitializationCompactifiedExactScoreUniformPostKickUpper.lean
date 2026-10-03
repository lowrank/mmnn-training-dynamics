import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedExactScoreEndpointModulus
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryCompactifiedHiddenChordEnergy

/-!
# Uniform post-kick upper compactified chord bound

On full entry, the initialized residual and every hidden tangent coordinate have
deterministic pointwise envelopes.  Since every compactified inner-kernel chord is
bounded by one, these envelopes give a uniform upper bound for the literal exact
first-kick score.  The existing first-kick energy transfer then gives the upper
compactified-chord norm required by the manuscript shell.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The deterministic full-entry envelope for one coordinate of the exact compactified
score. -/
def fullEntryCompactifiedExactScoreCoordinateUpper
    (n : ℕ) (B A W : ℝ) (target : RealTrigPolynomial) : ℝ :=
  (B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)

/-- The corresponding Euclidean score-energy envelope, uniform over the compactified
endpoint square. -/
def fullEntryCompactifiedExactScoreEnergyUpper
    (n r : ℕ) (B A W : ℝ) (target : RealTrigPolynomial) : ℝ :=
  (r : ℝ) * (fullEntryCompactifiedExactScoreCoordinateUpper n B A W target) ^ 2

/-- Full entry uniformly bounds every coordinate of the literal exact compactified score. -/
theorem fullEntryEvent_abs_initialHiddenKickCompactifiedChordScore_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (x y : ℝ) (i : Fin r) :
    |initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i| ≤
      fullEntryCompactifiedExactScoreCoordinateUpper n B A W target := by
  let fixed := (decodeInitialization z).1
  let trainable := (decodeInitialization z).2
  let C := fullEntryCompactifiedExactScoreCoordinateUpper n B A W target
  have hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1 := by
    intro j
    exact abs_le.mpr
      ((fullEntryEvent_decoded_fixed_mem_compactUniformFixedBlock B A W H z hz).1 j)
  have hresidual (u : ℝ) :
      |residual fixed trainable target.eval u| ≤
        B + (n : ℝ) * A + target.coefficientSum := by
    simpa only [fixed, trainable] using
      fullEntryEvent_abs_decodedInitialization_residual_le B A W H hB hA z hz target u
  have htangent (u : ℝ) :
      |hiddenTangentCoefficient fixed trainable i u| ≤ (n : ℝ) * A * W := by
    simpa only [fixed, trainable] using
      fullEntryEvent_abs_hiddenTangentCoefficient_le_scalar B A W H hA hW z hz i u
  have hkernel (u : ℝ) : |innerKernelCompactifiedChord fixed x y u| ≤ 1 :=
    abs_innerKernelCompactifiedChord_le_one fixed (Nat.pos_of_ne_zero hn) hfrequency x y u
  have hweight_eq (u : ℝ) :
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target.eval u +
          initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) u
            (initializationOutputAmplitudeVector n r z)) *
        initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i u
          (initializationOutputAmplitudeVector n r z) =
      residual fixed trainable target.eval u * hiddenTangentCoefficient fixed trainable i u := by
    rw [← residual_decodeInitialization_eq_initialResidualOffset_add_amplitudeField,
      initialHiddenResponseLinearMap_apply_nonAmplitudeEnvironmentTuple]
  have hresidualUpper : 0 ≤ B + (n : ℝ) * A + target.coefficientSum :=
    add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg n) hA))
      target.coefficientSum_nonneg
  have htangentUpper : 0 ≤ (n : ℝ) * A * W :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hA) hW
  unfold initialHiddenKickCompactifiedChordScore initialHiddenKickScore
  simp_rw [hweight_eq]
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro u
  rw [abs_mul, abs_mul]
  dsimp only [C, fullEntryCompactifiedExactScoreCoordinateUpper]
  calc
    |residual fixed trainable target.eval u| *
          |hiddenTangentCoefficient fixed trainable i u| *
          |innerKernelCompactifiedChord fixed x y u| ≤
        ((B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W)) * 1 := by
      apply mul_le_mul
      · exact mul_le_mul (hresidual u) (htangent u) (abs_nonneg _) hresidualUpper
      · exact hkernel u
      · positivity
      · exact mul_nonneg hresidualUpper htangentUpper
    _ = (B + (n : ℝ) * A + target.coefficientSum) * ((n : ℝ) * A * W) := by ring

/-- Full entry gives the exact score-energy upper predicate simultaneously for every
compactified endpoint. -/
theorem fullEntryEvent_initialHiddenKickCompactifiedChordScoreEnergyAtMost_uniform
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (x y : ℝ) :
    initialHiddenKickCompactifiedChordScoreEnergyAtMost
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y
      (fullEntryCompactifiedExactScoreEnergyUpper n r B A W target) := by
  let C := fullEntryCompactifiedExactScoreCoordinateUpper n B A W target
  have hcoordinate (i : Fin r) :
      |initialHiddenKickCompactifiedChordScore
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i| ≤ C := by
    simpa only [C] using
      fullEntryEvent_abs_initialHiddenKickCompactifiedChordScore_le
        B A W H hB hA hW z hz target hn x y i
  change (∑ i, (initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2) ≤
    (r : ℝ) * C ^ 2
  calc
    (∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x y i) ^ 2) ≤
        ∑ _i : Fin r, C ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate i) 2
    _ = (r : ℝ) * C ^ 2 := by simp

/-- Uniform upper compactified-chord norm for the literal hidden curve after the first
kick. -/
def initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
    (n r : ℕ) (target : RealTrigPolynomial) (expansion upper : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ k : CompactifiedChordEndpoint,
    ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        (etaKick n r expansion)) k.1.1 k.1.2‖ ≤ upper}

/-- Membership also gives the manuscript's `sqrt r`-normalized upper chord bound. -/
theorem normalized_norm_hiddenCurveCompactifiedDividedDifference_le_of_mem_postKickUpper
    {n r : ℕ} (hr : r ≠ 0) {target : RealTrigPolynomial} {expansion upper : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) (k : CompactifiedChordEndpoint) :
    ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) k.1.1 k.1.2‖ / Real.sqrt (r : ℝ) ≤
      upper / Real.sqrt (r : ℝ) := by
  have hrpos : 0 < Real.sqrt (r : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hr))
  exact (div_le_div_iff_of_pos_right hrpos).2 (hz k)

/-- A common derivative envelope controls every initialized compactified
chord, including the diagonal, without bounding hidden weights entrywise. -/
theorem initializedCompactifiedChordNorm_le_of_derivativeBound
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ i x, x ∈ Set.Icc (-1 : ℝ) 1 →
      |deriv (hiddenCoordinate fixed trainable i) x| ≤ C)
    (k : CompactifiedChordEndpoint) :
    ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector fixed trainable
      k.1.1 k.1.2‖ ≤ Real.sqrt (r : ℝ) * C := by
  have hcoord (i : Fin r) :
      |hiddenCoordinateCompactifiedDividedDifference fixed trainable i k.1.1 k.1.2| ≤ C := by
    by_cases hxy : k.1.1 = k.1.2
    · simpa [hiddenCoordinateCompactifiedDividedDifference, hxy] using
        hderiv i k.1.1 k.2.1
    · rw [hiddenCoordinateCompactifiedDividedDifference, if_neg hxy, abs_div]
      apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).2
      exact Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ (hasDerivAt_hiddenCoordinate fixed trainable i x).differentiableAt)
        (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hderiv i x hx)
        (convex_Icc (-1 : ℝ) 1) k.2.2 k.2.1
  rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector]
  calc
    Real.sqrt (∑ i, (hiddenCurveCompactifiedDividedDifference fixed trainable
        k.1.1 k.1.2 i) ^ 2) ≤ Real.sqrt ((r : ℝ) * C ^ 2) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ _i : Fin r, C ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) hC).2 (hcoord i)
        _ = _ := by simp
    _ = Real.sqrt (r : ℝ) * C := by
      rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq hC]

/-- Transfer separately controlled initialized chords and exact-score norms
to the literal first kick, without an entrywise hidden-weight loss. -/
theorem postFirstKickCompactifiedChordUniformNormUpper_of_initial_and_score
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (expansion initialUpper scoreUpper : ℝ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1)
    (hinitial : ∀ k : CompactifiedChordEndpoint,
      ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 k.1.1 k.1.2‖ ≤ initialUpper)
    (hscore : ∀ k : CompactifiedChordEndpoint,
      ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        k.1.1 k.1.2‖ ≤ scoreUpper) :
    z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target expansion
      (initialUpper + Real.sqrt (r : ℝ) * |expansion| * scoreUpper) := by
  intro k
  rw [initializationPostFirstKickHiddenCurveCompactifiedDividedDifferenceEuclideanVector_eq
    z target.continuous_eval hn expansion k.1.1 k.1.2 hfrequency]
  refine (norm_add_le _ _).trans (add_le_add (hinitial k) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hscore k)
    (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))

/-- A uniform exact-score energy cap gives the corresponding actual post-kick
chord cap. This accepts the sharp H10 estimate as well as the entrywise cap. -/
theorem fullEntryEvent_postFirstKickCompactifiedChordUniformNormUpper_of_scoreEnergy
    {n r : ℕ} {B A W H : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (expansion q : ℝ)
    (hscore : ∀ k : CompactifiedChordEndpoint,
      initialHiddenKickCompactifiedChordScoreEnergyAtMost
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        k.1.1 k.1.2 q) :
    z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target expansion
      (Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2) +
        Real.sqrt (r : ℝ) * |expansion| * Real.sqrt q) := by
  intro k
  have henergy := fullEntryEvent_compactifiedScoreEnergy_upper
    B A W H z hz target.continuous_eval hn expansion k.1.1 k.1.2 q (hscore k)
  rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector]
  exact (Real.sqrt_le_sqrt henergy).trans_eq
    (Real.sqrt_sq (by positivity))

/-- Full entry lies in the uniform upper post-kick chord event with the explicit exact-score
envelope. -/
theorem fullEntryEvent_subset_postFirstKickCompactifiedChordUniformNormUpperEvent
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (expansion : ℝ) :
    fullEntryEvent n r B A W H ⊆
      initializationPostFirstKickCompactifiedChordUniformNormUpperEvent n r target expansion
        (Real.sqrt ((r : ℝ) * ((n : ℝ) * H) ^ 2) +
          Real.sqrt (r : ℝ) * |expansion| *
            Real.sqrt (fullEntryCompactifiedExactScoreEnergyUpper n r B A W target)) := by

  intro z hz
  apply fullEntryEvent_postFirstKickCompactifiedChordUniformNormUpper_of_scoreEnergy
    hz target hn expansion
  intro k
  exact fullEntryEvent_initialHiddenKickCompactifiedChordScoreEnergyAtMost_uniform
    B A W H hB hA hW z hz target hn k.1.1 k.1.2

end

end MMNNTrain
