import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedQuadraticRemainderL2Bound
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10L2Bridge
import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorH10StrictComplementFiberMarkovTail

/-!
Source-`L²` consequences of the native direct-Taylor `H^10` complement tail.

The direct tail controls a full finite jet field.  Its zeroth projection is
contractive, so it also controls the literal source field used by both the
linear and quadratic compactified-score terms.  This file makes that passage
explicit without introducing a coefficientwise `ell¹` loss.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Every exposed direct-Taylor strict-complement fiber inherits the
rank-effective tail for its literal joint source `L²` field. -/
theorem initialization_directTaylorH10StrictComplement_sourceL2_fiber_markov_tail
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ) (hM : 10 ≤ M)
    (htau : 0 ≤ tau) {radius : ℝ} (hradius : 0 < radius) :
    initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high)
      {u | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e u‖} ≤
      ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) ^ 2 /
          radius ^ 2) := by
  let A : Set (InitialAmplitudeEuclideanSpace n) :=
    {u | radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e u‖}
  let B : Set (InitialAmplitudeEuclideanSpace n) :=
    {u | radius ≤
      ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM u‖}
  have hsubset : A ⊆ B := by
    intro u hu
    exact hu.trans (norm_sourceInitialAmplitudeL2HilbertEuclidean_le_fullH10 e M hM u)
  change
    initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high) A ≤ _
  calc
    initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high) A ≤
        initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high) B :=
      measure_mono hsubset
    _ ≤ ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) ^ 2 /
          radius ^ 2) :=
      initialization_directTaylorH10StrictComplement_fiber_markov_tail
        hn e high tau hM htau hradius

/-- The exact compactified score is stable under a direct-Taylor complement
at the native tail scale, provided the frozen high block has its stated source
`L²` radius. -/
theorem abs_initialHiddenKickCompactifiedChordScore_add_sub_le_of_fullH10_and_sourceL2_high
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (aHigh aComplement : Fin n → ℝ) (D H E : ℝ) (htarget : Continuous target)
    (hD : ‖initialResidualOffsetL2 e target htarget‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aHigh))‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))‖ ≤ E) :
    |initialHiddenKickCompactifiedChordScore e target (aHigh + aComplement) fixed x y i -
        initialHiddenKickCompactifiedChordScore e target aHigh fixed x y i| ≤
      E * (D + 2 * H + E) := by
  have hEsource : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))‖ ≤ E :=
    (norm_sourceInitialAmplitudeL2HilbertEuclidean_le_fullH10 e M hM
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))).trans hE
  exact abs_initialHiddenKickCompactifiedChordScore_add_sub_le_of_sourceL2_bounds
    hn e target fixed x y hfrequency i aHigh aComplement D H E htarget hD hH hEsource

/-- Standardizing the physical amplitude associated with a Euclidean source
coordinate recovers that coordinate. -/
theorem standardized_physicalInitialAmplitudeOfEuclidean_eq {n : ℕ} (hn : n ≠ 0)
    (xi : InitialAmplitudeEuclideanSpace n) :
    (EuclideanSpace.equiv (Fin n) ℝ).symm
      (Real.sqrt (n : ℝ) • physicalInitialAmplitudeOfEuclidean xi) = xi := by
  have hpos : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  unfold physicalInitialAmplitudeOfEuclidean
  rw [smul_smul, mul_inv_cancel₀ hsqrt]
  simp

/-- A frozen high source block with radius `H` and a direct-Taylor complement
with source radius `E` have the stated conditional compactified-score tail.
The result is pointwise in the compactified source chart; no covariance margin
or stopped-dynamics conclusion is asserted. -/
theorem initialization_directTaylorH10StrictComplement_compactified_score_fiber_tail
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ) (hM : 10 ≤ M)
    (htau : 0 ≤ tau) (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (D H E : ℝ) (htarget : Continuous target)
    (hD : ‖initialResidualOffsetL2 e target htarget‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e high‖ ≤ H)
    (hE : 0 < E) :
    initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high)
      {u | E * (D + 2 * H + E) <
        |initialHiddenKickCompactifiedChordScore e target
            (physicalInitialAmplitudeOfEuclidean high + physicalInitialAmplitudeOfEuclidean u)
            fixed x y i -
          initialHiddenKickCompactifiedChordScore e target
            (physicalInitialAmplitudeOfEuclidean high) fixed x y i|} ≤
      ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) ^ 2 /
          E ^ 2) := by
  let A : Set (InitialAmplitudeEuclideanSpace n) :=
    {u | E * (D + 2 * H + E) <
      |initialHiddenKickCompactifiedChordScore e target
          (physicalInitialAmplitudeOfEuclidean high + physicalInitialAmplitudeOfEuclidean u)
          fixed x y i -
        initialHiddenKickCompactifiedChordScore e target
          (physicalInitialAmplitudeOfEuclidean high) fixed x y i|}
  let B : Set (InitialAmplitudeEuclideanSpace n) :=
    {u | E ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e u‖}
  have hsourceHigh : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm
        (Real.sqrt (n : ℝ) • physicalInitialAmplitudeOfEuclidean high))‖ ≤ H := by
    rw [standardized_physicalInitialAmplitudeOfEuclidean_eq hn high]
    exact hH
  have hsubset : A ⊆ B := by
    intro u hu
    by_contra huB
    have hsourceComplement : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm
          (Real.sqrt (n : ℝ) • physicalInitialAmplitudeOfEuclidean u))‖ ≤ E := by
      rw [standardized_physicalInitialAmplitudeOfEuclidean_eq hn u]
      exact le_of_not_ge huB
    have hscore := abs_initialHiddenKickCompactifiedChordScore_add_sub_le_of_sourceL2_bounds
      (Nat.pos_of_ne_zero hn) e target fixed x y hfrequency i
      (physicalInitialAmplitudeOfEuclidean high) (physicalInitialAmplitudeOfEuclidean u)
      D H E htarget hD hsourceHigh hsourceComplement
    exact (not_lt_of_ge hscore) hu
  change
    initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high) A ≤ _
  calc
    initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high) A ≤
        initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high) B :=
      measure_mono hsubset
    _ ≤ ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) ^ 2 /
          E ^ 2) :=
      initialization_directTaylorH10StrictComplement_sourceL2_fiber_markov_tail
        hn e high tau hM htau hE

end

end MMNNTrain
