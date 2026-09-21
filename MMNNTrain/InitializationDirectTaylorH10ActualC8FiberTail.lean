import MMNNTrain.InitializationDirectTaylorH10ActualPointwiseTail
import MMNNTrain.InitializationDirectTaylorH10StrictComplementFiberMarkovTail

/-!
Fiberwise `C^8` tails for the literal direct-Taylor source complement.

The rank-effective conditional Markov estimate controls the full `H^10`
field.  The actual pointwise realization shows that every source derivative
through order eight is dominated by three times that field norm, so a direct
event inclusion supplies the corresponding conditional `C^8` tail.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Every environment/high fiber has the rank-effective Markov tail for one
literal actual-source derivative through order eight. -/
theorem initialization_directTaylorH10StrictComplement_actualC8_fiber_markov_tail
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (high : InitialAmplitudeEuclideanSpace n) (tau : ℝ) (hM : 10 ≤ M)
    (htau : 0 ≤ tau) (q : Option (Fin r)) (j : Fin 9) {x radius : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hradius : 0 < radius) :
    initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high)
      {u | radius ≤ ‖iteratedDeriv j.1
        (sourceInitialAmplitudeActualSynthesis e
          (EuclideanSpace.equiv (Fin n) ℝ u) q) x‖} ≤
      ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) ^ 2 /
          (radius / 3) ^ 2) := by
  let A : Set (InitialAmplitudeEuclideanSpace n) :=
    {u | radius ≤ ‖iteratedDeriv j.1
      (sourceInitialAmplitudeActualSynthesis e
        (EuclideanSpace.equiv (Fin n) ℝ u) q) x‖}
  let B : Set (InitialAmplitudeEuclideanSpace n) :=
    {u | radius / 3 ≤
      ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM u‖}
  have hsubset : A ⊆ B := by
    intro u hu
    have hderiv : ‖iteratedDeriv j.1
        (sourceInitialAmplitudeActualSynthesis e
          (EuclideanSpace.equiv (Fin n) ℝ u) q) x‖ ≤
        3 *
          ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM u‖ := by
      simpa using
        (norm_iteratedDeriv_sourceInitialAmplitudeActualSynthesis_le_three_mul_fullH10
          e M hM (EuclideanSpace.equiv (Fin n) ℝ u) q j hx)
    change radius / 3 ≤
      ‖sourceInitialAmplitudeDirectTaylorFullH10JetEuclideanContinuousLinearMap e M hM u‖
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    change radius ≤ ‖iteratedDeriv j.1
      (sourceInitialAmplitudeActualSynthesis e
        (EuclideanSpace.equiv (Fin n) ℝ u) q) x‖ at hu
    nlinarith [hu, hderiv]
  change
    initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high) A ≤ _
  calc
    initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high) A ≤
        initializationDirectTaylorH10StrictEnvironmentHighComplementKernel n r M tau (e, high) B :=
      measure_mono hsubset
    _ ≤ ENNReal.ofReal ((1 / 3 : ℝ) *
        (tau * Real.sqrt (((r + 1) * (M + 1) : ℕ) : ℝ) +
          sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) ^ 2 /
          (radius / 3) ^ 2) :=
      initialization_directTaylorH10StrictComplement_fiber_markov_tail hn e high tau hM htau
        (div_pos hradius (by norm_num))

end

end MMNNTrain
