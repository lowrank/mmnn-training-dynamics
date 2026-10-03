import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedChordSourceL2
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChordMesh

/-!
The residual-weighted `L²` transfer for the compactified chord chart.

This is deliberately a deterministic interface: a uniform pointwise chord
modulus and a uniform residual envelope give the corresponding normalized
source-`L²` modulus.  It does not supply the still-missing full two-endpoint
modulus of the compactified chart.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A uniform pointwise compactified-kernel modulus transfers directly to the
residual-weighted normalized source `L²` sections. -/
theorem norm_sub_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_le_of_uniform_modulus
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x y x' y' : ℝ) (htarget : Continuous target)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hresidual : ∀ z, |initialResidualOffset e target z| ≤ R)
    (hkernel : ∀ z, |innerKernelCompactifiedChord fixed x y z -
      innerKernelCompactifiedChord fixed x' y' z| ≤ δ) :
    ‖initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget -
        initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x' y' htarget‖ ≤
      R * δ := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  change ‖
      (initialHiddenKickResidualWeightedCompactifiedChordSection_memLpTwo e target fixed x y htarget).toLp
        (fun z ↦ initialResidualOffset e target z * innerKernelCompactifiedChord fixed x y z) -
      (initialHiddenKickResidualWeightedCompactifiedChordSection_memLpTwo e target fixed x' y'
        htarget).toLp
        (fun z ↦ initialResidualOffset e target z *
          innerKernelCompactifiedChord fixed x' y' z)‖ ≤ R * δ
  rw [← MemLp.toLp_sub]
  refine (Lp.norm_le_of_ae_bound (mul_nonneg hR hδ) ?_).trans_eq ?_
  · filter_upwards [
      (initialHiddenKickResidualWeightedCompactifiedChordSection_memLpTwo e target fixed x y htarget).sub
      (initialHiddenKickResidualWeightedCompactifiedChordSection_memLpTwo e target fixed x' y'
          htarget) |>.coeFn_toLp] with z hz
    rw [hz, Real.norm_eq_abs]
    simp only [Pi.sub_apply]
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hresidual z) (hkernel z) (abs_nonneg _) hR
  · have hmass : measureUnivNNReal normalizedIntervalMeasure = 1 := by
      change (normalizedIntervalMeasure Set.univ).toNNReal = 1
      rw [normalizedIntervalMeasure_univ]
      norm_num
    simp [hmass]

/-- On the derivative-valued diagonal subchart, the unit-frequency event gives
the explicit residual-envelope times mesh-distance source-`L²` modulus. -/
theorem norm_sub_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_diagonal_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (htarget : Continuous target)
    (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    {R : ℝ} (hR : 0 ≤ R) (hresidual : ∀ z, |initialResidualOffset e target z| ≤ R) :
    ‖initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x x htarget -
        initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed y y htarget‖ ≤
      R * |x - y| :=
  norm_sub_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_le_of_uniform_modulus
    e target fixed x x y y htarget hR (abs_nonneg _) hresidual
    (fun z ↦ abs_innerKernelCompactifiedChord_diagonal_sub_le_of_abs_innerFrequency_le_one
      fixed hn x y z hfrequency)

end

end MMNNTrain
