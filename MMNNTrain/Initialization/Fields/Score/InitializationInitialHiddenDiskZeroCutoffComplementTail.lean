import MMNNTrain.Initialization.ProbabilityBounds.InitializationGeneralDeltaStrictComplementGlobalTail
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceTail

/-!
# Sharp nullspace-complement source tail at zero singular cutoff

Choosing strict cutoff zero removes the small-singular-value term from the
existing Hilbert--Schmidt estimate. A Taylor tolerance `n⁻²⁰` then permits a
complement radius `n⁻¹⁰` with a power-law Markov charge. This is the scale
needed by the compactified chord comparison; the coarse inverse-log radius
would not fit its projection margin.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The complement source tail at cutoff zero, Taylor tolerance `n⁻²⁰`, and
radius `n⁻¹⁰` has a literal `2δ + n⁻²⁰/3` charge. -/
theorem measure_initializationActualStrictComplementSourceTailEvent_zeroCutoff_sharp
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ meshD : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ meshD (1 / (n : ℝ) ^ 20)) 0
        (1 / (n : ℝ) ^ 10)) ≤
      ENNReal.ofReal (2 * δ) +
        ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 20) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have htol : 0 < 1 / (n : ℝ) ^ 20 := by positivity
  have hradius : 0 < 1 / (n : ℝ) ^ 10 := by positivity
  have htail := generalDelta_logDegree_strictComplement_globalMarkovTail
    n r hn hr hδ hδone hmeshD htol (by norm_num : (0 : ℝ) ≤ 0) hradius
  have hratio :
      (1 / 3 : ℝ) * (1 / (n : ℝ) ^ 20) ^ 2 /
          (1 / (n : ℝ) ^ 10) ^ 2 =
        (1 / 3 : ℝ) / (n : ℝ) ^ 20 := by
    field_simp
  simpa only [zero_mul, add_zero, hratio] using htail

/-- Any verified full Hilbert source radius transfers to the strict-high
source field after adding the power-small complement radius. -/
theorem measure_initializationActualStrictHighSourceTailEvent_zeroCutoff_sharp_of_fullSource
    (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {δ meshD : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (fullRadius : ℝ) {fullFailure : ENNReal}
    (hfull : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationSourceInitialAmplitudeL2HilbertTailEvent n r fullRadius) ≤
          fullFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictHighSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ meshD (1 / (n : ℝ) ^ 20)) 0
        (fullRadius + 1 / (n : ℝ) ^ 10)) ≤
      fullFailure + (ENNReal.ofReal (2 * δ) +
          ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 20)) := by
  exact (measure_initializationActualStrictHighSourceTailEvent_le
    (M := generalDeltaStrictTailDegree n r δ meshD (1 / (n : ℝ) ^ 20)) 0
      fullRadius (1 / (n : ℝ) ^ 10)).trans
    (add_le_add hfull
      (measure_initializationActualStrictComplementSourceTailEvent_zeroCutoff_sharp
        n r hn hr hδ hδone hmeshD))

/-- A deliberately coarse polynomial full-Hilbert radius has a power-small
tail on full entry. It is still small enough after multiplication by the
`n⁻¹⁰` strict-complement radius in the chord comparison. -/
theorem measure_initializationSourceInitialAmplitudeL2HilbertTailEvent_cubic_le
    (n r : ℕ) (hn : 1 ≤ n) (hn0 : n ≠ 0)
    (B A W H : ℝ) (hW : 0 ≤ W) (hWle : W ≤ (n : ℝ))
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    {entryFailure : ENNReal}
    (hentry : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationSourceInitialAmplitudeL2HilbertTailEvent n r
        ((n : ℝ) ^ 3)) ≤
      entryFailure + ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let rho := Real.sqrt (1 + (r : ℝ) * W ^ 2) * Real.sqrt (n : ℝ)
  let E := initializationSourceInitialAmplitudeL2HilbertHSEvent n r rho
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hradius : 0 < (n : ℝ) ^ 3 := by positivity
  have hX : Measurable X := by
    unfold X nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply
      (j : InitializationCoordinate n r)
  have hE : MeasurableSet E :=
    measurableSet_initializationSourceInitialAmplitudeL2HilbertHSEvent n r rho
  have hsubset : X ⁻¹' Eᶜ ⊆ (fullEntryEvent n r B A W H)ᶜ := by
    intro z hz hzfull
    exact hz (fullEntryEvent_mem_initializationSourceInitialAmplitudeL2HilbertHSEvent
      hn0 B A W H z hzfull hW)
  have hmap : μ.map X Eᶜ ≤ entryFailure := by
    rw [Measure.map_apply hX hE.compl]
    exact (measure_mono hsubset).trans hentry
  have hWsq : W ^ 2 ≤ (n : ℝ) ^ 2 :=
    (sq_le_sq₀ hW (by positivity)).mpr hWle
  have hinner : 1 + (r : ℝ) * W ^ 2 ≤ 3 * (n : ℝ) ^ 3 := by
    have hprod : (r : ℝ) * W ^ 2 ≤ 2 * (n : ℝ) ^ 3 := by
      calc
        (r : ℝ) * W ^ 2 ≤ (2 * (n : ℝ)) * (n : ℝ) ^ 2 := by gcongr
        _ = 2 * (n : ℝ) ^ 3 := by ring
    have hfactor : 0 ≤ ((n : ℝ) - 1) *
        ((n : ℝ) ^ 2 + (n : ℝ) + 1) :=
      mul_nonneg (by linarith) (by positivity)
    have hcube : 1 ≤ (n : ℝ) ^ 3 := by nlinarith [hfactor]
    linarith
  have hrhoSq : rho ^ 2 ≤ 3 * (n : ℝ) ^ 4 := by
    have hsqrt : 0 ≤ 1 + (r : ℝ) * W ^ 2 := by positivity
    dsimp only [rho]
    rw [mul_pow, Real.sq_sqrt hsqrt, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ))]
    nlinarith [mul_le_mul_of_nonneg_right hinner (by positivity : 0 ≤ (n : ℝ))]
  have hcharge : (1 / 3 : ℝ) * rho ^ 2 / ((n : ℝ) ^ 3) ^ 2 ≤
      1 / (n : ℝ) ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < ((n : ℝ) ^ 3) ^ 2)).mpr
    have hbound : (1 / 3 : ℝ) * rho ^ 2 ≤ (n : ℝ) ^ 4 := by nlinarith
    calc
      (1 / 3 : ℝ) * rho ^ 2 ≤ (n : ℝ) ^ 4 := hbound
      _ = (1 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 3) ^ 2 := by field_simp
  have htail := measure_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_HSEvent
    (n := n) (r := r) hn0 rho hradius
  change μ (initializationSourceInitialAmplitudeL2HilbertTailEvent n r
    ((n : ℝ) ^ 3)) ≤ μ.map X Eᶜ +
      ENNReal.ofReal ((1 / 3 : ℝ) * rho ^ 2 / ((n : ℝ) ^ 3) ^ 2) at htail
  exact htail.trans (add_le_add hmap (ENNReal.ofReal_le_ofReal hcharge))

/-- The strict-high source field inherits a cubic full-source radius plus the
power-small zero-cutoff complement radius, with every failure charge explicit. -/
theorem measure_initializationActualStrictHighSourceTailEvent_zeroCutoff_cubic_le
    (n r : ℕ) (hn : 1 ≤ n) (hn0 : n ≠ 0) (hr0 : r ≠ 0)
    (B A W H : ℝ) (hW : 0 ≤ W) (hWle : W ≤ (n : ℝ))
    (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    {δ meshD : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    {entryFailure : ENNReal}
    (hentry : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictHighSourceTailEvent n r
        (generalDeltaStrictTailDegree n r δ meshD (1 / (n : ℝ) ^ 20)) 0
        ((n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10)) ≤
      (entryFailure + ENNReal.ofReal (1 / (n : ℝ) ^ 2)) +
        (ENNReal.ofReal (2 * δ) +
          ENNReal.ofReal ((1 / 3 : ℝ) / (n : ℝ) ^ 20)) := by
  exact measure_initializationActualStrictHighSourceTailEvent_zeroCutoff_sharp_of_fullSource
    n r hn0 hr0 hδ hδone hmeshD ((n : ℝ) ^ 3)
      (measure_initializationSourceInitialAmplitudeL2HilbertTailEvent_cubic_le
        n r hn hn0 B A W H hW hWle hrank hentry)

end

end MMNNTrain
