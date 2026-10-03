import MMNNTrain.Initialization.Covariance.InitializationSourceGramMeasurability
import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreTests
import Mathlib.MeasureTheory.Integral.Prod

/-!
Measurability of the finite, fixed shifted-Legendre *analysis* of the source
columns.

The Hilbert compression in `InitializationShiftedLegendreHilbertProjection`
is an orthogonal projection onto a span.  Its matrix coefficients would agree
with an analysis Gram only after a formal orthogonality/normalization theorem
for the concrete shifted-Legendre tests.  This file deliberately records the
coordinate object available directly from the already measurable pointwise
source columns: their integrals against every fixed test and the resulting
finite coefficient Gram.  It makes no eigenspace/projector measurability
claim and does not identify this analysis Gram with `S₀† S₀`.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The coefficient of the `k`th standardized source column in component
`q` against the fixed shifted-Legendre test `j`. -/
def sourceShiftedLegendreAnalysisCoefficient {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (q : Option (Fin r))
    (j : Fin (M + 1)) (k : Fin n) : ℝ :=
  ∫ x, sourceInitialAmplitudeCoordinateFunction e q k x * shiftedLegendreTest j x
    ∂normalizedIntervalMeasure

/-- The finite fixed-test analysis matrix of all standardized source columns.
Rows are component/test pairs and columns are amplitude coordinates. -/
def sourceShiftedLegendreAnalysisMatrix {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    (Option (Fin r) × Fin (M + 1)) → Fin n → ℝ :=
  fun p k => sourceShiftedLegendreAnalysisCoefficient e p.1 p.2 k

/-- The finite coefficient Gram matrix of the fixed shifted-Legendre
analysis.  This is the explicit `Cᵀ C` coordinate Gram of the test analysis,
not yet an asserted formula for the Hilbert orthogonal-projection Gram. -/
def sourceShiftedLegendreAnalysisGram {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) : Matrix (Fin n) (Fin n) ℝ :=
  fun k l => ∑ p : Option (Fin r) × Fin (M + 1),
    sourceShiftedLegendreAnalysisMatrix (M := M) e p k *
      sourceShiftedLegendreAnalysisMatrix (M := M) e p l

/-- The finite test-analysis coefficient is measurable in the non-amplitude
environment.  This is the direct integral consequence of the jointly
measurable source column and the deterministic continuous test. -/
theorem measurable_sourceShiftedLegendreAnalysisCoefficient
    {n r M : ℕ} (q : Option (Fin r)) (j : Fin (M + 1)) (k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      sourceShiftedLegendreAnalysisCoefficient e q j k) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  unfold sourceShiftedLegendreAnalysisCoefficient
  have hjoint : Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ =>
      sourceInitialAmplitudeCoordinateFunction ex.1 q k ex.2 *
        shiftedLegendreTest j ex.2) :=
    (measurable_uncurry_sourceInitialAmplitudeCoordinateFunction q k).mul
      ((continuous_shiftedLegendreTest j).measurable.comp measurable_snd)
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

/-- The entire fixed-test analysis matrix is measurable as a finite product
of its measurable scalar coefficient functions. -/
theorem measurable_sourceShiftedLegendreAnalysisMatrix_asFunction {n r M : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      sourceShiftedLegendreAnalysisMatrix (M := M) e) := by
  exact measurable_pi_lambda _ fun p =>
    measurable_pi_lambda _ fun k =>
      measurable_sourceShiftedLegendreAnalysisCoefficient p.1 p.2 k

/-- Each entry of the finite fixed-test coefficient Gram is measurable in the
non-amplitude initialization environment. -/
theorem measurable_sourceShiftedLegendreAnalysisGram_apply
    {n r M : ℕ} (k l : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      sourceShiftedLegendreAnalysisGram (M := M) e k l) := by
  change Measurable (fun e : NonAmplitudeEnvironment n r =>
    ∑ p : Option (Fin r) × Fin (M + 1),
      sourceShiftedLegendreAnalysisCoefficient e p.1 p.2 k *
        sourceShiftedLegendreAnalysisCoefficient e p.1 p.2 l)
  apply Finset.measurable_sum
  intro p hp
  exact (measurable_sourceShiftedLegendreAnalysisCoefficient p.1 p.2 k).mul
    (measurable_sourceShiftedLegendreAnalysisCoefficient p.1 p.2 l)

/-- The complete finite coefficient Gram matrix is measurable in the
non-amplitude environment, before any measurable spectral selection. -/
theorem measurable_sourceShiftedLegendreAnalysisGram_asFunction {n r M : ℕ} :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      fun k : Fin n => fun l : Fin n =>
        sourceShiftedLegendreAnalysisGram (M := M) e k l) := by
  exact measurable_pi_lambda _ fun k =>
    measurable_pi_lambda _ fun l =>
      measurable_sourceShiftedLegendreAnalysisGram_apply k l

/-- Applying the finite fixed-test coefficient Gram to a raw amplitude vector
is jointly measurable in the environment and amplitude. -/
def sourceShiftedLegendreAnalysisGramApply {n r M : ℕ}
    (e : NonAmplitudeEnvironment n r) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ l, sourceShiftedLegendreAnalysisGram (M := M) e k l * ξ l

theorem measurable_uncurry_sourceShiftedLegendreAnalysisGramApply {n r M : ℕ} :
    Measurable (fun ev : NonAmplitudeEnvironment n r × (Fin n → ℝ) =>
      sourceShiftedLegendreAnalysisGramApply (M := M) ev.1 ev.2) := by
  unfold sourceShiftedLegendreAnalysisGramApply
  refine measurable_pi_lambda _ ?_
  intro k
  apply Finset.measurable_sum
  intro l hl
  exact (measurable_sourceShiftedLegendreAnalysisGram_apply k l).comp measurable_fst |>.mul
    ((measurable_pi_apply l).comp measurable_snd)

end

end MMNNTrain
