import MMNNTrain.InitializationKernelAdaptedChordGramGridDeterminantTail
import MMNNTrain.InitializationFrozenReferenceCosineUniformSmallBall

/-!
# A fixed endpoint grid supplies the weighted uniform small ball

For a positive adapted determinant floor, the grid resolution and fifth
singular margin can be selected once, independently of width and the
small-ball radius. Grid-event membership then discharges the remaining
geometric premise of the reference-cosine-weighted small-ball theorem.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A fixed mesh fine enough to spend at most half a determinant floor on
the endpoint interpolation loss. -/
def kernelAdaptedChordGramGridResolution (delta : ℝ) : ℕ :=
  Nat.ceil (3200 / delta) + 1

theorem kernelAdaptedChordGramGridResolution_calibration
    {delta : ℝ} (hdelta : 0 < delta) :
    0 < kernelAdaptedChordGramGridResolution delta ∧
      1600 / (kernelAdaptedChordGramGridResolution delta : ℝ) ≤ delta / 2 := by
  have hN : 0 < kernelAdaptedChordGramGridResolution delta := by
    unfold kernelAdaptedChordGramGridResolution
    omega
  have hNreal : 0 < (kernelAdaptedChordGramGridResolution delta : ℝ) := by
    exact_mod_cast hN
  have hselection : 3200 / delta ≤
      (kernelAdaptedChordGramGridResolution delta : ℝ) := by
    calc
      3200 / delta ≤ (Nat.ceil (3200 / delta) : ℝ) := Nat.le_ceil _
      _ ≤ (Nat.ceil (3200 / delta) + 1 : ℕ) := by norm_num
      _ = (kernelAdaptedChordGramGridResolution delta : ℝ) := rfl
  have hscaled : 3200 ≤
      (kernelAdaptedChordGramGridResolution delta : ℝ) * delta :=
    (div_le_iff₀ hdelta).mp hselection
  refine ⟨hN, (div_le_iff₀ hNreal).mpr ?_⟩
  nlinarith

/-- An interior singular-value choice below the half-floor five-Gram cap. -/
def kernelAdaptedChordGramGridSigma (delta : ℝ) : ℝ :=
  Real.sqrt ((delta / 2) / 5 ^ 4) / 2

theorem kernelAdaptedChordGramGridSigma_calibration
    {delta : ℝ} (hdelta : 0 < delta) :
    0 < kernelAdaptedChordGramGridSigma delta ∧
      kernelAdaptedChordGramGridSigma delta ^ 2 ≤ (delta / 2) / 5 ^ 4 := by
  have hcap : 0 < (delta / 2) / (5 : ℝ) ^ 4 := by positivity
  have hroot : Real.sqrt ((delta / 2) / (5 : ℝ) ^ 4) ^ 2 =
      (delta / 2) / (5 : ℝ) ^ 4 := Real.sq_sqrt hcap.le
  constructor
  · exact div_pos (Real.sqrt_pos.2 hcap) (by norm_num)
  · dsimp only [kernelAdaptedChordGramGridSigma]
    nlinarith

/-- On the literal measurable adapted grid event, the weighted compactified
field has the manuscript's cubic uniform small-ball bound with no separate
uniform singular-margin assumption. -/
theorem measure_frozenReferenceCosineCompactifiedField_uniformSmallBall_le_of_gridEvent
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (target : RealTrigPolynomial) {delta offsetCap D u : ℝ}
    (hdelta : 0 < delta)
    (hgrid : e ∈ frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent
      n r M (kernelAdaptedChordGramGridResolution delta) delta)
    (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    (hoffset : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ offsetCap)
    (hu : 0 < u)
    (huR : u ≤ offsetCap + frozenResidualNormLogarithmicRadius n D) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ k : CompactifiedChordEndpoint,
        ‖frozenReferenceCosineCompactifiedField n r M e target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) k‖ ≤ u} ≤
      ENNReal.ofReal (logarithmicTailTolerance n D) +
        ENNReal.ofReal
          (256 * (3 * (√(2 * Real.pi) * kernelAdaptedChordGramGridSigma delta)⁻¹) ^ 5 *
            (offsetCap + frozenResidualNormLogarithmicRadius n D) ^ 2 * u ^ 3) := by
  obtain ⟨hN, hmesh⟩ := kernelAdaptedChordGramGridResolution_calibration hdelta
  obtain ⟨hsigma, hsigmaSq⟩ := kernelAdaptedChordGramGridSigma_calibration hdelta
  have hsingular :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedChordGridDetEvent_singularMargin
      hn hN e he hdelta hmesh hgrid hsigma hsigmaSq
  exact measure_frozenReferenceCosineCompactifiedField_uniformSmallBall_le_logarithmic
    hn e he target hD hlog hoffset hu huR hsigma hsingular

end

end MMNNTrain
