import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickLinearSourceBridge
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChord

/-!
The source `L²` realization of the residual-weighted compactified kernel chord.

Unlike the older raw two-point score difference, this module uses the literal
derivative-valued diagonal section `innerKernelCompactifiedChord`.  It gives a
source-amplitude representation only for the resulting *linear* score
functional; comparison with the nonlinear first-kick score remains separate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A continuous residual times a compactified finite kernel chord belongs to the normalized
source `L²` space. -/
theorem initialHiddenKickResidualWeightedCompactifiedChordSection_memLpTwo {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x y : ℝ) (htarget : Continuous target) :
    MemLp (fun z ↦ initialResidualOffset e target z * innerKernelCompactifiedChord fixed x y z) 2
      normalizedIntervalMeasure := by
  unfold initialResidualOffset
  have hcontinuous : Continuous (fun z ↦
      (initialOutputBiasFromEnvironment e - target z) * innerKernelCompactifiedChord fixed x y z) :=
    (continuous_const.sub htarget).mul (continuous_innerKernelCompactifiedChord_right fixed x y)
  rw [memLp_two_iff_integrable_sq hcontinuous.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact (hcontinuous.pow 2).integrableOn_Icc.smul_measure (by norm_num)

/-- The residual-weighted compactified kernel chord as a normalized source `L²` section. -/
def initialHiddenKickResidualWeightedCompactifiedChordSectionL2 {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x y : ℝ) (htarget : Continuous target) : Lp ℝ 2 normalizedIntervalMeasure :=
  (initialHiddenKickResidualWeightedCompactifiedChordSection_memLpTwo e target fixed x y htarget).toLp
    (fun z ↦ initialResidualOffset e target z * innerKernelCompactifiedChord fixed x y z)

/-- The compactified source section has its displayed function as an a.e. representative. -/
theorem initialHiddenKickResidualWeightedCompactifiedChordSectionL2_coeFn_ae {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (x y : ℝ) (htarget : Continuous target) :
    initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget =ᵐ[
      normalizedIntervalMeasure] fun z ↦
        initialResidualOffset e target z * innerKernelCompactifiedChord fixed x y z :=
  (initialHiddenKickResidualWeightedCompactifiedChordSection_memLpTwo e target fixed x y htarget).coeFn_toLp

/-- Pairing the compactified source section with the physical hidden response gives its exact
linear amplitude score. -/
theorem inner_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_initialHiddenResponseL2
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r) (htarget : Continuous target) :
    inner ℝ (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
      (initialHiddenResponseL2LinearMap e i a) =
      ∑ l, a l * initialHiddenKickScoreLinearCoefficient e target
        (innerKernelCompactifiedChord fixed x y) i l := by
  change inner ℝ
      (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
      (∑ l, a l • initialHiddenResponseFeatureL2 e l i) = _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [inner_smul_right]
  congr 1
  rw [L2.inner_def]
  unfold initialHiddenKickScoreLinearCoefficient
  apply integral_congr_ae
  filter_upwards [
    initialHiddenKickResidualWeightedCompactifiedChordSectionL2_coeFn_ae e target fixed x y htarget,
    initialHiddenResponseFeatureL2_coeFn_ae e l i] with z hsection hresponse
  rw [hsection, hresponse, Real.inner_apply]
  ring

/-- On standardized physical amplitudes, compactified source postcomposition equals the
corresponding linear score. -/
theorem sourceAmplitudeResidualWeightedCompactifiedChordSection_standardized_apply_eq_linear_score
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    sourceAmplitudeHiddenResponseSectionPostcompose i
      (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) =
      ∑ l, a l * initialHiddenKickScoreLinearCoefficient e target
        (innerKernelCompactifiedChord fixed x y) i l := by
  rw [sourceAmplitudeHiddenResponseSectionPostcompose_standardized_apply hn e a]
  exact inner_initialHiddenKickResidualWeightedCompactifiedChordSectionL2_initialHiddenResponseL2
    e target a fixed x y i htarget

end

end MMNNTrain
