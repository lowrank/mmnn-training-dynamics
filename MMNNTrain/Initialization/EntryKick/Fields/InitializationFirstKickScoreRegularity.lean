import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreEnergy
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenResponseL2Fields
import MMNNTrain.Model.Operators.InnerKernelRegularity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Regularity of the exact first-kick score sections.

These are deterministic compact-source facts.  In particular, they make no
conditional-law, covariance, small-ball, or lower-shell assertion.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem continuous_initialOuterFeatureFromEnvironment_in_source
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    Continuous (fun x : ℝ => initialOuterFeatureFromEnvironment e k x) := by
  have hEq : (fun x : ℝ => initialOuterFeatureFromEnvironment e k x) =
      outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k := by
    funext x
    rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
      nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  rw [hEq]
  exact continuous_outerFeature _ _ k

private theorem continuous_initialOutputAmplitudeLinearMap_apply_in_source
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    Continuous (fun x : ℝ => initialOutputAmplitudeLinearMap e x a) := by
  unfold initialOutputAmplitudeLinearMap
  change Continuous (fun x : ℝ => ∑ k, a k * initialOuterFeatureFromEnvironment e k x)
  apply continuous_finsetSum Finset.univ
  intro k _
  exact continuous_const.mul
    (continuous_initialOuterFeatureFromEnvironment_in_source e k)

private theorem continuous_initialHiddenResponseLinearMap_apply_in_source
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) (i : Fin r) :
    Continuous (fun x : ℝ => initialHiddenResponseLinearMap e i x a) := by
  unfold initialHiddenResponseLinearMap
  change Continuous (fun x : ℝ => ∑ k,
    a k * Real.cos (initialOuterPhaseFromEnvironment e k x) *
      initialOuterWeightFromEnvironment e k i)
  apply continuous_finsetSum Finset.univ
  intro k _
  have hphase : Continuous (initialOuterPhaseFromEnvironment e k) := by
    change Continuous (fun x : ℝ => initialOuterPhaseFromEnvironment e k x)
    have hEq : (fun x : ℝ => initialOuterPhaseFromEnvironment e k x) =
        outerPhase (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k := by
      funext x
      rw [← initialOuterPhaseFromEnvironment_nonAmplitudeEnvironmentTuple
        (nonAmplitudeEnvironmentLift n r e) k x,
        nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
    rw [hEq]
    exact continuous_outerPhase _ _ k
  exact (continuous_const.mul (Real.continuous_cos.comp hphase)).mul continuous_const

private theorem ae_mem_unitInterval_normalizedIntervalMeasure_score :
    ∀ᵐ y ∂normalizedIntervalMeasure, y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
    (1 / 2 : ENNReal)

/-- With the environment and amplitude block fixed, every exact point score
is continuous in its section variable. -/
theorem continuous_initialHiddenKickPointScore {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (htarget : Continuous target) (i : Fin r) :
    Continuous (fun x : ℝ => initialHiddenKickPointScore e target a fixed x i) := by
  let base : ℝ → ℝ := fun y =>
    (initialResidualOffset e target y + initialOutputAmplitudeLinearMap e y a) *
      initialHiddenResponseLinearMap e i y a
  have hbase : Continuous base := by
    dsimp only [base]
    exact ((continuous_const.sub htarget).add
      (continuous_initialOutputAmplitudeLinearMap_apply_in_source e a)).mul
        (continuous_initialHiddenResponseLinearMap_apply_in_source e a i)
  have hjoint : Continuous (fun xy : ℝ × ℝ => base xy.2 * innerKernel fixed xy.1 xy.2) :=
    (hbase.comp continuous_snd).mul (continuous_innerKernel_joint fixed)
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hrestricted : Continuous (fun x : ℝ =>
      ∫ y in Set.Icc (-1 : ℝ) 1, base y * innerKernel fixed x y
        ∂normalizedIntervalMeasure) :=
    continuous_parametric_integral_of_continuous hjoint isCompact_Icc
  have hrestrict_eq (x : ℝ) :
      (∫ y in Set.Icc (-1 : ℝ) 1, base y * innerKernel fixed x y
        ∂normalizedIntervalMeasure) =
      ∫ y, base y * innerKernel fixed x y ∂normalizedIntervalMeasure := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure_score] with y hy
    simp [hy]
  have hglobal : Continuous (fun x : ℝ =>
      ∫ y, base y * innerKernel fixed x y ∂normalizedIntervalMeasure) := by
    exact hrestricted.congr hrestrict_eq
  simpa only [initialHiddenKickPointScore, initialHiddenKickScore, base] using hglobal

/-- The finite squared exact point-score energy is continuous in the section
variable. -/
theorem continuous_initialHiddenKickPointScoreEnergy {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (htarget : Continuous target) :
    Continuous (fun x : ℝ =>
      ∑ i, (initialHiddenKickPointScore e target a fixed x i) ^ 2) := by
  apply continuous_finsetSum Finset.univ
  intro i _
  exact (continuous_initialHiddenKickPointScore e target a fixed htarget i).pow 2

/-- The exact chord score is jointly continuous in its two section endpoints. -/
theorem continuous_initialHiddenKickChordScore {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (htarget : Continuous target) (i : Fin r) :
    Continuous (fun xy : ℝ × ℝ =>
      initialHiddenKickChordScore e target a fixed xy.1 xy.2 i) := by
  unfold initialHiddenKickChordScore
  exact (continuous_initialHiddenKickPointScore e target a fixed htarget i).comp
      continuous_fst |>.sub
    ((continuous_initialHiddenKickPointScore e target a fixed htarget i).comp continuous_snd)

/-- The finite squared exact chord-score energy is jointly continuous in the
two section endpoints. -/
theorem continuous_initialHiddenKickChordScoreEnergy {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (htarget : Continuous target) :
    Continuous (fun xy : ℝ × ℝ =>
      ∑ i, (initialHiddenKickChordScore e target a fixed xy.1 xy.2 i) ^ 2) := by
  apply continuous_finsetSum Finset.univ
  intro i _
  exact (continuous_initialHiddenKickChordScore e target a fixed htarget i).pow 2

end

end MMNNTrain
