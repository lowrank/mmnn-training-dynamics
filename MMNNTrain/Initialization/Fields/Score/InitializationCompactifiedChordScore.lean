import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreRegularity
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChord
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
The derivative-aware compactified score section for the exact first hidden
kick.

The score is paired with the compactified kernel section before integration.
Consequently its off-diagonal values are literal divided differences of point
scores, while its diagonal value is the score paired with the explicit kernel
derivative.  The final nested-integral theorem is intentionally not a Fubini
claim: it keeps the source and segment integrations in their original order.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem continuous_initialOuterFeatureFromEnvironment_for_compactifiedScore
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    Continuous (fun x ↦ initialOuterFeatureFromEnvironment e k x) := by
  have hEq : (fun x ↦ initialOuterFeatureFromEnvironment e k x) =
      outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k := by
    funext x
    rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
      nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  rw [hEq]
  exact continuous_outerFeature _ _ k

private theorem continuous_initialOutputAmplitudeLinearMap_for_compactifiedScore
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    Continuous (fun x ↦ initialOutputAmplitudeLinearMap e x a) := by
  unfold initialOutputAmplitudeLinearMap
  change Continuous (fun x ↦ ∑ k, a k * initialOuterFeatureFromEnvironment e k x)
  apply continuous_finsetSum Finset.univ
  intro k _
  exact continuous_const.mul
    (continuous_initialOuterFeatureFromEnvironment_for_compactifiedScore e k)

private theorem continuous_initialHiddenResponseLinearMap_for_compactifiedScore
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) (i : Fin r) :
    Continuous (fun x ↦ initialHiddenResponseLinearMap e i x a) := by
  unfold initialHiddenResponseLinearMap
  change Continuous (fun x ↦ ∑ k,
    a k * Real.cos (initialOuterPhaseFromEnvironment e k x) *
      initialOuterWeightFromEnvironment e k i)
  apply continuous_finsetSum Finset.univ
  intro k _
  have hphase : Continuous (initialOuterPhaseFromEnvironment e k) := by
    change Continuous (fun x ↦ initialOuterPhaseFromEnvironment e k x)
    have hEq : (fun x ↦ initialOuterPhaseFromEnvironment e k x) =
        outerPhase (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k := by
      funext x
      rw [← initialOuterPhaseFromEnvironment_nonAmplitudeEnvironmentTuple
        (nonAmplitudeEnvironmentLift n r e) k x,
        nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
    rw [hEq]
    exact continuous_outerPhase _ _ k
  exact (continuous_const.mul (Real.continuous_cos.comp hphase)).mul continuous_const

private theorem continuous_initialHiddenKickScoreWeight_for_compactifiedScore
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (htarget : Continuous target) (i : Fin r) :
    Continuous (fun z ↦
      (initialResidualOffset e target z + initialOutputAmplitudeLinearMap e z a) *
        initialHiddenResponseLinearMap e i z a) := by
  exact ((continuous_const.sub htarget).add
    (continuous_initialOutputAmplitudeLinearMap_for_compactifiedScore e a)).mul
      (continuous_initialHiddenResponseLinearMap_for_compactifiedScore e a i)

private theorem integrable_initialHiddenKickScore_integrand_of_continuous
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) (i : Fin r) :
    Integrable (fun z ↦
      (initialResidualOffset e target z + initialOutputAmplitudeLinearMap e z a) *
        initialHiddenResponseLinearMap e i z a * v z) normalizedIntervalMeasure := by
  have hcontinuous : Continuous (fun z ↦
      (initialResidualOffset e target z + initialOutputAmplitudeLinearMap e z a) *
        initialHiddenResponseLinearMap e i z a * v z) :=
    (continuous_initialHiddenKickScoreWeight_for_compactifiedScore e target a htarget i).mul hv
  rw [normalizedIntervalMeasure]
  exact hcontinuous.integrableOn_Icc.smul_measure (by norm_num)

/-- The exact first-kick score against the manuscript's compactified kernel
section.  This is a score-level chart definition, not a differentiation-under-
the-integral assertion. -/
def initialHiddenKickCompactifiedChordScore {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (a : Fin n → ℝ) (fixed : FixedParameters n r)
    (x y : ℝ) (i : Fin r) : ℝ :=
  initialHiddenKickScore e target a (innerKernelCompactifiedChord fixed x y) i

/-- The compactified score's diagonal is the score against the literal first
kernel derivative. -/
theorem initialHiddenKickCompactifiedChordScore_eq_kernelDerivativeScore
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) :
    initialHiddenKickCompactifiedChordScore e target a fixed x x i =
      initialHiddenKickScore e target a (innerKernelLeftDerivative fixed x) i := by
  unfold initialHiddenKickCompactifiedChordScore
  apply congrArg (fun v ↦ initialHiddenKickScore e target a v i)
  funext z
  exact innerKernelCompactifiedChord_eq_derivative fixed x z

/-- Under the unit-frequency event, the physical point score is genuinely
differentiable, with derivative the score against the kernel derivative.
This uses Mathlib's dominated differentiation theorem; no formal Fubini
interchange is introduced. -/
theorem hasDerivAt_initialHiddenKickPointScore
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x : ℝ)
    (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (htarget : Continuous target) (i : Fin r) :
    HasDerivAt (fun u ↦ initialHiddenKickPointScore e target a fixed u i)
      (initialHiddenKickScore e target a (innerKernelLeftDerivative fixed x) i) x := by
  let base : ℝ → ℝ := fun z ↦
    (initialResidualOffset e target z + initialOutputAmplitudeLinearMap e z a) *
      initialHiddenResponseLinearMap e i z a
  let F : ℝ → ℝ → ℝ := fun u z ↦ base z * innerKernel fixed u z
  let F' : ℝ → ℝ → ℝ := fun u z ↦ base z * innerKernelLeftDerivative fixed u z
  have hbase : Continuous base :=
    continuous_initialHiddenKickScoreWeight_for_compactifiedScore e target a htarget i
  have hF_meas : ∀ᶠ u in nhds x, AEStronglyMeasurable (F u) normalizedIntervalMeasure :=
    Filter.Eventually.of_forall fun u ↦
      (hbase.mul (continuous_innerKernel_right fixed u)).aestronglyMeasurable
  have hF_int : Integrable (F x) normalizedIntervalMeasure := by
    dsimp only [F, base]
    exact integrable_initialHiddenKickScore_integrand_of_continuous e target a
      (innerKernel fixed x) htarget (continuous_innerKernel_right fixed x) i
  have hF'_meas : AEStronglyMeasurable (F' x) normalizedIntervalMeasure :=
    (hbase.mul (continuous_innerKernelLeftDerivative_right fixed x)).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂normalizedIntervalMeasure, ∀ u ∈ (Set.univ : Set ℝ),
      ‖F' u z‖ ≤ |base z| :=
    Filter.Eventually.of_forall fun z u _ ↦ by
      rw [show ‖F' u z‖ = |base z * innerKernelLeftDerivative fixed u z| by rfl, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_innerKernelLeftDerivative_le_one fixed hn hfrequency u z)
  have hbound_int : Integrable (fun z ↦ |base z|) normalizedIntervalMeasure := by
    rw [normalizedIntervalMeasure]
    exact hbase.abs.integrableOn_Icc.smul_measure (by norm_num)
  have hdiff : ∀ᵐ z ∂normalizedIntervalMeasure, ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · z) (F' u z) u :=
    Filter.Eventually.of_forall fun z u _ ↦ by
      simpa only [F, Function.comp_apply] using
        (hasDerivAt_innerKernel_left fixed u z).const_mul (base z)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := x)
    (s := Set.univ) (F := F) (bound := fun z ↦ |base z|) (by simp) hF_meas hF_int hF'_meas
      hbound hbound_int hdiff
  simpa only [F, base, initialHiddenKickPointScore, initialHiddenKickScore] using hderiv.2

/-- The derivative in the preceding theorem is exactly the diagonal of the
compactified score chart. -/
theorem deriv_initialHiddenKickPointScore_eq_compactifiedChordScore_diagonal
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x : ℝ)
    (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (htarget : Continuous target) (i : Fin r) :
    deriv (fun u ↦ initialHiddenKickPointScore e target a fixed u i) x =
      initialHiddenKickCompactifiedChordScore e target a fixed x x i := by
  rw [initialHiddenKickCompactifiedChordScore_eq_kernelDerivativeScore e target a fixed x i]
  exact (hasDerivAt_initialHiddenKickPointScore e target a fixed x hn hfrequency htarget i).deriv

/-- Away from the diagonal, the compactified score is exactly the divided
difference of the two physical point scores. -/
theorem initialHiddenKickCompactifiedChordScore_eq_pointScore_quotient
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) {x y : ℝ} (hxy : x ≠ y)
    (htarget : Continuous target) (i : Fin r) :
    initialHiddenKickCompactifiedChordScore e target a fixed x y i =
      (initialHiddenKickPointScore e target a fixed x i -
        initialHiddenKickPointScore e target a fixed y i) / (x - y) := by
  let base : ℝ → ℝ := fun z ↦
    (initialResidualOffset e target z + initialOutputAmplitudeLinearMap e z a) *
      initialHiddenResponseLinearMap e i z a
  have hleft : Integrable (fun z ↦ base z * innerKernel fixed x z) normalizedIntervalMeasure := by
    dsimp only [base]
    exact integrable_initialHiddenKickScore_integrand_of_continuous e target a
      (innerKernel fixed x) htarget (continuous_innerKernel_right fixed x) i
  have hright : Integrable (fun z ↦ base z * innerKernel fixed y z) normalizedIntervalMeasure := by
    dsimp only [base]
    exact integrable_initialHiddenKickScore_integrand_of_continuous e target a
      (innerKernel fixed y) htarget (continuous_innerKernel_right fixed y) i
  change (∫ z, base z * innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) =
    ((∫ z, base z * innerKernel fixed x z ∂normalizedIntervalMeasure) -
      ∫ z, base z * innerKernel fixed y z ∂normalizedIntervalMeasure) / (x - y)
  rw [show (fun z ↦ base z * innerKernelCompactifiedChord fixed x y z) =
      fun z ↦ (base z * innerKernel fixed x z - base z * innerKernel fixed y z) / (x - y) by
        funext z
        rw [innerKernelCompactifiedChord_eq_quotient fixed hxy]
        ring,
    integral_div, integral_sub hleft hright]

/-- The literal divided difference of the physical point-score field, using
its derivative on the diagonal. -/
def initialHiddenKickPointScoreDividedDifference {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (a : Fin n → ℝ) (fixed : FixedParameters n r)
    (x y : ℝ) (i : Fin r) : ℝ :=
  if x = y then deriv (fun u ↦ initialHiddenKickPointScore e target a fixed u i) x
  else (initialHiddenKickPointScore e target a fixed x i -
    initialHiddenKickPointScore e target a fixed y i) / (x - y)

/-- The score obtained by pairing with the compactified kernel is precisely
the compactified divided difference of the actual physical point-score field. -/
theorem initialHiddenKickCompactifiedChordScore_eq_pointScoreDividedDifference
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (htarget : Continuous target) (i : Fin r) :
    initialHiddenKickCompactifiedChordScore e target a fixed x y i =
      initialHiddenKickPointScoreDividedDifference e target a fixed x y i := by
  by_cases hxy : x = y
  · subst y
    simpa [initialHiddenKickPointScoreDividedDifference] using
      (deriv_initialHiddenKickPointScore_eq_compactifiedChordScore_diagonal e target a
        fixed x hn hfrequency htarget i).symm
  · simpa [initialHiddenKickPointScoreDividedDifference, hxy] using
      initialHiddenKickCompactifiedChordScore_eq_pointScore_quotient e target a fixed hxy htarget i

/-- The kernel fundamental-theorem identity gives a safe nested-integral
representation of the compactified score.  No interchange of the source and
segment integrals is used here. -/
theorem initialHiddenKickCompactifiedChordScore_eq_nestedDerivativeIntegral
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r) :
    initialHiddenKickCompactifiedChordScore e target a fixed x y i =
      ∫ z,
        (initialResidualOffset e target z + initialOutputAmplitudeLinearMap e z a) *
          initialHiddenResponseLinearMap e i z a *
            (∫ t in (0 : ℝ)..1,
              innerKernelLeftDerivative fixed (y + t * (x - y)) z)
        ∂normalizedIntervalMeasure := by
  unfold initialHiddenKickCompactifiedChordScore initialHiddenKickScore
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦ by
    change
      (initialResidualOffset e target z + initialOutputAmplitudeLinearMap e z a) *
          initialHiddenResponseLinearMap e i z a * innerKernelCompactifiedChord fixed x y z =
        (initialResidualOffset e target z + initialOutputAmplitudeLinearMap e z a) *
          initialHiddenResponseLinearMap e i z a *
            (∫ t in (0 : ℝ)..1, innerKernelLeftDerivative fixed (y + t * (x - y)) z)
    rw [innerKernelCompactifiedChord_eq_integral]

end

end MMNNTrain
