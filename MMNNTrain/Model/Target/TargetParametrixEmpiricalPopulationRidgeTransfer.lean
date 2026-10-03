import MMNNTrain.Model.Target.TargetParametrixRidgeTransfer
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteL2Defect

/-!
## Mathematical correspondence

Role: Empirical/population ridge proof support.
Mathematical content: Population parametrix control and empirical operator deviation imply quadratic
positivity on the target L2 subspace.
Lean entry: `quadratic_lower_on_targetL2Subspace_of_populationParametrix_opNorm`.
Manuscript references (secondary): `lem: readable target ridge`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Empirical-population target parametrix transfer

This deterministic bridge separates the concrete population right-inverse
estimate from the empirical-to-population comparison.  Their errors add on
the parametrix image, after which the existing target-subspace parametrix
ridge theorem applies unchanged.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- A population right-inverse defect and an empirical-population error on
the parametrix image combine into an empirical quadratic ridge. -/
theorem quadratic_lower_on_targetL2Subspace_of_populationParametrix
    (target : RealTrigPolynomial)
    (empirical population Q : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {ε δ A : ℝ} (hA : 0 < A)
    (hpopulationDefect : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        ‖f - population (Q f)‖ ≤ ε * ‖f‖)
    (hempiricalPopulation : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        ‖(empirical - population) (Q f)‖ ≤ δ * ‖f‖)
    (henergy : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        inner ℝ (empirical (Q f)) f ≤ A * inner ℝ (empirical f) f)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (ε + δ)) / A) * ‖f‖ ^ 2 ≤ inner ℝ (empirical f) f := by
  apply target.quadratic_lower_on_targetL2Subspace_of_parametrix
    empirical Q hA _ henergy f hf
  intro v hv
  calc
    ‖v - empirical (Q v)‖ =
        ‖(v - population (Q v)) - (empirical (Q v) - population (Q v))‖ := by
      congr 1
      module
    _ ≤ ‖v - population (Q v)‖ + ‖empirical (Q v) - population (Q v)‖ :=
      norm_sub_le _ _
    _ ≤ ε * ‖v‖ + δ * ‖v‖ := by
      apply add_le_add (hpopulationDefect v hv)
      simpa only [sub_apply] using hempiricalPopulation v hv
    _ = (ε + δ) * ‖v‖ := by ring

/-- Operator-norm empirical-population comparison and a subspace parametrix
norm bound imply the action-error hypothesis of the preceding theorem. -/
theorem quadratic_lower_on_targetL2Subspace_of_populationParametrix_opNorm
    (target : RealTrigPolynomial)
    (empirical population Q : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {ε η B A : ℝ} (hη : 0 ≤ η) (hA : 0 < A)
    (hpopulationDefect : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        ‖f - population (Q f)‖ ≤ ε * ‖f‖)
    (hoperatorError : ‖empirical - population‖ ≤ η)
    (hparametrixNorm : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace → ‖Q f‖ ≤ B * ‖f‖)
    (henergy : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        inner ℝ (empirical (Q f)) f ≤ A * inner ℝ (empirical f) f)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (ε + η * B)) / A) * ‖f‖ ^ 2 ≤ inner ℝ (empirical f) f := by
  apply target.quadratic_lower_on_targetL2Subspace_of_populationParametrix
    empirical population Q hA hpopulationDefect _ henergy f hf
  intro v hv
  calc
    ‖(empirical - population) (Q v)‖ ≤ ‖empirical - population‖ * ‖Q v‖ :=
      (empirical - population).le_opNorm (Q v)
    _ ≤ η * (B * ‖v‖) := by
      exact mul_le_mul hoperatorError (hparametrixNorm v hv)
        (norm_nonneg _) hη
    _ = (η * B) * ‖v‖ := by ring

end RealTrigPolynomial

end

end MMNNTrain
