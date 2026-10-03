import MMNNTrain.Model.Target.TargetParametrixEmpiricalPopulationRidgeTransfer
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteOperatorParametrix
import MMNNTrain.Model.Target.TargetCenteredFiniteRank
import MMNNTrain.Model.Target.TargetCenteredPointwiseEnvelope

/-!
# Concrete target-space population parametrix ridge bridge

The literal initialized hard-cutoff candidates for the constant and centered
target directions define a bounded rank-two operator on source `L²`.  On the
actual target subspace this operator recovers the corresponding literal
affine hard-cutoff candidate, so the concrete population defect estimate can
feed the empirical-population ridge transfer without a point-evaluation map
on arbitrary `L²` representatives.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The literal hard-cutoff parametrix, extended from the target subspace to
all source `L²` by the constant and centered-target Riesz coordinates. -/
def initializationPostFirstKickTargetHardCutoffParametrixOperator
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  ContinuousLinearMap.smulRight (innerSL ℝ oneL2)
      (initializationPostFirstKickAffineTargetHardCutoffCandidateL2
        (a := 1) (b := 0)
        hr target expansion hlower hupper hscale hd hzLower hzUpper) +
    ContinuousLinearMap.smulRight target.centeredTargetL2Coordinate
      (initializationPostFirstKickAffineTargetHardCutoffCandidateL2
        (a := -target.cosine 0) (b := 1)
        hr target expansion hlower hupper hscale hd hzLower hzUpper)

/-- The `L²` affine representative agrees with centered-coordinate synthesis. -/
theorem affineTargetL2_sub_cosine_synthesis
    (target : RealTrigPolynomial) (a b : ℝ) :
    affineTargetL2 target (a - b * target.cosine 0) b =
      target.centeredTargetL2Synthesis a b := by
  apply Lp.ext
  filter_upwards [affineTargetL2_coeFn_ae target (a - b * target.cosine 0) b,
    target.centeredTargetL2Synthesis_coeFn_ae a b] with x haffine hsynthesis
  rw [haffine, hsynthesis]
  ring

/-- Literal hard-cutoff candidate synthesis is linear in the two centered
target coefficients. -/
theorem initializationPostFirstKickAffineTargetHardCutoffCandidateL2_synthesis
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    a • initializationPostFirstKickAffineTargetHardCutoffCandidateL2
        (a := 1) (b := 0)
        hr target expansion hlower hupper hscale hd hzLower hzUpper +
      b • initializationPostFirstKickAffineTargetHardCutoffCandidateL2
        (a := -target.cosine 0) (b := 1)
        hr target expansion hlower hupper hscale hd hzLower hzUpper =
      initializationPostFirstKickAffineTargetHardCutoffCandidateL2
        (a := a - b * target.cosine 0) (b := b)
        hr target expansion hlower hupper hscale hd hzLower hzUpper := by
  let q0 := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
    (a := 1) (b := 0)
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  let q1 := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
    (a := -target.cosine 0) (b := 1)
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  let qab := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
    (a := a - b * target.cosine 0) (b := b)
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  change a • q0 + b • q1 = qab
  have hq0 : (q0 : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure]
      postKickPopulationGaussianHardCutoffCandidate d scale
        (initializationPostFirstKickTangentVector target expansion z)
        (fun x ↦ 1 + 0 * target.eval x) := by
    simpa only [q0] using
      initializationPostFirstKickAffineTargetHardCutoffCandidateL2_coeFn_ae
        (a := 1) (b := 0)
        hr target expansion hlower hupper hscale hd hzLower hzUpper
  have hq1 : (q1 : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure]
      postKickPopulationGaussianHardCutoffCandidate d scale
        (initializationPostFirstKickTangentVector target expansion z)
        (fun x ↦ -target.cosine 0 + 1 * target.eval x) := by
    simpa only [q1] using
      initializationPostFirstKickAffineTargetHardCutoffCandidateL2_coeFn_ae
        (a := -target.cosine 0) (b := 1)
        hr target expansion hlower hupper hscale hd hzLower hzUpper
  have hqab : (qab : ℝ → ℝ) =ᵐ[normalizedIntervalMeasure]
      postKickPopulationGaussianHardCutoffCandidate d scale
        (initializationPostFirstKickTangentVector target expansion z)
        (fun x ↦ a - b * target.cosine 0 + b * target.eval x) := by
    simpa only [qab] using
      initializationPostFirstKickAffineTargetHardCutoffCandidateL2_coeFn_ae
        (a := a - b * target.cosine 0) (b := b)
        hr target expansion hlower hupper hscale hd hzLower hzUpper
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (a • q0) (b • q1), Lp.coeFn_smul a q0,
    Lp.coeFn_smul b q1, hq0, hq1, hqab]
      with x hadd ha hb hzero hcentered hab
  rw [hadd, Pi.add_apply, ha, hb, Pi.smul_apply, Pi.smul_apply,
    hzero, hcentered, hab]
  simp only [smul_eq_mul]
  unfold postKickPopulationGaussianHardCutoffCandidate
    postKickPopulationGaussianParametrixCandidate
    postKickPopulationGaussianParametrixProfile
  ring

/-- On centered target synthesis, the rank-two operator is exactly the
literal affine hard-cutoff candidate. -/
theorem initializationPostFirstKickTargetHardCutoffParametrixOperator_synthesis
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (henergy : target.centeredTargetL2Energy ≠ 0) :
    initializationPostFirstKickTargetHardCutoffParametrixOperator
        hr target expansion hlower hupper hscale hd hzLower hzUpper
        (target.centeredTargetL2Synthesis a b) =
      initializationPostFirstKickAffineTargetHardCutoffCandidateL2
        (a := a - b * target.cosine 0) (b := b)
        hr target expansion hlower hupper hscale hd hzLower hzUpper := by
  have hone : inner ℝ oneL2 (target.centeredTargetL2Synthesis a b) = a := by
    unfold centeredTargetL2Synthesis
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      inner_oneL2_self_eq_one, target.inner_oneL2_centeredTargetL2_eq_zero]
    simp
  simp only [initializationPostFirstKickTargetHardCutoffParametrixOperator,
    add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hone,
    target.centeredTargetL2Coordinate_synthesis henergy]
  exact initializationPostFirstKickAffineTargetHardCutoffCandidateL2_synthesis
    hr target expansion hlower hupper hscale hd hzLower hzUpper

/-- The strongest direct deterministic ridge transfer from the concrete
hard-cutoff defect.  The remaining analytic inputs are the uniform relative
defect budget, empirical-population action comparison, and empirical energy
domination displayed explicitly below. -/
theorem quadratic_lower_on_targetL2Subspace_of_concreteHardCutoffParametrix
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d ε δ A : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : target.centeredTargetL2Energy ≠ 0)
    (empirical : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure) (hA : 0 < A)
    (hconcreteDefect : ∀ a b : ℝ,
      ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
        (a := a - b * target.cosine 0) (b := b)
        hr target expansion hlower hupper hscale hd hzLower hzUpper‖ ≤
          ε * ‖target.centeredTargetL2Synthesis a b‖)
    (hempiricalPopulation : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        ‖(empirical - postKickPopulationGaussianCovarianceOperator hr
          (initializationPostFirstKickHiddenCurveContinuousMap target expansion z))
            (initializationPostFirstKickTargetHardCutoffParametrixOperator
              hr target expansion hlower hupper hscale hd hzLower hzUpper f)‖ ≤
          δ * ‖f‖)
    (henergy : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        inner ℝ (empirical
          (initializationPostFirstKickTargetHardCutoffParametrixOperator
            hr target expansion hlower hupper hscale hd hzLower hzUpper f)) f ≤
          A * inner ℝ (empirical f) f)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (ε + δ)) / A) * ‖f‖ ^ 2 ≤ inner ℝ (empirical f) f := by
  let population := postKickPopulationGaussianCovarianceOperator hr
    (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
  let Q := initializationPostFirstKickTargetHardCutoffParametrixOperator
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  apply target.quadratic_lower_on_targetL2Subspace_of_populationParametrix
    empirical population Q hA _ hempiricalPopulation henergy f hf
  intro v hv
  rcases target.exists_centeredTargetL2Synthesis_eq_of_mem hv with ⟨a, b, hab⟩
  subst v
  dsimp only [Q]
  rw [target.initializationPostFirstKickTargetHardCutoffParametrixOperator_synthesis
    hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy]
  rw [← target.affineTargetL2_sub_cosine_synthesis]
  rw [← initializationPostFirstKickAffineTargetHardCutoffDefectL2_eq_operatorDefect
    hr target expansion hlower hupper hscale hd hzLower hzUpper]
  simpa only [target.affineTargetL2_sub_cosine_synthesis] using hconcreteDefect a b

/-- Operator-norm form of the concrete hard-cutoff ridge transfer. -/
theorem quadratic_lower_on_targetL2Subspace_of_concreteHardCutoffParametrix_opNorm
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d ε η B A : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : target.centeredTargetL2Energy ≠ 0)
    (empirical : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure) (hη : 0 ≤ η) (hA : 0 < A)
    (hconcreteDefect : ∀ a b : ℝ,
      ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
        (a := a - b * target.cosine 0) (b := b)
        hr target expansion hlower hupper hscale hd hzLower hzUpper‖ ≤
          ε * ‖target.centeredTargetL2Synthesis a b‖)
    (hoperatorError :
      ‖empirical - postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ η)
    (hparametrixNorm : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        ‖initializationPostFirstKickTargetHardCutoffParametrixOperator
          hr target expansion hlower hupper hscale hd hzLower hzUpper f‖ ≤ B * ‖f‖)
    (henergy : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        inner ℝ (empirical
          (initializationPostFirstKickTargetHardCutoffParametrixOperator
            hr target expansion hlower hupper hscale hd hzLower hzUpper f)) f ≤
          A * inner ℝ (empirical f) f)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (ε + η * B)) / A) * ‖f‖ ^ 2 ≤ inner ℝ (empirical f) f := by
  apply target.quadratic_lower_on_targetL2Subspace_of_concreteHardCutoffParametrix
    hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy
      empirical hA hconcreteDefect _ henergy f hf
  intro v hv
  calc
    ‖(empirical - postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z))
        (initializationPostFirstKickTargetHardCutoffParametrixOperator
          hr target expansion hlower hupper hscale hd hzLower hzUpper v)‖ ≤
      ‖empirical - postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ *
          ‖initializationPostFirstKickTargetHardCutoffParametrixOperator
            hr target expansion hlower hupper hscale hd hzLower hzUpper v‖ :=
      (empirical - postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)).le_opNorm _
    _ ≤ η * (B * ‖v‖) := by
      exact mul_le_mul hoperatorError (hparametrixNorm v hv) (norm_nonneg _) hη
    _ = (η * B) * ‖v‖ := by ring

end RealTrigPolynomial

end

end MMNNTrain
