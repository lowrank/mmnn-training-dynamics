import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteTargetParametrixRidge
import MMNNTrain.Model.Target.TargetCenteredCoordinateCoercivity

/-!
# Concrete target-parametrix calibration

The constant and centered-target basis defects calibrate the whole target
subspace by exact finite-dimensional coefficient coercivity.  This removes
the coefficientwise defect and parametrix-norm premises from the concrete
ridge bridge.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- Exact two-basis population-defect calibration constant. -/
def initializationPostFirstKickTargetHardCutoffDefectConstant
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) : ℝ :=
  ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
      (a := 1) (b := 0)
      hr target expansion hlower hupper hscale hd hzLower hzUpper‖ +
    Real.sqrt target.centeredTargetL2Energy⁻¹ *
      ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
        (a := -target.cosine 0) (b := 1)
        hr target expansion hlower hupper hscale hd hzLower hzUpper‖

/-- Exact two-basis norm calibration constant for the hard-cutoff parametrix. -/
def initializationPostFirstKickTargetHardCutoffParametrixNormConstant
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) : ℝ :=
  ‖initializationPostFirstKickAffineTargetHardCutoffCandidateL2
      (a := 1) (b := 0)
      hr target expansion hlower hupper hscale hd hzLower hzUpper‖ +
    Real.sqrt target.centeredTargetL2Energy⁻¹ *
      ‖initializationPostFirstKickAffineTargetHardCutoffCandidateL2
        (a := -target.cosine 0) (b := 1)
        hr target expansion hlower hupper hscale hd hzLower hzUpper‖

/-- Closed scalar radius appearing in the concrete affine `L²` defect theorem. -/
def initializationPostFirstKickAffineHardCutoffDefectRadius
    (n r : ℕ) (B A W H : ℝ) (target : RealTrigPolynomial)
    (expansion lower upper scale U d a b : ℝ) : ℝ :=
  let tangentLipschitz := Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  let C1 := postKickPopulationAffineProfileVariationCoefficient
    r scale upper tangentLipschitz target a b
  let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
    postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
  let C2 := postKickPopulationLocalKernelErrorCoefficient r scale M upper U
  let P := 4 * upper * (|a| + |b| * target.coefficientSum) /
    (Real.sqrt (6 * Real.pi * (r : ℝ)) * scale)
  let a0 := lower / (6 * (r : ℝ) * scale ^ 2)
  let a1 := lower / (12 * (r : ℝ) * scale ^ 2)
  let tail := Real.exp (-(a0 / 2) * U ^ 2) * Real.sqrt (Real.pi / (a0 / 2))
  let localError := postKickPopulationGaussianLocalMomentErrorBound C1 C2 scale P a0 a1
  let E := (1 / 4 : ℝ) * (localError + P * tail + P * tail)
  let V := |a| + |b| * target.coefficientSum
  let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
  Real.sqrt (E ^ 2 + (V + C / 2) ^ 2 * (2 * d))

/-- The exact two-basis defect calibration is bounded by two fully explicit
instances of the concrete analytic defect radius. -/
theorem initializationPostFirstKickTargetHardCutoffDefectConstant_le_explicit
    {n r : ℕ} (hr : r ≠ 0)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {lower upper scale U d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hU : 0 ≤ U) (hd : 0 ≤ d) (h2d : 2 * d ≤ 2)
    (hwindow : U / scale ≤ d)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcalibration :
      let M := 2 * Real.sqrt (r : ℝ) * ((n : ℝ) *
        postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion)
      M * (2 * (U / scale) * upper + M * (U / scale) ^ 2) ≤
        (Real.sqrt lower) ^ 2 / 2) :
    initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper ≤
      initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
          expansion lower upper scale U d 1 0 +
        Real.sqrt target.centeredTargetL2Energy⁻¹ *
          initializationPostFirstKickAffineHardCutoffDefectRadius n r B A W H target
            expansion lower upper scale U d (-target.cosine 0) 1 := by
  unfold initializationPostFirstKickTargetHardCutoffDefectConstant
  apply add_le_add
  · simpa only [initializationPostFirstKickAffineHardCutoffDefectRadius] using
      norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le
        hr B A W H hB hA hW hH z hz target expansion d hlower hupper hscale hU hd h2d
          hwindow hzLower hzUpper hcalibration (a := 1) (b := 0) (U := U)
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simpa only [initializationPostFirstKickAffineHardCutoffDefectRadius] using
      norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le
        hr B A W H hB hA hW hH z hz target expansion d hlower hupper hscale hU hd h2d
          hwindow hzLower hzUpper hcalibration
          (a := -target.cosine 0) (b := 1) (U := U)

private theorem abs_centeredSynthesis_constantCoordinate_le
    (target : RealTrigPolynomial) (a b : ℝ) :
    |a| ≤ ‖target.centeredTargetL2Synthesis a b‖ := by
  apply (sq_le_sq₀ (abs_nonneg a) (norm_nonneg _)).mp
  simpa only [sq_abs] using target.centeredTargetL2_constantCoordinate_le_norm_sq a b

private theorem abs_centeredSynthesis_centeredCoordinate_le
    (target : RealTrigPolynomial) (a b : ℝ)
    (henergy : 0 < target.centeredTargetL2Energy) :
    |b| ≤ Real.sqrt target.centeredTargetL2Energy⁻¹ *
      ‖target.centeredTargetL2Synthesis a b‖ := by
  let E := target.centeredTargetL2Energy
  let N := ‖target.centeredTargetL2Synthesis a b‖
  have hEinv : 0 ≤ E⁻¹ := inv_nonneg.mpr henergy.le
  have hb := target.centeredTargetL2_coordinate_sq_le_energy_inv_mul_norm_sq
    a b henergy
  have hsqrt : (Real.sqrt E⁻¹) ^ 2 = E⁻¹ := Real.sq_sqrt hEinv
  have hright : 0 ≤ Real.sqrt E⁻¹ * N := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg b) hright).mp
  rw [sq_abs, mul_pow, hsqrt]
  simpa only [E, N] using hb

/-- The concrete population defect is linear in centered target coordinates. -/
theorem initializationPostFirstKickAffineTargetHardCutoffDefectL2_synthesis
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    initializationPostFirstKickAffineTargetHardCutoffDefectL2
        (a := a - b * target.cosine 0) (b := b)
        hr target expansion hlower hupper hscale hd hzLower hzUpper =
      a • initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := 1) (b := 0)
          hr target expansion hlower hupper hscale hd hzLower hzUpper +
        b • initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hd hzLower hzUpper := by
  let population := postKickPopulationGaussianCovarianceOperator hr
    (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
  let q0 := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
    (a := 1) (b := 0) hr target expansion hlower hupper hscale hd hzLower hzUpper
  let q1 := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
    (a := -target.cosine 0) (b := 1)
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  let qab := initializationPostFirstKickAffineTargetHardCutoffCandidateL2
    (a := a - b * target.cosine 0) (b := b)
    hr target expansion hlower hupper hscale hd hzLower hzUpper
  rw [initializationPostFirstKickAffineTargetHardCutoffDefectL2_eq_operatorDefect
    hr target expansion hlower hupper hscale hd hzLower hzUpper]
  rw [initializationPostFirstKickAffineTargetHardCutoffDefectL2_eq_operatorDefect
    (a := 1) (b := 0) hr target expansion hlower hupper hscale hd hzLower hzUpper]
  rw [initializationPostFirstKickAffineTargetHardCutoffDefectL2_eq_operatorDefect
    (a := -target.cosine 0) (b := 1)
    hr target expansion hlower hupper hscale hd hzLower hzUpper]
  rw [target.affineTargetL2_sub_cosine_synthesis]
  have hq : qab = a • q0 + b • q1 := by
    symm
    exact initializationPostFirstKickAffineTargetHardCutoffCandidateL2_synthesis
      hr target expansion hlower hupper hscale hd hzLower hzUpper
  have htarget0 : affineTargetL2 target 1 0 = target.centeredTargetL2Synthesis 1 0 := by
    simpa using target.affineTargetL2_sub_cosine_synthesis 1 0
  have htarget1 : affineTargetL2 target (-target.cosine 0) 1 =
      target.centeredTargetL2Synthesis 0 1 := by
    simpa using target.affineTargetL2_sub_cosine_synthesis 0 1
  change target.centeredTargetL2Synthesis a b - population qab =
    a • (affineTargetL2 target 1 0 - population q0) +
      b • (affineTargetL2 target (-target.cosine 0) 1 - population q1)
  rw [hq, map_add, map_smul, map_smul, htarget0, htarget1]
  unfold centeredTargetL2Synthesis
  module

/-- Exact basis calibration gives a uniform relative population defect on
the whole target subspace. -/
theorem norm_initializationPostFirstKick_targetHardCutoffDefect_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (henergy : 0 < target.centeredTargetL2Energy) :
    ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
        (a := a - b * target.cosine 0) (b := b)
        hr target expansion hlower hupper hscale hd hzLower hzUpper‖ ≤
      initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper *
        ‖target.centeredTargetL2Synthesis a b‖ := by
  rw [initializationPostFirstKickAffineTargetHardCutoffDefectL2_synthesis
    hr target expansion hlower hupper hscale hd hzLower hzUpper]
  calc
    ‖a • initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := 1) (b := 0)
          hr target expansion hlower hupper hscale hd hzLower hzUpper +
        b • initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hd hzLower hzUpper‖ ≤
      |a| * ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := 1) (b := 0)
          hr target expansion hlower hupper hscale hd hzLower hzUpper‖ +
        |b| * ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hd hzLower hzUpper‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
        (a • initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := 1) (b := 0)
          hr target expansion hlower hupper hscale hd hzLower hzUpper)
        (b • initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hd hzLower hzUpper)
    _ ≤ _ := by
      dsimp only [initializationPostFirstKickTargetHardCutoffDefectConstant]
      have ha := abs_centeredSynthesis_constantCoordinate_le target a b
      have hb := abs_centeredSynthesis_centeredCoordinate_le target a b henergy
      nlinarith [norm_nonneg (initializationPostFirstKickAffineTargetHardCutoffDefectL2
        (a := 1) (b := 0)
        hr target expansion hlower hupper hscale hd hzLower hzUpper),
        norm_nonneg (initializationPostFirstKickAffineTargetHardCutoffDefectL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hd hzLower hzUpper)]

/-- Exact basis calibration also bounds the concrete rank-two parametrix on
the whole target subspace. -/
theorem norm_initializationPostFirstKick_targetHardCutoffParametrix_le
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (henergy : 0 < target.centeredTargetL2Energy)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ‖initializationPostFirstKickTargetHardCutoffParametrixOperator
        hr target expansion hlower hupper hscale hd hzLower hzUpper f‖ ≤
      initializationPostFirstKickTargetHardCutoffParametrixNormConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper * ‖f‖ := by
  rcases target.exists_centeredTargetL2Synthesis_eq_of_mem hf with ⟨a, b, rfl⟩
  rw [target.initializationPostFirstKickTargetHardCutoffParametrixOperator_synthesis
    hr expansion hlower hupper hscale hd hzLower hzUpper henergy.ne']
  rw [← initializationPostFirstKickAffineTargetHardCutoffCandidateL2_synthesis
    hr target expansion hlower hupper hscale hd hzLower hzUpper]
  calc
    ‖a • initializationPostFirstKickAffineTargetHardCutoffCandidateL2
          (a := 1) (b := 0)
          hr target expansion hlower hupper hscale hd hzLower hzUpper +
        b • initializationPostFirstKickAffineTargetHardCutoffCandidateL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hd hzLower hzUpper‖ ≤
      |a| * ‖initializationPostFirstKickAffineTargetHardCutoffCandidateL2
          (a := 1) (b := 0)
          hr target expansion hlower hupper hscale hd hzLower hzUpper‖ +
        |b| * ‖initializationPostFirstKickAffineTargetHardCutoffCandidateL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hd hzLower hzUpper‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
        (a • initializationPostFirstKickAffineTargetHardCutoffCandidateL2
          (a := 1) (b := 0)
          hr target expansion hlower hupper hscale hd hzLower hzUpper)
        (b • initializationPostFirstKickAffineTargetHardCutoffCandidateL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hd hzLower hzUpper)
    _ ≤ _ := by
      dsimp only [initializationPostFirstKickTargetHardCutoffParametrixNormConstant]
      have ha := abs_centeredSynthesis_constantCoordinate_le target a b
      have hb := abs_centeredSynthesis_centeredCoordinate_le target a b henergy
      nlinarith [norm_nonneg (initializationPostFirstKickAffineTargetHardCutoffCandidateL2
        (a := 1) (b := 0)
        hr target expansion hlower hupper hscale hd hzLower hzUpper),
        norm_nonneg (initializationPostFirstKickAffineTargetHardCutoffCandidateL2
          (a := -target.cosine 0) (b := 1)
          hr target expansion hlower hupper hscale hd hzLower hzUpper)]

/-- Fully calibrated deterministic ridge theorem.  The coefficientwise
population-defect and parametrix-norm premises have been discharged; only the
empirical operator comparison and empirical energy domination remain. -/
theorem quadratic_lower_on_targetL2Subspace_of_calibratedConcreteHardCutoffParametrix
    {n r : ℕ} (hr : r ≠ 0) (target : RealTrigPolynomial)
    (expansion : ℝ) {lower upper scale d η A : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale)
    (hd : 0 ≤ d) {z : InitializationCoordinate n r → ℝ}
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (empirical : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure) (hη : 0 ≤ η) (hA : 0 < A)
    (hoperatorError :
      ‖empirical - postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤ η)
    (henergy : ∀ f : Lp ℝ 2 normalizedIntervalMeasure,
      f ∈ target.targetL2Subspace →
        inner ℝ (empirical
          (initializationPostFirstKickTargetHardCutoffParametrixOperator
            hr target expansion hlower hupper hscale hd hzLower hzUpper f)) f ≤
          A * inner ℝ (empirical f) f)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ((1 - (initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper +
      η * initializationPostFirstKickTargetHardCutoffParametrixNormConstant
        hr target expansion hlower hupper hscale hd hzLower hzUpper)) / A) *
      ‖f‖ ^ 2 ≤ inner ℝ (empirical f) f := by
  apply target.quadratic_lower_on_targetL2Subspace_of_concreteHardCutoffParametrix_opNorm
    hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy.ne'
      empirical hη hA _ hoperatorError _ henergy f hf
  · intro a b
    exact target.norm_initializationPostFirstKick_targetHardCutoffDefect_le
      hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy
  · intro v hv
    exact target.norm_initializationPostFirstKick_targetHardCutoffParametrix_le
      hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy v hv

end RealTrigPolynomial

end

end MMNNTrain
