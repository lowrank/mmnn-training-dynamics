import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteInteriorDefect
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianBoundaryLayer
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianInitializedHardCutoffBoundaryDefect
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianNormalizedL2Partition
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianHardCutoffDefectL2Norm

/-!
# Concrete normalized L2 population-parametrix defect

The uniform interior estimate and the doubled endpoint-layer ledger are
assembled here into the manuscript's normalized `L²` population-parametrix
bound for the literal initialized hard-cutoff candidate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Inside the physical source interval, avoiding the two endpoint layers of
depth `d` puts a point in the corresponding closed interior interval. -/
theorem mem_postKickPopulationInterior_of_mem_source_of_not_mem_boundaryLayer
    {d x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hboundary : x ∉ postKickPopulationBoundaryLayer d) :
    x ∈ Icc (-1 + d) (1 - d) := by
  unfold postKickPopulationBoundaryLayer at hboundary
  constructor
  · by_contra h
    apply hboundary
    left
    exact ⟨hx.1, le_of_not_ge h⟩
  · by_contra h
    apply hboundary
    right
    exact ⟨le_of_not_ge h, hx.2⟩

/-- Explicit integral-of-square population-parametrix defect bound. -/
theorem integral_sq_initializationPostFirstKick_affineHardCutoffParametrixDefect_le
    {n r : ℕ} (hr : r ≠ 0)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion d : ℝ)
    {lower upper scale U a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hd : 0 ≤ d) (h2d : 2 * d ≤ 2)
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
    let Theta := initializationPostFirstKickHiddenCurveContinuousMap
      (r := r) target expansion z
    let tangent := initializationPostFirstKickTangentVector target expansion z
    let v : ℝ → ℝ := fun y ↦ a + b * target.eval y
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
    let tail :=
      Real.exp (-(a0 / 2) * U ^ 2) * Real.sqrt (Real.pi / (a0 / 2))
    let E := (1 / 4 : ℝ) *
      (postKickPopulationGaussianLocalMomentErrorBound
        C1 C2 scale P a0 a1 + P * tail + P * tail)
    let V := |a| + |b| * target.coefficientSum
    let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
    ∫ x, (postKickPopulationParametrixDefect r Theta v
        (postKickPopulationGaussianHardCutoffCandidate d scale tangent v) x) ^ 2
        ∂normalizedIntervalMeasure ≤
      E ^ 2 + (V + C / 2) ^ 2 * (2 * d) := by
  dsimp only
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap
    (r := r) target expansion z
  let tangent := initializationPostFirstKickTangentVector target expansion z
  let v : ℝ → ℝ := fun y ↦ a + b * target.eval y
  let h := postKickPopulationGaussianHardCutoffCandidate d scale tangent v
  let f := postKickPopulationParametrixDefect r Theta v h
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
  let tail := Real.exp (-(a0 / 2) * U ^ 2) *
    Real.sqrt (Real.pi / (a0 / 2))
  let E := (1 / 4 : ℝ) *
    (postKickPopulationGaussianLocalMomentErrorBound
      C1 C2 scale P a0 a1 + P * tail + P * tail)
  let V := |a| + |b| * target.coefficientSum
  let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
  have hrPos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (mul_nonneg (Nat.cast_nonneg n)
        (postFirstKickHiddenWeightCoordinateUpper_nonneg
          n r B A W H target expansion hB hA hW hH))
  have hC1 : 0 ≤ C1 := by
    exact postKickPopulationAffineProfileVariationCoefficient_nonneg
      hr hscale.ne' hupper
        (mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (Nat.cast_nonneg n)
            (postFirstKickHiddenWeightCoordinateUpper_nonneg
              n r B A W H target expansion hB hA hW hH))) target a b
  have hC2 : 0 ≤ C2 :=
    postKickPopulationLocalKernelErrorCoefficient_nonneg
      hr hscale hM hupper hU
  have hP : 0 ≤ P := by
    dsimp only [P]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hupper)
        (add_nonneg (abs_nonneg a)
          (mul_nonneg (abs_nonneg b) target.coefficientSum_nonneg)))
      (mul_nonneg (Real.sqrt_nonneg _) hscale.le)
  have ha0 : 0 < a0 := by
    dsimp only [a0]
    positivity
  have ha1 : 0 < a1 := by
    dsimp only [a1]
    positivity
  have htail : 0 ≤ tail := by
    dsimp only [tail]
    positivity
  have hlocalError : 0 ≤ postKickPopulationGaussianLocalMomentErrorBound
      C1 C2 scale P a0 a1 := by
    unfold postKickPopulationGaussianLocalMomentErrorBound
    rw [abs_of_nonneg hP]
    positivity
  have hE : 0 ≤ E := by
    dsimp only [E]
    positivity
  have hf : MemLp f 2 normalizedIntervalMeasure := by
    exact initializationPostFirstKick_affineTargetHardCutoffDefect_memLpTwo
      hr target expansion hlower hupper hscale hd hzLower hzUpper
  have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
      (1 / 2 : ENNReal)
  have hoff : ∀ᵐ x ∂(normalizedIntervalMeasure.restrict
      (postKickPopulationBoundaryLayer (2 * d))ᶜ), |f x| ≤ E := by
    have hsource' : ∀ᵐ x ∂(normalizedIntervalMeasure.restrict
        (postKickPopulationBoundaryLayer (2 * d))ᶜ), x ∈ Icc (-1 : ℝ) 1 :=
      ae_mono Measure.restrict_le_self hsource
    have hout := ae_restrict_mem
      (measurableSet_postKickPopulationBoundaryLayer (2 * d)).compl
      (μ := normalizedIntervalMeasure)
    filter_upwards [hsource', hout] with x hx hout
    have hxInterior : x ∈ Icc (-1 + 2 * d) (1 - 2 * d) :=
      mem_postKickPopulationInterior_of_mem_source_of_not_mem_boundaryLayer
        hx (by simpa only [mem_compl_iff] using hout)
    have hpoint :=
      abs_initializationPostFirstKick_affineHardCutoffParametrixDefect_le
        hr B A W H hB hA hW hH z hz target expansion d
          hlower hupper hscale hU hzLower hzUpper hxInterior hwindow hcalibration
          (x := x) (U := U) (scale := scale) (a := a) (b := b)
    simpa only [Theta, tangent, v, h, f, tangentLipschitz, C1, M, C2,
      P, a0, a1, tail, E] using hpoint
  have hboundary :
      ∫ x, f x ^ 2 ∂(normalizedIntervalMeasure.restrict
          (postKickPopulationBoundaryLayer (2 * d))) ≤
        (V + C / 2) ^ 2 * (2 * d) := by
    have hbound :=
      integral_sq_restrict_boundaryLayer_two_mul_d_initializedHardCutoffDefect_le
        hr target expansion hlower hupper hscale hd h2d hzLower hzUpper
        (d := d) (scale := scale) (a := a) (b := b)
    simpa only [Theta, tangent, v, h, f, V, C] using hbound
  exact integral_sq_normalizedIntervalMeasure_le_sq_add_boundaryLayer
    hf hE hoff hboundary

/-- The preceding square-integral estimate as a norm bound for the concrete
normalized source `L²` defect. -/
theorem norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le
    {n r : ℕ} (hr : r ≠ 0)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion d : ℝ)
    {lower upper scale U a b : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hscale : 0 < scale) (hU : 0 ≤ U)
    (hd : 0 ≤ d) (h2d : 2 * d ≤ 2)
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
    let tail := Real.exp (-(a0 / 2) * U ^ 2) *
      Real.sqrt (Real.pi / (a0 / 2))
    let E := (1 / 4 : ℝ) *
      (postKickPopulationGaussianLocalMomentErrorBound
        C1 C2 scale P a0 a1 + P * tail + P * tail)
    let V := |a| + |b| * target.coefficientSum
    let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
    ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
      (a := a) (b := b)
      hr target expansion hlower hupper hscale hd hzLower hzUpper‖ ≤
      Real.sqrt (E ^ 2 + (V + C / 2) ^ 2 * (2 * d)) := by
  dsimp only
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
  let tail := Real.exp (-(a0 / 2) * U ^ 2) *
    Real.sqrt (Real.pi / (a0 / 2))
  let E := (1 / 4 : ℝ) *
    (postKickPopulationGaussianLocalMomentErrorBound
      C1 C2 scale P a0 a1 + P * tail + P * tail)
  let V := |a| + |b| * target.coefficientSum
  let C := 4 * upper * V / Real.sqrt (6 * Real.pi * (r : ℝ))
  let R := E ^ 2 + (V + C / 2) ^ 2 * (2 * d)
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact add_nonneg (sq_nonneg E)
      (mul_nonneg (sq_nonneg (V + C / 2))
        (mul_nonneg (by norm_num) hd))
  have hsq :
      (∫ x, (postKickPopulationParametrixDefect r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (fun y ↦ a + b * target.eval y)
        (postKickPopulationGaussianHardCutoffCandidate d scale
          (initializationPostFirstKickTangentVector target expansion z)
          (fun y ↦ a + b * target.eval y)) x) ^ 2
          ∂normalizedIntervalMeasure) ≤ R := by
    have hbound :=
      integral_sq_initializationPostFirstKick_affineHardCutoffParametrixDefect_le
        hr B A W H hB hA hW hH z hz target expansion d
          hlower hupper hscale hU hd h2d hwindow hzLower hzUpper hcalibration
          (U := U) (scale := scale) (a := a) (b := b)
    simpa only [tangentLipschitz, C1, M, C2, P, a0, a1, tail, E, V, C, R]
      using hbound
  apply norm_initializationPostFirstKickAffineTargetHardCutoffDefectL2_le_of_integral_sq_le
    hr target expansion hlower hupper hscale hd hzLower hzUpper
    (ε := Real.sqrt R) (Real.sqrt_nonneg R)
  rw [Real.sq_sqrt hR]
  exact hsq

end

end MMNNTrain
