import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetNonneg
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticConcreteEnergyAntiConcentration
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticInnerKernelRowGramTraceTail

/-!
The `ENNReal` probability ledger for the point-kernel concrete hidden
quadratic event.

The covariance small-box estimate is naturally `ENNReal`-valued, whereas the
available determinant--full-entry comparison is a real-valued probability
ledger.  This file makes that conversion once, preserving every visible
charge: the determinant complement, the finite full-entry budget, the
Chernoff remainder charge, and the Gaussian small-box factor.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The literal point-kernel five-score box probability is bounded by the
row-Gram determinant failure, the full-entry Gaussian budget, and the
explicit Chernoff/Gaussian conditional small-ball charges. -/
theorem
    measure_hiddenKickFiveBox_le_innerKernel_concreteEnergyLedger
    {n r : ℕ} (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (sigma delta eta d B A W H c : ℝ) {targetBound : ℝ}
    (hn : n ≠ 0) (hc : 0 ≤ c) (htarget : Continuous target)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (htargetBound : ∀ y, |target y| ≤ targetBound)
    (htrace : 0 < sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n
      (B + targetBound) W)
    (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) *
      (d / sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n
        (B + targetBound) W ^ 4))
    (htraceHalf : c * sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W / 3 ≤
      1 / 2)
    (hexpTail : Real.exp (-(c * delta / 2) +
      c * sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W / 3) ≤ eta)
    {t : ℝ} (ht : 0 ≤ t) (hsigmaPos : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (finiteFiveAbsBoxEvent
        (initializationActualHiddenKickScoreFamily n r 5 target
          (fun j ↦ innerKernel fixed (x j)) a) t) ≤
      ENNReal.ofReal
          (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r)).real
            (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
              (fun j ↦ innerKernel fixed (x j)) a d)ᶜ) +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          (ENNReal.ofReal eta +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure (NonAmplitudeEnvironment n r) := μ.map (nonAmplitudeEnvironmentTuple n r)
  let D : Set (NonAmplitudeEnvironment n r) :=
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
      (fun j ↦ innerKernel fixed (x j)) a d
  let E : Set (NonAmplitudeEnvironment n r) :=
    sourceInitialHiddenKickQuadraticConcreteEnergyEvent target
      (fun j ↦ innerKernel fixed (x j)) a d
      (sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + targetBound) W)
      (sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W)
  have hsmall :
      μ (finiteFiveAbsBoxEvent
        (initializationActualHiddenKickScoreFamily n r 5 target
          (fun j ↦ innerKernel fixed (x j)) a) t) ≤
        ν Eᶜ +
          (ENNReal.ofReal eta +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) := by
    simpa only [μ, ν, E] using
      measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_concreteEnergyEvent
        target (fun j ↦ innerKernel fixed (x j)) a sigma delta eta d
        (sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n (B + targetBound) W)
        (sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W) c hn hc htarget
        (fun j ↦ continuous_innerKernel_right fixed (x j)) htrace hsigma htraceHalf hexpTail ht
        hsigmaPos
  have hreal : ν.real Eᶜ ≤ ν.real Dᶜ + fullEntryGaussianFailureBudget n r B A W H := by
    simpa only [μ, ν, D, E] using
      measureReal_map_sourceInitialHiddenKickQuadraticConcreteEnergyEvent_compl_le_det_add_budget
        hn target fixed x a d B A W H htarget hB hA hW hH htargetBound
  have hfailure : ν Eᶜ ≤ ENNReal.ofReal (ν.real Dᶜ) +
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    calc
      ENNReal.ofReal (ν.real Eᶜ) ≤ ENNReal.ofReal
          (ν.real Dᶜ + fullEntryGaussianFailureBudget n r B A W H) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (ν.real Dᶜ) +
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) :=
        ENNReal.ofReal_add ENNReal.toReal_nonneg
          (fullEntryGaussianFailureBudget_nonneg n r B A W H)
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveAbsBoxEvent
          (initializationActualHiddenKickScoreFamily n r 5 target
            (fun j ↦ innerKernel fixed (x j)) a) t) =
        μ (finiteFiveAbsBoxEvent
          (initializationActualHiddenKickScoreFamily n r 5 target
            (fun j ↦ innerKernel fixed (x j)) a) t) := rfl
    _ ≤ ν Eᶜ +
          (ENNReal.ofReal eta +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) := hsmall
    _ ≤ (ENNReal.ofReal (ν.real Dᶜ) +
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H)) +
          (ENNReal.ofReal eta +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) :=
      add_le_add_left hfailure _
    _ = ENNReal.ofReal
          (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
            (nonAmplitudeEnvironmentTuple n r)).real
            (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
              (fun j ↦ innerKernel fixed (x j)) a d)ᶜ) +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          (ENNReal.ofReal eta +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) := by
      simp only [ν, μ, D]

end

end MMNNTrain
