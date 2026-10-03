import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticConcreteEnergyENNRealLedger
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPointKernelDeterminantTail

/-!
The end-to-end point-kernel hidden-score small-box ledger with the new
conditional determinant tail installed.

The only non-probabilistic input is the explicit truncated-fiber determinant
margin on a measurable common-environment event.  This file makes no claim
that such an event has a useful rate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The literal point-kernel hidden-score box has a fully explicit conditional
tail once the truncated fiber mean has a stable determinant floor on a common
environment event. -/
theorem measure_hiddenKickFiveBox_le_innerKernel_concreteFiberDeterminantLedger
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
    (R rho : ℝ)
    (E : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ))
    (hE : MeasurableSet E) (hrho : 0 ≤ rho)
    (hresidual : ∀ e ∈ E, ∀ y,
      |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hmargin : ∀ e ∈ E, ∀ G : Matrix (Fin 5) (Fin 5) ℝ,
      (∀ i j, |G i j -
        outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed x a W i j| ≤ rho) →
      d ≤ G.det)
    {t : ℝ} (ht : 0 ≤ t) (hsigmaPos : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (finiteFiveAbsBoxEvent
        (initializationActualHiddenKickScoreFamily n r 5 target
          (fun j ↦ innerKernel fixed (x j)) a) t) ≤
      (((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (outerFeatureMatrixEnvironmentTuple n r) Eᶜ +
        ENNReal.ofReal
          ((∑ _k : Fin n, ∑ _i : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
            50 * Real.exp (-rho ^ 2 /
              (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
                (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
                (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W))))) +
        ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H)) +
        (ENNReal.ofReal eta +
          (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
            ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let ν : Measure (NonAmplitudeEnvironment n r) := μ.map (nonAmplitudeEnvironmentTuple n r)
  let D : Set (NonAmplitudeEnvironment n r) :=
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target
      (fun j ↦ innerKernel fixed (x j)) a d
  let q : ℝ :=
    (∑ _k : Fin n, ∑ _i : Fin r,
      2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
      50 * Real.exp (-rho ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
          (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)))
  have hdet : ν Dᶜ ≤ μ.map (outerFeatureMatrixEnvironmentTuple n r) Eᶜ +
      ENNReal.ofReal q := by
    simpa only [μ, ν, D, q] using
      measure_initialHiddenKickPointScoreDetEvent_compl_le_of_truncatedFiberMargin
        hn target fixed x a R W rho d htarget.measurable E hE hW hrho hresidual hmargin
  have hledger := measure_hiddenKickFiveBox_le_innerKernel_concreteEnergyLedger
    target fixed x a sigma delta eta d B A W H c hn hc htarget hB hA hW hH htargetBound
    htrace hsigma htraceHalf hexpTail ht hsigmaPos
  have hfinite : ν Dᶜ ≠ ∞ := measure_ne_top _ _
  calc
    μ (finiteFiveAbsBoxEvent
        (initializationActualHiddenKickScoreFamily n r 5 target
          (fun j ↦ innerKernel fixed (x j)) a) t) ≤
        ENNReal.ofReal (ν.real Dᶜ) + ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          (ENNReal.ofReal eta +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) := by
          simpa only [μ, ν, D] using hledger
    _ = ν Dᶜ + ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          (ENNReal.ofReal eta +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) := by
          rw [Measure.real, ENNReal.ofReal_toReal hfinite]
    _ ≤ (μ.map (outerFeatureMatrixEnvironmentTuple n r) Eᶜ + ENNReal.ofReal q) +
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
          (ENNReal.ofReal eta +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) := by
          gcongr
    _ = (((initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (outerFeatureMatrixEnvironmentTuple n r) Eᶜ + ENNReal.ofReal q) +
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H)) +
          (ENNReal.ofReal eta +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5) := by
          simp only [μ]
    _ = _ := by rfl

end

end MMNNTrain
