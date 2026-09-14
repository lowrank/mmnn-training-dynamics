import MMNNTrain.InitializedEntryTailMainTheorem
import MMNNTrain.InitializationTrigonometricFiveCovarianceFullEntryProbability

/-!
The initialized entry-tail certificate on the direct trigonometric covariance
lower-residual shell.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- The direct covariance/full-entry shell supplies the probability field of
an initialized entry-tail certificate.  The entry alternative and later
trajectory tail remain explicit analytic inputs. -/
noncomputable def initializedMMNNEntryTailCertificate_of_trigonometricFiveRowGramDetEvent
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H delta sigma residualFloor : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hn : n ≠ 0) (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ delta / 1875)
    (etaKick etaInfinity hessianBound nmu epsilon : ℝ)
    (hepsilon : 0 < epsilon) (hnmu : 0 < nmu)
    (hentry : ∀ z ∈ initializationFullEntryResidualL2LowerShellEvent target (n := n) (r := r)
      B A W H residualFloor,
      initializedMMNNPostEntryLoss (n := n) (r := r) target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss (n := n) (r := r) target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq (n := n) (r := r) target etaKick etaInfinity z 0)
    (htail : ∀ z ∈ initializationFullEntryResidualL2LowerShellEvent target (n := n) (r := r)
      B A W H residualFloor,
      ScheduledTrajectoryTailConditions
        (initializedMMNNPostEntryLoss (n := n) (r := r) target etaKick etaInfinity z)
        (initializedMMNNPostEntryGradientSq (n := n) (r := r) target etaKick etaInfinity z)
        etaKick etaInfinity hessianBound nmu) :
    InitializedMMNNEntryTailCertificate (n := n) (r := r) target etaKick etaInfinity hessianBound nmu
      epsilon where
  good := initializationFullEntryResidualL2LowerShellEvent target (n := n) (r := r) B A W H residualFloor
  failure := ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (nonAmplitudeEnvironmentTuple n r)
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r) delta)ᶜ +
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal)
  good_probability := target.one_sub_ofReal_fullEntryGaussianFailureBudget_add_trigonometricFiveRowGramDetEvent_charge_le
    B A W H delta hB hA hW hH hn hsigma hsigma_lower
  epsilon_pos := hepsilon
  nmu_pos := hnmu
  entry := hentry
  tail := htail

/-- The direct covariance/full-entry shell reaches the paper first-hitting
event once its explicit entry and trajectory-tail interfaces are supplied. -/
theorem highProbability_initializedMMNN_paperFirstHitting_of_trigonometricFiveRowGramDetEvent
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H delta sigma residualFloor : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hn : n ≠ 0) (hsigma : 0 < sigma) (hsigma_lower : sigma ^ 2 ≤ delta / 1875)
    (etaKick etaInfinity hessianBound nmu epsilon : ℝ)
    (hepsilon : 0 < epsilon) (hnmu : 0 < nmu)
    (hentry : ∀ z ∈ initializationFullEntryResidualL2LowerShellEvent target (n := n) (r := r)
      B A W H residualFloor,
      initializedMMNNPostEntryLoss (n := n) (r := r) target etaKick etaInfinity z 0 ≤ epsilon ∨
        nmu * initializedMMNNPostEntryLoss (n := n) (r := r) target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq (n := n) (r := r) target etaKick etaInfinity z 0)
    (htail : ∀ z ∈ initializationFullEntryResidualL2LowerShellEvent target (n := n) (r := r)
      B A W H residualFloor,
      ScheduledTrajectoryTailConditions
        (initializedMMNNPostEntryLoss (n := n) (r := r) target etaKick etaInfinity z)
        (initializedMMNNPostEntryGradientSq (n := n) (r := r) target etaKick etaInfinity z)
        etaKick etaInfinity hessianBound nmu) :
    1 - ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (nonAmplitudeEnvironmentTuple n r)
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := n) (r := r) delta)ᶜ +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * residualFloor)) ^ 5).toReal) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializedMMNNPaperFirstHittingEvent (n := n) (r := r) target etaKick etaInfinity nmu
          epsilon) := by
  exact highProbability_initializedMMNN_paperFirstHitting_of_entryTail target etaKick etaInfinity
    hessianBound nmu epsilon
    (target.initializedMMNNEntryTailCertificate_of_trigonometricFiveRowGramDetEvent B A W H delta
      sigma residualFloor hB hA hW hH hn hsigma hsigma_lower etaKick etaInfinity hessianBound nmu
      epsilon hepsilon hnmu hentry htail)

end RealTrigPolynomial

end

end MMNNTrain
