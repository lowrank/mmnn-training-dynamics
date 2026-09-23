import MMNNTrain.InitializationStoppedRegionFullEntryProbability
import MMNNTrain.InitializationFullEntryManuscriptBudgetResidualLocalHitting

/-!
The residual-local direct-Taylor route to a stopped-region certificate.

The certificate interface formerly retained a uniform product-tangent-energy
premise.  The existing residual-local determinant estimate proves that exact
product-energy inequality at each point of the stopped ball, so this file
installs the conversion without postulating a covariance ridge on all of L2.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- On full entry, a direct-Taylor determinant and a relative residual bound
on the transported ball give the literal product-tangent-energy lower field.
The relative-residual estimate is still the genuine moving-feature input. -/
theorem fullEntryEvent_productTangentKernelEnergyLowerOnTrainableBall_of_residualLocalDet
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity rho q : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hetaKick : 0 ≤ etaKick) (hn : n ≠ 0)
    (hrho : 0 ≤ rho) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (M : ℕ) {δ τ d : ℝ}
    (hδ : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ)
    (hτ : 0 < τ) (hd : 0 ≤ d)
    (hdet : d ≤ (target.directTaylorHighTargetGram
      (nonAmplitudeEnvironmentTuple n r z) M τ).det)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hq : q =
      (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)
    (hresidual : ∀ parameters,
      trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
        etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 →
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        relativeError * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖) :
    ProductTangentKernelEnergyLowerOnTrainableBall (decodeInitialization z).1
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
      target.eval (3 * rho / 4)
      (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q) := by
  intro parameters hparameters
  rw [← trainableNormSq_populationGradient_eq_product_tangentKernel_energy
    (decodeInitialization z).1 parameters target.continuous_eval]
  have hlocalRadius : 0 ≤
      etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 := by
    exact add_nonneg (mul_nonneg hetaKick (Real.sqrt_nonneg _)) (by positivity)
  have hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
      etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 := by
    calc
      trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
          trainableEuclideanDistance (decodeInitialization z).2
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
              0) +
          trainableEuclideanDistance
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
              0) parameters := trainableEuclideanDistance_triangle _ _ _
      _ ≤ etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 := by
        exact add_le_add
          (fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
            target B A W H etaKick etaInfinity hB hA hW hetaKick z hz)
          hparameters
  have hrow (k : Fin n) :
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ (r : ℝ) * W := by
    calc
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q *
      populationLoss (decodeInitialization z).1 parameters target.eval ≤
    trainableNormSq (populationGradient (decodeInitialization z).1 parameters target.eval)
  exact target.populationGradient_pl_of_targetProjection_relativeResidual_det_on_trainableBall
    hn z parameters M hδ hτ hd hdet relativeError hrelativeError_nonneg hrelativeError
    hcoefficient (hresidual parameters hball) q
    (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)
    ((r : ℝ) * W) hq hlocalRadius (mul_nonneg (Nat.cast_nonneg r) hW) hrow hball

/-- Full-entry data plus the residual-local direct-Taylor estimate assemble
into the exact stopped-region certificate.  This replaces its abstract
product-tangent lower-field premise by a determinant certificate and the one
remaining moving-feature relative-residual estimate. -/
def initializedMMNNStoppedRegionCertificate_of_fullEntryResidualLocalDet_explicitTail
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H etaKick etaInfinity E rho q epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick) (hn : n ≠ 0)
    (hnmu : 0 < fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q)
    (hrate : etaInfinity *
      fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (hrho : 0 ≤ rho)
    (hentry_upper : ∀ z ∈ fullEntryEvent n r B A W H,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hbudget : ∀ z ∈ fullEntryEvent n r B A W H,
      4 * E * etaInfinity * initializedMMNNPaperHorizon target etaKick etaInfinity
          (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q) epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hentry : ∀ z ∈ fullEntryEvent n r B A W H,
      initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
        fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q *
            initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hmargin : ∀ z ∈ fullEntryEvent n r B A W H,
      4 * etaInfinity ^ 2 *
        (2 * stoppedBallTangentKernelDiagonalEnvelope (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
          rho * E) ≤
        (rho / 10) ^ 2)
    (hstable : ∀ z ∈ fullEntryEvent n r B A W H,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity
          (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q) epsilon z,
        learningRate etaKick etaInfinity (t + 1) *
          populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
              (n : ℝ) *
                (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
              target.coefficientSum)
            (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
            ((r : ℝ) * W ^ 2) ≤
          1)
    (M : ℕ) {δ τ d : ℝ}
    (hδ : ∀ z ∈ fullEntryEvent n r B A W H,
      ‖sourceInitialAmplitudeDirectTaylorEuclideanError (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ δ)
    (hτ : 0 < τ) (hd : 0 ≤ d)
    (hdet : ∀ z ∈ fullEntryEvent n r B A W H,
      d ≤ (target.directTaylorHighTargetGram (nonAmplitudeEnvironmentTuple n r z) M τ).det)
    (relativeError : ℝ) (hrelativeError_nonneg : 0 ≤ relativeError)
    (hrelativeError : relativeError < 1)
    (hcoefficient : 0 ≤
      d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2))
    (hq : q =
      (d / ((1 + (δ + τ)) ^ 2 * (1 + target.centeredTargetL2Energy) *
        max 1 target.centeredTargetL2Energy) - (2 * (δ + τ) + (δ + τ) ^ 2)) *
          (1 - relativeError) ^ 2 - 2 * relativeError)
    (hresidual : ∀ z ∈ fullEntryEvent n r B A W H, ∀ parameters,
      trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
        etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 →
      ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval -
          target.targetL2StarProjection
            (residualL2 (decodeInitialization z).1 parameters target.continuous_eval)‖ ≤
        relativeError * ‖residualL2 (decodeInitialization z).1 parameters target.continuous_eval‖) :
    InitializedMMNNStoppedRegionCertificate (n := n) (r := r) target etaKick etaInfinity
      (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q) epsilon := by
  apply initializedMMNNStoppedRegionCertificate_of_fullEntryManuscriptBudget_explicitTail
    target B A W H etaKick etaInfinity E rho
      (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q) epsilon
    hB hA hW hH hInfinity hKick hnmu hrate hepsilon hrho hentry_upper hbudget hentry hmargin
      hstable
  intro z hz
  exact fullEntryEvent_productTangentKernelEnergyLowerOnTrainableBall_of_residualLocalDet
    target B A W H etaKick etaInfinity rho q hB hA hW (hInfinity.le.trans hKick.le) hn hrho z hz
    M (hδ z hz) hτ hd (hdet z hz) relativeError hrelativeError_nonneg hrelativeError
    hcoefficient hq (hresidual z hz)

end

end MMNNTrain
