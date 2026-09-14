import MMNNTrain.InitializationFullEntryManuscriptBudgetScalarHitting
import MMNNTrain.InitializationFullEntryPostEntryBallBridge
import MMNNTrain.InitializationStoppedResidualLocalPL

/-!
The manuscript-budget hitting bridge can consume the determinant-certified
covariance lower form only at the evolving residual on the stopped ball.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The local PL coefficient after transporting the accepted post-entry ball
back to the decoded initialization. -/
def fullEntryResidualLocalStoppedBallPLConstant
    (target : RealTrigPolynomial) (n r : ℕ) (B A W etaKick rho q : ℝ) : ℝ :=
  (n : ℝ) * (2 * (q - 2 * ((r : ℝ) * W * ((n : ℝ) + 1) *
    (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4))))

/-- Relative target-projection control at every residual in the transported
stopped ball supplies the positive-time PL field for scalar hitting. -/
theorem fullEntryScalarManuscriptBudgetHittingOfResidualLocalDet
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity E rho q epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick) (hn : n ≠ 0)
    (hnmu : 0 < fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q)
    (hrate : etaInfinity *
      fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q / 2 ≤ 1)
    (hepsilon : 0 < epsilon) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E) (hrho : 0 ≤ rho)
    (hbudget : 4 * E * etaInfinity * initializedMMNNPaperHorizon target etaKick etaInfinity
      (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q) epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hentryAlternative : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q *
          initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho * E) ≤
        (rho / 10) ^ 2)
    (hstable : 2 * etaInfinity *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A +
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
          target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1)
    (M : ℕ) {δ τ d : ℝ}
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
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity
        (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q)
        epsilon z) := by
  apply fullEntryScalarManuscriptBudgetHitting
    target B A W H etaKick etaInfinity E rho
      (fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q) epsilon
    hB hA hW hInfinity hKick hnmu hrate hepsilon z hz hentry hrho hbudget hentryAlternative hmargin
      hstable
  intro t _ hdistance
  let parameters :=
    (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory (t + 1)
  have hetaKick : 0 ≤ etaKick := hInfinity.le.trans hKick.le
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
                0)
              parameters := trainableEuclideanDistance_triangle _ _ _
      _ ≤ etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 := by
        exact add_le_add
          (fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
            target B A W H etaKick etaInfinity hB hA hW hetaKick z hz)
          hdistance
  have hrow (k : Fin n) :
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ (r : ℝ) * W := by
    calc
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpl := target.populationGradient_pl_of_targetProjection_relativeResidual_det_on_trainableBall
    hn z parameters M hδ hτ hd hdet relativeError hrelativeError_nonneg hrelativeError hcoefficient
      (hresidual parameters hball) q
      (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4)
      ((r : ℝ) * W) hq hlocalRadius (mul_nonneg (Nat.cast_nonneg r) hW) hrow hball
  change fullEntryResidualLocalStoppedBallPLConstant target n r B A W etaKick rho q *
      populationLoss (decodeInitialization z).1 parameters target.eval ≤
    trainableNormSq (populationGradient (decodeInitialization z).1 parameters target.eval)
  exact hpl

/-- A local PL field on the transported stopped ball is sufficient for the
manuscript-budget hitting argument.  This separates the dynamics bridge from
the particular finite covariance certificate used to construct the field. -/
theorem fullEntryScalarManuscriptBudgetHittingOfLocalPL
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity E rho nmu epsilon : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hnmu : 0 < nmu) (hrate : etaInfinity * nmu / 2 ≤ 1) (hepsilon : 0 < epsilon)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hrho : 0 ≤ rho)
    (hbudget : 4 * E * etaInfinity *
      initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z ≤
        (3 * rho / 4) ^ 2)
    (hentryAlternative : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ epsilon ∨
      nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
        initializedMMNNPostEntryGradientSq target etaKick etaInfinity z 0)
    (hmargin : 4 * etaInfinity ^ 2 *
      (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho * E) ≤
        (rho / 10) ^ 2)
    (hstable : 2 * etaInfinity *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A +
            (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
          target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1)
    (hpl : ∀ parameters,
      trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
        etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 →
      nmu * populationLoss (decodeInitialization z).1 parameters target.eval ≤
        trainableNormSq (populationGradient (decodeInitialization z).1 parameters target.eval)) :
    HitsBy (initializedMMNNPostEntryLoss target etaKick etaInfinity z) epsilon
      (initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z) := by
  apply fullEntryScalarManuscriptBudgetHitting
    target B A W H etaKick etaInfinity E rho nmu epsilon
      hB hA hW hInfinity hKick hnmu hrate hepsilon z hz hentry hrho hbudget
      hentryAlternative hmargin hstable
  intro t _ hdistance
  let parameters :=
    (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory (t + 1)
  have hetaKick : 0 ≤ etaKick := hInfinity.le.trans hKick.le
  have hball : trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
      etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 := by
    calc
      trainableEuclideanDistance (decodeInitialization z).2 parameters ≤
          trainableEuclideanDistance (decodeInitialization z).2
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
              0) +
          trainableEuclideanDistance
              ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
                0)
              parameters := trainableEuclideanDistance_triangle _ _ _
      _ ≤ etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + 3 * rho / 4 := by
        exact add_le_add
          (fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
            target B A W H etaKick etaInfinity hB hA hW hetaKick z hz)
          hdistance
  exact hpl parameters hball

end

end MMNNTrain
