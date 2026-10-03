import MMNNTrain.Model.Calculus.PopulationLossTrainableBallStoppedCandidateTaylor
import MMNNTrain.Dynamics.StoppedPath.InitializedStoppedPrefixCertificate
import MMNNTrain.Dynamics.Descent.CandidateSegment
import MMNNTrain.Model.Calculus.PopulationLossTrainableBallGaussianFieldStability

/-!
# Initialized candidate-line directional regularity from ball data

The complete update distance places every point of the negative gradient
line in the ball about the first post-entry iterate. First-exit Taylor then
establishes the loss cap needed to use the ball's derivative estimates.
-/

namespace MMNNTrain

open Set MeasureTheory

noncomputable section

/-- Convert the complete step-margin estimate into ball containment at every
negative affine-line time. -/
theorem trainableEuclideanDistance_center_negativeCandidateLine_le
    {n r : ℕ} (center parameters gradient : TrainableParameters n r)
    (eta acceptedRadius stepRadius radius : ℝ)
    (heta : 0 < eta) (hstepRadius : 0 ≤ stepRadius)
    (haccepted : trainableEuclideanDistance center parameters ≤ acceptedRadius)
    (hstep : trainableEuclideanDistance parameters
      (simultaneousStep parameters gradient eta) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius) :
    ∀ u ∈ Icc (-eta) 0,
      trainableEuclideanDistance center (parameterPerturb parameters gradient u) ≤ radius := by
  intro u hu
  let s : ℝ := -u / eta
  have hs : 0 ≤ s := div_nonneg (by linarith [hu.2]) heta.le
  have hsone : s ≤ 1 := (div_le_one heta).mpr (by linarith [hu.1])
  have htime : -(s * eta) = u := by
    dsimp only [s]
    field_simp
  have hsegment := trainableEuclideanDistance_center_candidateSegment_le
    center parameters gradient eta s acceptedRadius stepRadius radius
      hstepRadius hs hsone haccepted hstep hmargin
  simpa only [trainableCandidateSegment_eq_parameterPerturb, htime] using hsegment

/-- At a stopped initialized iterate, explicit center-amplitude, fixed-row
energy, candidate-step margin, and scalar stability data imply the precise
candidate-line directional regularity condition. -/
theorem initializedPopulationGradientRun_candidateLine_directionalRegularity_of_ballCaps
    (target : RealTrigPolynomial) {n r : ℕ}
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ) (t : ℕ)
    (E acceptedRadius stepRadius radius centerOutputCap rowEnergy : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hE : 0 < E) (hcenterCap : 0 ≤ centerOutputCap)
    (hstepRadius : 0 ≤ stepRadius)
    (houtput : ∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0).outputAmplitude k| ≤
        centerOutputCap)
    (hrow : ∀ k, (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤ rowEnergy)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hstable : 2 * etaInfinity * populationLossDirectionalRegularityBound E
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy) ≤ 1)
    (haccepted : initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤
      acceptedRadius)
    (hloss : initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E)
    (hstep : trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        (t + 1)) ≤ stepRadius) :
    ∀ u ∈ Icc (-learningRate etaKick etaInfinity (t + 1)) 0,
      populationLossLineSecondVariationAlong (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
              t)
            (populationGradient (decodeInitialization z).1
              ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
                t)
          target.eval) target.eval u ≤
        populationLossDirectionalRegularityBound E
          (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
          (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy) *
          trainableNormSq (populationGradient (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            target.eval) := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  let fixed := (decodeInitialization z).1
  let parameters := run.postEntryTrajectory t
  let center := run.postEntryTrajectory 0
  let gradient := populationGradient fixed parameters target.eval
  let eta := learningRate etaKick etaInfinity (t + 1)
  let C := populationLossDirectionalRegularityBound E
    (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
    (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy)
  have heta : 0 < eta := by
    dsimp only [eta]
    exact hInfinity.trans (etaInfinity_lt_learningRate hInfinity hKick)
  have hetaUpper : eta ≤ 2 * etaInfinity :=
    (learningRate_postEntry_bounds (Nat.succ_le_succ (Nat.zero_le t)) hInfinity hKick).2.le
  have hacceptedRadius : 0 ≤ acceptedRadius :=
    (show 0 ≤ trainableEuclideanDistance center parameters by
      unfold trainableEuclideanDistance
      exact dist_nonneg).trans (by
        simpa only [center, parameters, run, initializedMMNNPostEntryDistance] using haccepted)
  have hradius : 0 ≤ radius := by linarith
  have hHf : 0 ≤ trainableBallHessianCap n (centerOutputCap + radius) rowEnergy := by
    dsimp only [trainableBallHessianCap, trainableBallPhaseCap]
    positivity
  have hC : 0 ≤ C := populationLossDirectionalRegularityBound_nonneg _ _ _ hHf
  have hetaStable : eta * C ≤ 1 :=
    (mul_le_mul_of_nonneg_right hetaUpper hC).trans hstable
  have hstep' : trainableEuclideanDistance parameters
      (simultaneousStep parameters gradient eta) ≤ stepRadius := by
    have hstepRun : trainableEuclideanDistance parameters
        (run.postEntryTrajectory (t + 1)) ≤ stepRadius := by
      simpa only [parameters, run] using hstep
    rw [run.postEntry_step_eq t] at hstepRun
    change trainableEuclideanDistance parameters
      (simultaneousStep parameters gradient eta) ≤ stepRadius at hstepRun
    exact hstepRun
  have hsegment : ∀ u ∈ Icc (-eta) 0,
      trainableEuclideanDistance center (parameterPerturb parameters gradient u) ≤
        radius := by
    apply trainableEuclideanDistance_center_negativeCandidateLine_le
      center parameters gradient eta acceptedRadius stepRadius radius heta
        hstepRadius
    · simpa only [center, parameters, run, initializedMMNNPostEntryDistance] using haccepted
    · exact hstep'
    · exact hmargin
  have hstart : populationLoss fixed parameters target.eval ≤ E := by
    change populationLoss fixed parameters target.eval ≤ E at hloss
    exact hloss
  obtain ⟨hcap, _⟩ := populationLoss_gradientStep_halfDescent_of_trainableBallCaps_firstExit
    fixed center parameters target.continuous_eval radius centerOutputCap rowEnergy E eta
    hradius hcenterCap
    (by simpa only [center, run] using houtput)
    (by simpa only [fixed] using hrow)
    hE heta.le hstart hsegment hetaStable
  intro u hu
  simpa only [fixed, parameters, gradient, eta, C, run] using
    populationLossLineSecondVariationAlong_le_of_trainableBallCaps
      fixed center parameters gradient target.continuous_eval
      radius centerOutputCap rowEnergy E u
      hradius hcenterCap
      (by simpa only [center, run] using houtput)
      (by simpa only [fixed] using hrow)
      hE.le (hsegment u hu) (hcap u hu)

/-- Good-event form of the directional-regularity premise used by the refined
safe-core headline. The only dynamical input is a complete-step movement
bound at each stopped iterate. -/
theorem initializedPopulationGradientRun_goodEvent_directionalRegularity_of_ballCaps
    (target : RealTrigPolynomial) {n r : ℕ}
    (good : Set (InitializationCoordinate n r → ℝ))
    (etaKick etaInfinity nmu epsilon E acceptedRadius stepRadius radius
      centerOutputCap rowEnergy : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hE : 0 < E) (hcenterCap : 0 ≤ centerOutputCap)
    (hstepRadius : 0 ≤ stepRadius)
    (houtput : ∀ z ∈ good, ∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0).outputAmplitude k| ≤
        centerOutputCap)
    (hrow : ∀ z ∈ good, ∀ k,
      (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤ rowEnergy)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hstable : 2 * etaInfinity * populationLossDirectionalRegularityBound E
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy) ≤ 1)
    (hstep : ∀ z ∈ good,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ acceptedRadius →
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E →
        trainableEuclideanDistance
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
            (t + 1)) ≤ stepRadius) :
    ∀ z ∈ good,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ acceptedRadius →
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E →
        ∀ u ∈ Icc (-learningRate etaKick etaInfinity (t + 1)) 0,
          populationLossLineSecondVariationAlong (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            (populationGradient (decodeInitialization z).1
              ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
              target.eval) target.eval u ≤
            populationLossDirectionalRegularityBound E
              (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
              (trainableBallHessianCap n (centerOutputCap + radius) rowEnergy) *
              trainableNormSq (populationGradient (decodeInitialization z).1
                ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
                target.eval) := by
  intro z hz t ht haccepted hloss
  exact initializedPopulationGradientRun_candidateLine_directionalRegularity_of_ballCaps
    target etaKick etaInfinity z t E acceptedRadius stepRadius radius
      centerOutputCap rowEnergy hInfinity hKick hE hcenterCap hstepRadius
      (houtput z hz) (hrow z hz) hmargin hstable haccepted hloss
      (hstep z hz t ht haccepted hloss)

/-- Uniform Gaussian-field caps on the stopped ball give the candidate-line
second-variation estimate required by the stopped-region certificate. The
first-exit lemma supplies the `2 * E` loss cap along the full candidate line;
the sharper initialized-field estimate is then applied pointwise. -/
theorem initializedPopulationGradientRun_candidateLine_directionalRegularity_of_gaussianFieldCaps
    (target : RealTrigPolynomial) {n r : ℕ}
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ) (t : ℕ)
    (E acceptedRadius stepRadius radius centerOutputCap rowEnergy beta gamma matrixCap : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hE : 0 < E) (hcenterCap : 0 ≤ centerOutputCap)
    (hstepRadius : 0 ≤ stepRadius)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hmatrixCap : 0 ≤ matrixCap)
    (houtput : ∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤ rowEnergy)
    (hphaseSq : ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 2) ≤
        beta * trainableNormSq direction)
    (hphaseFourth : ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 4) ≤
        gamma * trainableNormSq direction ^ 2)
    (hmatrix : ∀ p, trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0) p ≤ radius →
      ∀ direction x,
        |initializedMatrixFieldQuadratic (decodeInitialization z).1.outerWeight
          (decodeInitialization z).1.outerBias (hiddenCurve (decodeInitialization z).1 p x)
          (fun i ↦ hiddenDirectionalVariation (decodeInitialization z).1 direction i x)
          p.outputAmplitude| ≤
          matrixCap * ∑ i, hiddenDirectionalVariation (decodeInitialization z).1 direction i x ^ 2)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hstable : 2 * etaInfinity * populationLossDirectionalRegularityBound E
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) ≤ 1)
    (haccepted : initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤
      acceptedRadius)
    (hloss : initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E)
    (hstep : trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        (t + 1)) ≤ stepRadius) :
    ∀ u ∈ Icc (-learningRate etaKick etaInfinity (t + 1)) 0,
      populationLossLineSecondVariationAlong (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
        (populationGradient (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
          target.eval) target.eval u ≤
        populationLossDirectionalRegularityBound E
          (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
          (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) *
          trainableNormSq (populationGradient (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            target.eval) := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  let fixed := (decodeInitialization z).1
  let center := run.postEntryTrajectory 0
  let parameters := run.postEntryTrajectory t
  let gradient := populationGradient fixed parameters target.eval
  let eta := learningRate etaKick etaInfinity (t + 1)
  let J := trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy
  let Hf := initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius
  let C := populationLossDirectionalRegularityBound E J Hf
  have hacceptedRadius : 0 ≤ acceptedRadius :=
    (show 0 ≤ trainableEuclideanDistance center parameters by
      unfold trainableEuclideanDistance
      exact dist_nonneg).trans (by
        simpa only [center, parameters, run, initializedMMNNPostEntryDistance] using haccepted)
  have hradius : 0 ≤ radius := by linarith
  have hregularity : NetworkRegularityOnTrainableBall fixed center radius J Hf := by
    apply networkRegularityOnTrainableBall_of_initializedGaussianFieldCaps
      fixed center radius centerOutputCap rowEnergy beta gamma matrixCap
      hradius hcenterCap hbeta hgamma hmatrixCap
    · simpa only [center, run] using houtput
    · simpa only [fixed] using hrow
    · exact hphaseSq
    · exact hphaseFourth
    · simpa only [center, run] using hmatrix
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hHf : 0 ≤ Hf := by
    dsimp only [Hf, initializedGaussianFieldBallHessianCap]
    positivity
  have hC : 0 ≤ C := populationLossDirectionalRegularityBound_nonneg E J Hf hHf
  have heta : 0 < eta := by
    dsimp only [eta]
    exact hInfinity.trans (etaInfinity_lt_learningRate hInfinity hKick)
  have hetaUpper : eta ≤ 2 * etaInfinity :=
    (learningRate_postEntry_bounds (Nat.succ_le_succ (Nat.zero_le t)) hInfinity hKick).2.le
  have hetaStable : eta * C ≤ 1 :=
    (mul_le_mul_of_nonneg_right hetaUpper hC).trans (by simpa only [C, J, Hf] using hstable)
  have hstep' : trainableEuclideanDistance parameters
      (simultaneousStep parameters gradient eta) ≤ stepRadius := by
    have hstepRun : trainableEuclideanDistance parameters
        (run.postEntryTrajectory (t + 1)) ≤ stepRadius := by
      simpa only [parameters, run] using hstep
    rw [run.postEntry_step_eq t] at hstepRun
    change trainableEuclideanDistance parameters
      (simultaneousStep parameters gradient eta) ≤ stepRadius at hstepRun
    exact hstepRun
  have hsegment : ∀ u ∈ Icc (-eta) 0,
      trainableEuclideanDistance center (parameterPerturb parameters gradient u) ≤ radius := by
    apply trainableEuclideanDistance_center_negativeCandidateLine_le
      center parameters gradient eta acceptedRadius stepRadius radius heta hstepRadius
    · simpa only [center, parameters, run, initializedMMNNPostEntryDistance] using haccepted
    · exact hstep'
    · exact hmargin
  have hstart : populationLoss fixed parameters target.eval ≤ E := by
    change initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E at hloss
    exact hloss
  have hfirstExit := populationLoss_gradientStep_halfDescent_of_regularityBall_firstExit
    fixed center parameters target.continuous_eval radius E eta J Hf hE heta.le hJ hHf
      hregularity hstart hsegment hetaStable
  have hnegative : ∀ u ∈ Icc (-eta) 0,
      populationLoss fixed (parameterPerturb parameters gradient u) target.eval ≤ 2 * E :=
    hfirstExit.1
  intro u hu
  have hpointLoss : populationLoss fixed (parameterPerturb parameters gradient u)
      target.eval ≤ 2 * E := hnegative u hu
  have hsecond := populationLossLineSecondVariationAlong_le_of_initializedGaussianFieldCaps
    fixed center parameters gradient target.continuous_eval radius centerOutputCap rowEnergy
      beta gamma matrixCap E u hradius hcenterCap hbeta hgamma hmatrixCap
      (by simpa only [center, run] using houtput)
      (by simpa only [fixed] using hrow) hphaseSq hphaseFourth
      (by simpa only [center, run] using hmatrix) hE.le
      (hsegment u hu) hpointLoss
  simpa only [fixed, parameters, gradient, eta, C, J, Hf, run,
    populationLossDirectionalRegularityBound] using hsecond

/-- Scheduled Gaussian-field caps give the actual initialized step's first-exit
loss cap and half-descent estimate once its movement bound places the entire
candidate line inside the controlled ball. -/
theorem initializedPopulationGradientRun_step_halfDescent_of_gaussianFieldCaps
    (target : RealTrigPolynomial) {n r : ℕ}
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ) (t : ℕ)
    (E acceptedRadius stepRadius radius centerOutputCap rowEnergy beta gamma matrixCap : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hE : 0 < E) (hcenterCap : 0 ≤ centerOutputCap)
    (hstepRadius : 0 ≤ stepRadius)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hmatrixCap : 0 ≤ matrixCap)
    (houtput : ∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤ rowEnergy)
    (hphaseSq : ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 2) ≤
        beta * trainableNormSq direction)
    (hphaseFourth : ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 4) ≤
        gamma * trainableNormSq direction ^ 2)
    (hmatrix : ∀ p, trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0) p ≤ radius →
      ∀ direction x,
        |initializedMatrixFieldQuadratic (decodeInitialization z).1.outerWeight
          (decodeInitialization z).1.outerBias (hiddenCurve (decodeInitialization z).1 p x)
          (fun i ↦ hiddenDirectionalVariation (decodeInitialization z).1 direction i x)
          p.outputAmplitude| ≤
          matrixCap * ∑ i, hiddenDirectionalVariation (decodeInitialization z).1 direction i x ^ 2)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hstable : 2 * etaInfinity * populationLossDirectionalRegularityBound E
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) ≤ 1)
    (hstep : trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        (t + 1)) ≤ stepRadius)
    (haccepted : initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤
      acceptedRadius)
    (hloss : initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E) :
    (∀ u ∈ Icc (-learningRate etaKick etaInfinity (t + 1)) 0,
      populationLoss (decodeInitialization z).1
        (parameterPerturb
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
          (populationGradient (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
              t) target.eval) u) target.eval ≤ 2 * E) ∧
    initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t -
        learningRate etaKick etaInfinity (t + 1) / 2 *
          initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  let fixed := (decodeInitialization z).1
  let center := run.postEntryTrajectory 0
  let parameters := run.postEntryTrajectory t
  let gradient := populationGradient fixed parameters target.eval
  let eta := learningRate etaKick etaInfinity (t + 1)
  let J := trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy
  let Hf := initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius
  have hacceptedRadius : 0 ≤ acceptedRadius := by
    have hdist : 0 ≤ trainableEuclideanDistance center parameters := by
      unfold trainableEuclideanDistance
      exact dist_nonneg
    exact hdist.trans (by
      simpa only [center, parameters, run, initializedMMNNPostEntryDistance] using haccepted)
  have hradius : 0 ≤ radius := by linarith
  have hregularity : NetworkRegularityOnTrainableBall fixed center radius J Hf := by
    apply networkRegularityOnTrainableBall_of_initializedGaussianFieldCaps
      fixed center radius centerOutputCap rowEnergy beta gamma matrixCap
      hradius hcenterCap hbeta hgamma hmatrixCap
    · simpa only [center, run] using houtput
    · simpa only [fixed] using hrow
    · exact hphaseSq
    · exact hphaseFourth
    · simpa only [center, run] using hmatrix
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hHf : 0 ≤ Hf := by
    dsimp only [Hf, initializedGaussianFieldBallHessianCap]
    positivity
  have hC : 0 ≤ populationLossDirectionalRegularityBound E J Hf :=
    populationLossDirectionalRegularityBound_nonneg E J Hf hHf
  have heta : 0 < eta := by
    dsimp only [eta]
    exact hInfinity.trans (etaInfinity_lt_learningRate hInfinity hKick)
  have hetaUpper : eta ≤ 2 * etaInfinity :=
    (learningRate_postEntry_bounds (Nat.succ_le_succ (Nat.zero_le t))
      hInfinity hKick).2.le
  have hetaStable : eta * populationLossDirectionalRegularityBound E J Hf ≤ 1 :=
    (mul_le_mul_of_nonneg_right hetaUpper hC).trans (by simpa only [J, Hf] using hstable)
  have haccepted' : trainableEuclideanDistance center parameters ≤ acceptedRadius := by
    simpa only [center, parameters, run, initializedMMNNPostEntryDistance] using haccepted
  have hstep' : trainableEuclideanDistance parameters
      (simultaneousStep parameters gradient eta) ≤ stepRadius := by
    have hrun : trainableEuclideanDistance parameters
        (run.postEntryTrajectory (t + 1)) ≤ stepRadius := by
      simpa only [parameters, run] using hstep
    rw [run.postEntry_step_eq t] at hrun
    change trainableEuclideanDistance parameters
      (simultaneousStep parameters gradient eta) ≤ stepRadius at hrun
    exact hrun
  have hsegment : ∀ u ∈ Icc (-eta) 0,
      trainableEuclideanDistance center (parameterPerturb parameters gradient u) ≤ radius := by
    exact trainableEuclideanDistance_center_negativeCandidateLine_le
      center parameters gradient eta acceptedRadius stepRadius radius heta hstepRadius
        haccepted' hstep' hmargin
  have hstart : populationLoss fixed parameters target.eval ≤ E := by
    change initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E at hloss
    exact hloss
  obtain ⟨hcap, hdescent⟩ :=
    populationLoss_gradientStep_halfDescent_of_regularityBall_firstExit
      fixed center parameters target.continuous_eval radius E eta J Hf hE heta.le hJ hHf
      hregularity hstart hsegment hetaStable
  constructor
  · simpa only [fixed, parameters, gradient, eta, run] using hcap
  · change populationLoss fixed (run.postEntryTrajectory (t + 1)) target.eval ≤
      populationLoss fixed (run.postEntryTrajectory t) target.eval -
        learningRate etaKick etaInfinity (t + 1) / 2 *
          trainableNormSq (populationGradient fixed (run.postEntryTrajectory t) target.eval)
    rw [run.postEntry_step_eq t]
    change populationLoss fixed (simultaneousStep parameters gradient eta) target.eval ≤
      populationLoss fixed parameters target.eval - eta / 2 * trainableNormSq gradient
    exact hdescent

#print axioms initializedPopulationGradientRun_step_halfDescent_of_gaussianFieldCaps

/-- Good-event form of the Gaussian-field candidate-line estimate, with the
uniform phase and matrix caps left as explicit event inputs. This is the
regularity premise consumed by the stopped-region directional certificate. -/
theorem initializedPopulationGradientRun_goodEvent_directionalRegularity_of_gaussianFieldCaps
    (target : RealTrigPolynomial) {n r : ℕ}
    (good : Set (InitializationCoordinate n r → ℝ))
    (etaKick etaInfinity nmu epsilon E acceptedRadius stepRadius radius
      centerOutputCap rowEnergy beta gamma matrixCap : ℝ)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (hE : 0 < E) (hcenterCap : 0 ≤ centerOutputCap)
    (hstepRadius : 0 ≤ stepRadius)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hmatrixCap : 0 ≤ matrixCap)
    (houtput : ∀ z ∈ good, ∀ k,
      |((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ z ∈ good, ∀ k,
      (∑ i, (decodeInitialization z).1.outerWeight k i ^ 2) ≤ rowEnergy)
    (hphaseSq : ∀ z ∈ good, ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 2) ≤
        beta * trainableNormSq direction)
    (hphaseFourth : ∀ z ∈ good, ∀ direction x,
      (∑ k, outerPhaseDirectionalVariation (decodeInitialization z).1 direction k x ^ 4) ≤
        gamma * trainableNormSq direction ^ 2)
    (hmatrix : ∀ z ∈ good, ∀ p, trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
        0) p ≤ radius →
      ∀ direction x,
        |initializedMatrixFieldQuadratic (decodeInitialization z).1.outerWeight
          (decodeInitialization z).1.outerBias (hiddenCurve (decodeInitialization z).1 p x)
          (fun i ↦ hiddenDirectionalVariation (decodeInitialization z).1 direction i x)
          p.outputAmplitude| ≤
          matrixCap * ∑ i, hiddenDirectionalVariation (decodeInitialization z).1 direction i x ^ 2)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hstable : 2 * etaInfinity * populationLossDirectionalRegularityBound E
      (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
      (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) ≤ 1)
    (hstep : ∀ z ∈ good,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ acceptedRadius →
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E →
        trainableEuclideanDistance
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
            (t + 1)) ≤ stepRadius) :
    ∀ z ∈ good,
      ∀ t < initializedMMNNPaperHorizon target etaKick etaInfinity nmu epsilon z,
        initializedMMNNPostEntryDistance target etaKick etaInfinity z t ≤ acceptedRadius →
        initializedMMNNPostEntryLoss target etaKick etaInfinity z t ≤ E →
        ∀ u ∈ Icc (-learningRate etaKick etaInfinity (t + 1)) 0,
          populationLossLineSecondVariationAlong (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            (populationGradient (decodeInitialization z).1
              ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
              target.eval) target.eval u ≤
            populationLossDirectionalRegularityBound E
              (trainableBallJacobianCap n (centerOutputCap + radius) rowEnergy)
              (initializedGaussianFieldBallHessianCap n beta gamma matrixCap radius) *
              trainableNormSq (populationGradient (decodeInitialization z).1
                ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
                target.eval) := by
  intro z hz t ht haccepted hloss
  exact initializedPopulationGradientRun_candidateLine_directionalRegularity_of_gaussianFieldCaps
    target etaKick etaInfinity z t E acceptedRadius stepRadius radius centerOutputCap rowEnergy
      beta gamma matrixCap hInfinity hKick hE hcenterCap hstepRadius hbeta hgamma hmatrixCap
      (houtput z hz) (hrow z hz) (hphaseSq z hz) (hphaseFourth z hz) (hmatrix z hz)
      hmargin hstable haccepted hloss (hstep z hz t ht haccepted hloss)

end

end MMNNTrain
