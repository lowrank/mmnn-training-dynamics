import MMNNTrain.Dynamics.Descent.CandidateSegment
import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickTrainableDistance
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryStaticCurvatureSchedule
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryStoppedBallQuadraticDescent
import MMNNTrain.Model.Network.InitializedRun
import MMNNTrain.Model.Calculus.PopulationLossCandidateTaylor

/-!
The deterministic bridge from a decoded full-entry initialization to the
actual post-entry trajectory.  It exposes the first-kick displacement which
must be added to every later post-entry stopped-ball certificate.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- Full entry bounds the Euclidean/Frobenius displacement from decoded initialization to the
actual post-entry time zero by the square root of the four-block gradient envelope. -/
theorem fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hetaKick : 0 ≤ etaKick)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H) :
    trainableEuclideanDistance (decodeInitialization z).2
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0) ≤
      etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) := by
  change trainableEuclideanDistance (decodeInitialization z).2
      ((exactPopulationGradientRun (decodeInitialization z).1 target etaKick etaInfinity
        (decodeInitialization z).2).trajectory 1) ≤ _
  rw [exactPopulationGradientRun_first_update]
  rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
  have hsq : trainableDistanceSq (decodeInitialization z).2
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        etaKick) ≤ etaKick ^ 2 * fullEntryGradientNormSqCap target n r B A W := by
    simpa only [fullEntryGradientNormSqCap, fullEntryBaseResidualCap] using
      fullEntryEvent_trainableDistanceSq_populationGradientStep_le
        B A W H etaKick hB hA hW z hz target
  calc
    Real.sqrt (trainableDistanceSq (decodeInitialization z).2
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          etaKick)) ≤
        Real.sqrt (etaKick ^ 2 * fullEntryGradientNormSqCap target n r B A W) :=
      Real.sqrt_le_sqrt hsq
    _ = etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) := by
      rw [Real.sqrt_mul (sq_nonneg etaKick), Real.sqrt_sq_eq_abs, abs_of_nonneg hetaKick]

/-- A post-entry candidate certificate transfers to the decoded-entry ball after adding the
explicit first-kick displacement. -/
theorem fullEntryEvent_trainableEuclideanDistance_initial_to_postEntryCandidateSegment_le
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity radius : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hetaKick : 0 ≤ etaKick)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (t : ℕ) (s : ℝ)
    (hpostEntry : trainableEuclideanDistance
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryCandidateSegment
        t s)
        ≤
      radius) :
    trainableEuclideanDistance (decodeInitialization z).2
      ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryCandidateSegment
        t s)
        ≤
      etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius := by
  calc
    trainableEuclideanDistance (decodeInitialization z).2
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryCandidateSegment
          t s)
          ≤
        trainableEuclideanDistance (decodeInitialization z).2
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0) +
          trainableEuclideanDistance
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
            ((initializedPopulationGradientRun target etaKick etaInfinity
              z).postEntryCandidateSegment t s) :=
      trainableEuclideanDistance_triangle _ _ _
    _ ≤ etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + radius := by
      exact add_le_add
        (fullEntryEvent_trainableEuclideanDistance_initial_to_postEntry_zero_le
          target B A W H etaKick etaInfinity hB hA hW hetaKick z hz)
        hpostEntry

/-- A complete forward candidate segment in a decoded-entry ball supplies the negative-time
Taylor interval required by the stopped-ball quadratic descent theorem. -/
theorem fullEntryEvent_populationGradientStep_le_half_of_stoppedBallQuadraticSchedule_of_candidate
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H eta radius : ℝ) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (heta : 0 < eta)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (parameters : TrainableParameters n r)
    (hcandidate : ∀ s ∈ Icc 0 1,
      trainableEuclideanDistance (decodeInitialization z).2
        (trainableCandidateSegment parameters
          (populationGradient (decodeInitialization z).1 parameters target.eval) eta s)
          ≤ radius)
    (hstable : eta * populationLossLineUniformCurvatureQuadraticConstant n
      (B + radius + (n : ℝ) * (A + radius) + target.coefficientSum) (A + radius)
      ((r : ℝ) * W ^ 2) ≤ 1) :
    populationLoss (decodeInitialization z).1
        (simultaneousStep parameters
          (populationGradient (decodeInitialization z).1 parameters target.eval) eta)
        target.eval ≤
      populationLoss (decodeInitialization z).1 parameters target.eval - eta / 2 *
        trainableNormSq (populationGradient (decodeInitialization z).1 parameters target.eval) := by
  have hradius : 0 ≤ radius := by
    exact (dist_nonneg.trans (hcandidate 0 ⟨le_rfl, zero_le_one⟩))
  apply fullEntryEvent_populationGradientStep_le_half_of_stoppedBallQuadraticSchedule
    target B A W H eta radius hB hA hW hradius z hz parameters heta.le
  · intro u hu
    let s : ℝ := -u / eta
    have hsZero : 0 ≤ s := by
      dsimp only [s]
      exact div_nonneg (neg_nonneg.mpr hu.2) heta.le
    have hsOne : s ≤ 1 := by
      dsimp only [s]
      apply (div_le_iff₀ heta).2
      linarith [hu.1]
    have htime : -(s * eta) = u := by
      dsimp only [s]
      field_simp [ne_of_gt heta]
    calc
      trainableEuclideanDistance (decodeInitialization z).2
          (parameterPerturb parameters
            (populationGradient (decodeInitialization z).1 parameters target.eval) u) =
          trainableEuclideanDistance (decodeInitialization z).2
            (trainableCandidateSegment parameters
              (populationGradient (decodeInitialization z).1 parameters target.eval) eta s) := by
        rw [trainableCandidateSegment_eq_parameterPerturb, htime]
      _ ≤ radius := hcandidate s ⟨hsZero, hsOne⟩
  · exact hstable

/-- A decoded-entry candidate ball gives the exact quadratic Taylor descent
coefficient, without first weakening it to one-half descent. -/
theorem fullEntryEvent_populationGradientStep_le_of_stoppedBallQuadraticEnvelope_of_candidate
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H eta radius : ℝ) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (heta : 0 < eta)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (parameters : TrainableParameters n r)
    (hcandidate : ∀ s ∈ Icc 0 1,
      trainableEuclideanDistance (decodeInitialization z).2
        (trainableCandidateSegment parameters
          (populationGradient (decodeInitialization z).1 parameters target.eval) eta s) ≤ radius) :
    populationLoss (decodeInitialization z).1
        (simultaneousStep parameters
          (populationGradient (decodeInitialization z).1 parameters target.eval) eta)
        target.eval ≤
      populationLoss (decodeInitialization z).1 parameters target.eval -
        eta *
          (1 - populationLossLineUniformCurvatureQuadraticConstant n
            (B + radius + (n : ℝ) * (A + radius) + target.coefficientSum)
            (A + radius) ((r : ℝ) * W ^ 2) * eta / 2) *
          trainableNormSq
            (populationGradient (decodeInitialization z).1 parameters target.eval) := by
  have hradius : 0 ≤ radius := by
    exact (dist_nonneg.trans (hcandidate 0 ⟨le_rfl, zero_le_one⟩))
  apply fullEntryEvent_populationGradientStep_le_of_stoppedBallQuadraticEnvelope
    target B A W H eta radius hB hA hW hradius z hz parameters heta.le
  intro u hu
  let s : ℝ := -u / eta
  have hsZero : 0 ≤ s := by
    dsimp only [s]
    exact div_nonneg (neg_nonneg.mpr hu.2) heta.le
  have hsOne : s ≤ 1 := by
    dsimp only [s]
    apply (div_le_iff₀ heta).2
    linarith [hu.1]
  have htime : -(s * eta) = u := by
    dsimp only [s]
    field_simp [ne_of_gt heta]
  calc
    trainableEuclideanDistance (decodeInitialization z).2
        (parameterPerturb parameters
          (populationGradient (decodeInitialization z).1 parameters target.eval) u) =
        trainableEuclideanDistance (decodeInitialization z).2
          (trainableCandidateSegment parameters
            (populationGradient (decodeInitialization z).1 parameters target.eval) eta s) := by
          rw [trainableCandidateSegment_eq_parameterPerturb, htime]
    _ ≤ radius := hcandidate s ⟨hsZero, hsOne⟩

/-- A post-entry candidate ball for the actual initialized run gives a certified quadratic
descent step in the decoded-entry ball, with the explicit first-kick radius added once. -/
theorem fullEntryEvent_initializedPopulationGradientRun_postEntry_step_le_half_of_stoppedBall
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (t : ℕ)
    (hpost : ∀ s ∈ Icc 0 1,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryCandidateSegment
          t s) ≤ rho)
    (hstable : learningRate etaKick etaInfinity (t + 1) *
      populationLossLineUniformCurvatureQuadraticConstant n
        (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
          (n : ℝ) * (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) +
            rho)) + target.coefficientSum)
        (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
        ((r : ℝ) * W ^ 2) ≤ 1) :
    populationLoss (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
          (t + 1))
        target.eval ≤
      populationLoss (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
          target.eval - learningRate etaKick etaInfinity (t + 1) / 2 *
        trainableNormSq (populationGradient (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
          target.eval) := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  let eta := learningRate etaKick etaInfinity (t + 1)
  let parameters := run.postEntryTrajectory t
  let radius := etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho
  have hetaKick : 0 ≤ etaKick := hInfinity.le.trans hKick.le
  have heta : 0 < eta := by
    dsimp only [eta]
    exact hInfinity.trans (etaInfinity_lt_learningRate hInfinity hKick)
  have hcandidate : ∀ s ∈ Icc 0 1,
      trainableEuclideanDistance (decodeInitialization z).2
        (trainableCandidateSegment parameters
          (populationGradient (decodeInitialization z).1 parameters target.eval) eta s)
          ≤ radius := by
    intro s hs
    change trainableEuclideanDistance (decodeInitialization z).2
      (run.postEntryCandidateSegment t s) ≤ radius
    simpa only [radius] using
      fullEntryEvent_trainableEuclideanDistance_initial_to_postEntryCandidateSegment_le
        target B A W H etaKick etaInfinity rho hB hA hW hetaKick z hz t s (hpost s hs)
  have hdescent :=
    fullEntryEvent_populationGradientStep_le_half_of_stoppedBallQuadraticSchedule_of_candidate
      target B A W H eta radius hB hA hW heta z hz parameters hcandidate (by
        simpa only [eta, radius] using hstable)
  change populationLoss (decodeInitialization z).1
      (run.postEntryTrajectory (t + 1)) target.eval ≤
    populationLoss (decodeInitialization z).1 (run.postEntryTrajectory t) target.eval - eta / 2 *
      trainableNormSq (populationGradient (decodeInitialization z).1
        (run.postEntryTrajectory t) target.eval)
  rw [run.postEntry_step_eq t]
  exact hdescent

/-- The actual initialized post-entry candidate ball gives its exact
quadratic Taylor-descent coefficient in the decoded-entry ball. -/
theorem fullEntryEvent_initializedPopulationGradientRun_postEntry_step_le_of_stoppedBall
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (t : ℕ)
    (hpost : ∀ s ∈ Icc 0 1,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryCandidateSegment
          t s) ≤ rho) :
    populationLoss (decodeInitialization z).1
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory
          (t + 1)) target.eval ≤
      populationLoss (decodeInitialization z).1
          ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
          target.eval -
        learningRate etaKick etaInfinity (t + 1) *
          (1 - populationLossLineUniformCurvatureQuadraticConstant n
            (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
              (n : ℝ) *
                (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
              target.coefficientSum)
            (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
            ((r : ℝ) * W ^ 2) * learningRate etaKick etaInfinity (t + 1) / 2) *
          trainableNormSq (populationGradient (decodeInitialization z).1
            ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory t)
            target.eval) := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  let eta := learningRate etaKick etaInfinity (t + 1)
  let parameters := run.postEntryTrajectory t
  let radius := etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho
  have hetaKick : 0 ≤ etaKick := hInfinity.le.trans hKick.le
  have heta : 0 < eta := by
    dsimp only [eta]
    exact hInfinity.trans (etaInfinity_lt_learningRate hInfinity hKick)
  have hcandidate : ∀ s ∈ Icc 0 1,
      trainableEuclideanDistance (decodeInitialization z).2
        (trainableCandidateSegment parameters
          (populationGradient (decodeInitialization z).1 parameters target.eval) eta s) ≤
        radius := by
    intro s hs
    change trainableEuclideanDistance (decodeInitialization z).2
      (run.postEntryCandidateSegment t s) ≤ radius
    simpa only [radius] using
      fullEntryEvent_trainableEuclideanDistance_initial_to_postEntryCandidateSegment_le
        target B A W H etaKick etaInfinity rho hB hA hW hetaKick z hz t s (hpost s hs)
  have hdescent :=
    fullEntryEvent_populationGradientStep_le_of_stoppedBallQuadraticEnvelope_of_candidate
      target B A W H eta radius hB hA hW heta z hz parameters hcandidate
  change populationLoss (decodeInitialization z).1
      (run.postEntryTrajectory (t + 1)) target.eval ≤
    populationLoss (decodeInitialization z).1 (run.postEntryTrajectory t) target.eval - eta *
      (1 - populationLossLineUniformCurvatureQuadraticConstant n
        (B + radius + (n : ℝ) * (A + radius) + target.coefficientSum)
        (A + radius) ((r : ℝ) * W ^ 2) * eta / 2) *
      trainableNormSq
        (populationGradient (decodeInitialization z).1 (run.postEntryTrajectory t) target.eval)
  rw [run.postEntry_step_eq t]
  exact hdescent

end

end MMNNTrain
