import MMNNTrain.Dynamics.Descent.CandidateSegment
import MMNNTrain.Model.Calculus.PopulationGradientTheorem

/-!
The concrete population-loss derivative along an actual simultaneous-GD
candidate segment.  This turns the previously established affine-line
calculus into the one-dimensional path used by the discrete Taylor argument.
No Hessian estimate is assumed or claimed here.
-/

namespace MMNNTrain

noncomputable section

/-- The candidate parameter segment is the affine parameter perturbation in
the negative gradient direction, with the step fraction absorbed into time. -/
theorem trainableCandidateSegment_eq_parameterPerturb {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta s : ℝ) :
    trainableCandidateSegment parameters gradient eta s =
      parameterPerturb parameters gradient (-(s * eta)) := by
  unfold trainableCandidateSegment
  rw [← parameterPerturb_neg_eq_simultaneousStep]

/-- Affine parameter perturbations in the same direction compose by adding
their scalar times. -/
theorem parameterPerturb_add {n r : ℕ}
    (parameters direction : TrainableParameters n r) (s u : ℝ) :
    parameterPerturb parameters direction (s + u) =
      parameterPerturb (parameterPerturb parameters direction s) direction u := by
  rcases parameters with ⟨outputBias, outputAmplitude, hiddenBias, hiddenWeight⟩
  rcases direction with ⟨directionBias, directionAmplitude, directionHiddenBias,
    directionHiddenWeight⟩
  unfold parameterPerturb simultaneousStep
  congr 1
  · ring
  · funext k
    ring
  · funext i
    ring
  · funext i j
    ring

/-- Re-centering an actual candidate segment at fraction `s` gives an affine
line in the original update direction. -/
theorem trainableCandidateSegment_recenter {n r : ℕ}
    (parameters gradient : TrainableParameters n r) (eta s u : ℝ) :
    trainableCandidateSegment parameters gradient eta u =
      parameterPerturb (trainableCandidateSegment parameters gradient eta s) gradient
        (-eta * (u - s)) := by
  rw [trainableCandidateSegment_eq_parameterPerturb,
    trainableCandidateSegment_eq_parameterPerturb]
  rw [← parameterPerturb_add]
  congr 1
  ring

/-- The concrete population loss has an exact derivative at every fraction
of the actual simultaneous-GD candidate segment.  The right-hand side is
the current population gradient paired with the *initial* update direction.
This is the analytic reduction needed before a Hessian bound can control the
Taylor remainder. -/
theorem hasDerivAt_populationLoss_trainableCandidateSegment {n r : ℕ}
    (fixed : FixedParameters n r) (parameters gradient : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (eta s : ℝ) :
    HasDerivAt
      (fun u => populationLoss fixed (trainableCandidateSegment parameters gradient eta u) target)
      (-eta * trainableInner
        (populationGradient fixed (trainableCandidateSegment parameters gradient eta s) target)
        gradient) s := by
  have hscalar : HasDerivAt (fun u : ℝ => -eta * (u - s)) (-eta) s := by
    simpa using ((hasDerivAt_id' s).sub_const s).const_mul (-eta)
  have hline := hasDerivAt_populationLoss_parameterPerturb fixed
    (trainableCandidateSegment parameters gradient eta s) gradient htarget
  have hcomposed := hline.comp_of_eq s hscalar (by ring)
  rw [show (fun u => populationLoss fixed
      (trainableCandidateSegment parameters gradient eta u) target) = fun u => populationLoss fixed
        (parameterPerturb (trainableCandidateSegment parameters gradient eta s) gradient
          (-eta * (u - s))) target by
        funext u
        rw [← trainableCandidateSegment_recenter]]
  rw [trainableInner_populationGradient fixed
    (trainableCandidateSegment parameters gradient eta s) gradient htarget]
  simpa only [Function.comp_def, mul_neg, neg_mul, mul_comm] using hcomposed

/-- At the start of the concrete simultaneous-GD candidate segment, the
population loss has the expected negative squared-gradient slope. -/
theorem hasDerivAt_populationLoss_trainableCandidateSegment_zero {n r : ℕ}
    (fixed : FixedParameters n r) (parameters : TrainableParameters n r)
    {target : ℝ → ℝ} (htarget : Continuous target) (eta : ℝ) :
    HasDerivAt
      (fun s => populationLoss fixed (trainableCandidateSegment parameters
        (populationGradient fixed parameters target) eta s) target)
      (-eta * trainableNormSq (populationGradient fixed parameters target)) 0 := by
  have hderiv := hasDerivAt_populationLoss_trainableCandidateSegment fixed parameters
    (populationGradient fixed parameters target) htarget eta 0
  simpa only [trainableCandidateSegment_eq_parameterPerturb, zero_mul, neg_zero,
    parameterPerturb_zero, trainableNormSq] using hderiv

end

end MMNNTrain
