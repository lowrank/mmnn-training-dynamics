import MMNNTrain.Model.Network.GradientInterface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
The exact pointwise first variation of the MMNN output in a trainable
direction.  This is a finite-dimensional chain-rule calculation; it is kept
separate from the later interchange of derivative and population integral.
-/

namespace MMNNTrain

noncomputable section

/-- The variation of one learned hidden coordinate in a trainable direction. -/
def hiddenDirectionalVariation {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (i : Fin r) (x : ℝ) : ℝ :=
  direction.hiddenBias i +
    ∑ j, direction.hiddenWeight i j * innerFeature fixed j x

/-- The induced variation of one fixed outer affine phase. -/
def outerPhaseDirectionalVariation {n r : ℕ} (fixed : FixedParameters n r)
    (direction : TrainableParameters n r) (k : Fin n) (x : ℝ) : ℝ :=
  ∑ i, fixed.outerWeight k i * hiddenDirectionalVariation fixed direction i x

/-- The pointwise directional derivative at the base parameter. -/
def networkFirstVariation {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (x : ℝ) : ℝ :=
  direction.outputBias +
    ∑ k, (direction.outputAmplitude k * outerFeature fixed parameters k x +
      parameters.outputAmplitude k *
        (Real.cos (outerPhase fixed parameters k x) *
          outerPhaseDirectionalVariation fixed direction k x))

/-- The first variation evaluated at an arbitrary point of the affine
parameter line. -/
def networkFirstVariationAlong {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (t x : ℝ) : ℝ :=
  direction.outputBias +
    ∑ k, (direction.outputAmplitude k *
        outerFeature fixed (parameterPerturb parameters direction t) k x +
      (parameterPerturb parameters direction t).outputAmplitude k *
        (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
          outerPhaseDirectionalVariation fixed direction k x))

/-- Affine perturbation returns to its base point at time zero. -/
theorem parameterPerturb_zero {n r : ℕ}
    (parameters direction : TrainableParameters n r) :
    parameterPerturb parameters direction 0 = parameters := by
  cases parameters
  simp only [parameterPerturb, simultaneousStep, neg_zero, zero_mul, sub_zero]

/-- The scalar affine function used by every trainable coordinate. -/
private theorem hasDerivAt_affine (c d t : ℝ) :
    HasDerivAt (fun s : ℝ => c + s * d) d t := by
  apply HasDerivAt.congr_of_eventuallyEq
    (show HasDerivAt ((fun _ : ℝ => c) + fun s => s * d) d t by
      simpa only [zero_add, one_mul, id_eq] using
        (hasDerivAt_const t c).add ((hasDerivAt_id t).mul_const d))
  exact Filter.Eventually.of_forall (fun _ => rfl)

/-- Along an affine parameter perturbation, every learned hidden coordinate
is affine with the expected directional coefficient. -/
theorem hiddenCoordinate_parameterPerturb {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (i : Fin r) (x t : ℝ) :
    hiddenCoordinate fixed (parameterPerturb parameters direction t) i x =
      hiddenCoordinate fixed parameters i x +
        t * hiddenDirectionalVariation fixed direction i x := by
  simp only [hiddenCoordinate, parameterPerturb, simultaneousStep,
    hiddenDirectionalVariation, neg_mul, sub_neg_eq_add, add_mul,
    Finset.sum_add_distrib]
  conv_rhs =>
    rw [mul_add]
    rw [Finset.mul_sum]
  ring_nf

/-- Along an affine parameter perturbation, every outer phase is affine with
the expected directional coefficient. -/
theorem outerPhase_parameterPerturb {n r : ℕ} (fixed : FixedParameters n r)
    (parameters direction : TrainableParameters n r) (k : Fin n) (x t : ℝ) :
    outerPhase fixed (parameterPerturb parameters direction t) k x =
      outerPhase fixed parameters k x +
        t * outerPhaseDirectionalVariation fixed direction k x := by
  simp only [outerPhase, hiddenCurve, hiddenCoordinate_parameterPerturb,
    outerPhaseDirectionalVariation, mul_add, Finset.sum_add_distrib]
  conv_rhs =>
    rw [Finset.mul_sum]
  have hcomm :
      (∑ i, fixed.outerWeight k i *
          (t * hiddenDirectionalVariation fixed direction i x)) =
        ∑ i, t *
          (fixed.outerWeight k i * hiddenDirectionalVariation fixed direction i x) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hcomm]
  ring

/-- The moving outer feature has the chain-rule directional derivative. -/
theorem hasDerivAt_outerFeature_parameterPerturb {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (k : Fin n) (t x : ℝ) :
    HasDerivAt
      (fun t => outerFeature fixed (parameterPerturb parameters direction t) k x)
      (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
        outerPhaseDirectionalVariation fixed direction k x) t := by
  have hphase : HasDerivAt
      (fun t => outerPhase fixed (parameterPerturb parameters direction t) k x)
      (outerPhaseDirectionalVariation fixed direction k x) t := by
    simpa only [outerPhase_parameterPerturb] using
      hasDerivAt_affine (outerPhase fixed parameters k x)
        (outerPhaseDirectionalVariation fixed direction k x) t
  simpa only [outerFeature] using hphase.sin

/-- The MMNN output has its exact first variation at every point of an affine
parameter line. -/
theorem hasDerivAt_network_parameterPerturb_along {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (t x : ℝ) :
    HasDerivAt (fun t => network fixed (parameterPerturb parameters direction t) x)
      (networkFirstVariationAlong fixed parameters direction t x) t := by
  have hBias : HasDerivAt
      (fun t => (parameterPerturb parameters direction t).outputBias)
      direction.outputBias t := by
    simpa only [parameterPerturb, simultaneousStep, neg_mul, sub_neg_eq_add] using
      hasDerivAt_affine parameters.outputBias direction.outputBias t
  have hAmplitude (k : Fin n) : HasDerivAt
      (fun t => (parameterPerturb parameters direction t).outputAmplitude k)
      (direction.outputAmplitude k) t := by
    simpa only [parameterPerturb, simultaneousStep, neg_mul, sub_neg_eq_add] using
      hasDerivAt_affine (parameters.outputAmplitude k)
        (direction.outputAmplitude k) t
  have hTerm (k : Fin n) : HasDerivAt
      (fun t => (parameterPerturb parameters direction t).outputAmplitude k *
        outerFeature fixed (parameterPerturb parameters direction t) k x)
      (direction.outputAmplitude k *
          outerFeature fixed (parameterPerturb parameters direction t) k x +
        (parameterPerturb parameters direction t).outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            outerPhaseDirectionalVariation fixed direction k x)) t := by
    apply HasDerivAt.congr_of_eventuallyEq
      (show HasDerivAt
          ((fun s => (parameterPerturb parameters direction s).outputAmplitude k) *
            fun s => outerFeature fixed (parameterPerturb parameters direction s) k x)
          (direction.outputAmplitude k *
              outerFeature fixed (parameterPerturb parameters direction t) k x +
            (parameterPerturb parameters direction t).outputAmplitude k *
              (Real.cos (outerPhase fixed
                (parameterPerturb parameters direction t) k x) *
                outerPhaseDirectionalVariation fixed direction k x)) t by
        exact (hAmplitude k).mul
          (hasDerivAt_outerFeature_parameterPerturb fixed parameters direction k t x))
    exact Filter.Eventually.of_forall (fun _ => rfl)
  have hSum : HasDerivAt
      (fun t => ∑ k, (parameterPerturb parameters direction t).outputAmplitude k *
        outerFeature fixed (parameterPerturb parameters direction t) k x)
      (∑ k, (direction.outputAmplitude k *
          outerFeature fixed (parameterPerturb parameters direction t) k x +
        (parameterPerturb parameters direction t).outputAmplitude k *
          (Real.cos (outerPhase fixed (parameterPerturb parameters direction t) k x) *
            outerPhaseDirectionalVariation fixed direction k x))) t := by
    apply HasDerivAt.congr_of_eventuallyEq
      (HasDerivAt.sum (u := Finset.univ)
        (A := fun k s => (parameterPerturb parameters direction s).outputAmplitude k *
          outerFeature fixed (parameterPerturb parameters direction s) k x)
        (A' := fun k => direction.outputAmplitude k *
          outerFeature fixed (parameterPerturb parameters direction t) k x +
          (parameterPerturb parameters direction t).outputAmplitude k *
            (Real.cos (outerPhase fixed
              (parameterPerturb parameters direction t) k x) *
              outerPhaseDirectionalVariation fixed direction k x))
        (fun k _ => hTerm k))
    exact Filter.Eventually.of_forall (fun s => by rw [Finset.sum_apply])
  apply HasDerivAt.congr_of_eventuallyEq
    (show HasDerivAt
        ((fun s => (parameterPerturb parameters direction s).outputBias) +
          fun s => ∑ k, (parameterPerturb parameters direction s).outputAmplitude k *
            outerFeature fixed (parameterPerturb parameters direction s) k x)
        (networkFirstVariationAlong fixed parameters direction t x) t by
      simpa only [networkFirstVariationAlong] using hBias.add hSum)
  exact Filter.Eventually.of_forall (fun _ => rfl)

/-- The general first-variation formula specializes at the base point. -/
theorem networkFirstVariationAlong_zero {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (x : ℝ) :
    networkFirstVariationAlong fixed parameters direction 0 x =
      networkFirstVariation fixed parameters direction x := by
  simp only [networkFirstVariationAlong, networkFirstVariation,
    parameterPerturb_zero]

/-- The MMNN output has the stated exact directional derivative at the base
parameter.  This is the pointwise calculus input for population gradients. -/
theorem hasDerivAt_network_parameterPerturb {n r : ℕ}
    (fixed : FixedParameters n r) (parameters direction : TrainableParameters n r)
    (x : ℝ) :
    HasDerivAt (fun t => network fixed (parameterPerturb parameters direction t) x)
      (networkFirstVariation fixed parameters direction x) 0 := by
  simpa only [networkFirstVariationAlong_zero] using
    hasDerivAt_network_parameterPerturb_along fixed parameters direction 0 x

end

end MMNNTrain
