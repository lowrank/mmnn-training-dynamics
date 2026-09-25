import MMNNTrain.SimultaneousStepNetworkTaylorQuadraticBound
import MMNNTrain.NetworkSecondVariationUniformEnvelopeQuadratic
import MMNNTrain.OuterPhaseDirectionalEnvelopeQuadratic
import MMNNTrain.StoppedBallTangentCertificate
import MMNNTrain.CandidateSegment

/-!
# Quadratic network Taylor bound from tracked stopped-ball envelopes

This file uses only the lower-level tracked second-variation envelopes, the
tracked candidate-segment radius lemma, and the literal Taylor bridge.  It
does not depend on the separate population-loss regularity modules.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The explicit row-energy/output-amplitude network Hessian cap. -/
def trackedBallNetworkHessianCap (n : ℕ) (outputCap rowEnergy : ℝ) : ℝ :=
  (n : ℝ) *
    (2 * Real.sqrt (((n : ℝ) + 1) * rowEnergy) +
      outputCap * Real.sqrt (((n : ℝ) + 1) * rowEnergy) ^ 2)

/-- The existing row-energy and amplitude envelopes yield a concrete
quadratic bound on the literal `L²` simultaneous-step remainder. -/
theorem norm_simultaneousStepNetworkTaylorRemainderL2_le_of_trackedBallCaps
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters gradient : TrainableParameters n r)
    (eta radius acceptedRadius stepRadius centerOutputCap rowEnergy : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k, |center.outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hstepRadius : 0 ≤ stepRadius)
    (haccepted : trainableEuclideanDistance center parameters ≤ acceptedRadius)
    (hstep : trainableEuclideanDistance parameters
      (simultaneousStep parameters gradient eta) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius) :
    ‖simultaneousStepNetworkTaylorRemainderL2 fixed parameters gradient eta‖ ≤
      trackedBallNetworkHessianCap n (centerOutputCap + radius) rowEnergy *
        trainableNormSq gradient * eta ^ 2 / 2 := by
  let U := centerOutputCap + radius
  let P := Real.sqrt (((n : ℝ) + 1) * rowEnergy)
  let Hf := trackedBallNetworkHessianCap n U rowEnergy
  let q := trainableNormSq gradient
  have hU : 0 ≤ U := add_nonneg hcenterCap hradius
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hHf : 0 ≤ Hf := by
    dsimp only [Hf, trackedBallNetworkHessianCap, P]
    positivity
  have hq : 0 ≤ q := trainableNormSq_nonneg gradient
  have hphase (k : Fin n) :
      outerPhaseDirectionalEnvelope fixed gradient k ≤
        P * Real.sqrt (trainableNormSq gradient) := by
    simpa only [P] using
      outerPhaseDirectionalEnvelope_le_sqrt_outerWeightRowEnergy_mul_sqrt_trainableNormSq
        fixed gradient k rowEnergy (hrow k)
  have hquadratic :
      networkSecondVariationUniformEnvelope fixed gradient (fun _ ↦ U) ≤ Hf * q := by
    simpa only [Hf, trackedBallNetworkHessianCap, P, q] using
      networkSecondVariationUniformEnvelope_le_quadratic_trainableNormSq
        fixed gradient (fun _ ↦ U) U P hU hP (fun _ ↦ le_rfl) hphase
  have hsecond (x t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |networkSecondVariationAlong fixed parameters gradient (-eta * t) x| ≤
        Hf * q := by
    have hsegment : parameterPerturb parameters gradient (-eta * t) =
        trainableCandidateSegment parameters gradient eta t := by
      simp only [parameterPerturb, trainableCandidateSegment]
      congr 1
      ring
    have hball : trainableEuclideanDistance center
        (parameterPerturb parameters gradient (-eta * t)) ≤ radius := by
      rw [hsegment]
      exact trainableEuclideanDistance_center_candidateSegment_le
        center parameters gradient eta t acceptedRadius stepRadius radius
        hstepRadius ht.1 ht.2 haccepted hstep hmargin
    have hcap (k : Fin n) :
        |(parameterPerturb parameters gradient (-eta * t)).outputAmplitude k| ≤ U := by
      calc
        _ ≤ |center.outputAmplitude k| + radius :=
          abs_outputAmplitude_le_of_trainableEuclideanDistance_le
            center (parameterPerturb parameters gradient (-eta * t)) radius hball k
        _ ≤ U := by dsimp only [U]; linarith [houtput k]
    exact (abs_networkSecondVariationAlong_le_networkSecondVariationAlongEnvelope
      fixed parameters gradient (-eta * t) x).trans
      ((networkSecondVariationAlongEnvelope_le_uniformEnvelope
        fixed parameters gradient (-eta * t) (fun _ ↦ U) hcap).trans hquadratic)
  have hTaylor := norm_simultaneousStepNetworkTaylorRemainderL2_le_of_secondVariation
    fixed parameters gradient eta (Hf * q) (mul_nonneg hHf hq) hsecond
  simpa only [Hf, q, mul_assoc] using hTaylor

#print axioms norm_simultaneousStepNetworkTaylorRemainderL2_le_of_trackedBallCaps

end

end MMNNTrain
