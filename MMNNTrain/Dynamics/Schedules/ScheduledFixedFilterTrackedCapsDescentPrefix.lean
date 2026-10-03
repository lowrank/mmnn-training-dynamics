import MMNNTrain.Dynamics.Descent.ActualFixedFilterQuadraticTaylorPrefix
import MMNNTrain.Dynamics.StoppedPath.StoppedTrajectoryPrefix
import MMNNTrain.Model.Calculus.NetworkSecondVariationUniformEnvelopeQuadratic
import MMNNTrain.Model.Calculus.OuterPhaseDirectionalEnvelopeQuadratic
import MMNNTrain.Dynamics.StoppedPath.StoppedBallTangentCertificate
import MMNNTrain.Dynamics.Descent.CandidateSegment

/-!
# Tracked stopped-ball caps and half descent pay the fixed-filter Taylor charge

This bridge imports only tracked modules.  The explicit row-energy and output
caps bound the second variation on each complete candidate segment; the
existing finite-prefix half-descent theorem then pays all quadratic Taylor
errors.  Moving-kernel drift remains displayed.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The network-output Hessian coefficient from the tracked row-energy and
output-amplitude envelopes. -/
def scheduledFixedFilterHessianCap (n : ℕ) (outputCap rowEnergy : ℝ) : ℝ :=
  (n : ℝ) *
    (2 * Real.sqrt (((n : ℝ) + 1) * rowEnergy) +
      outputCap * Real.sqrt (((n : ℝ) + 1) * rowEnergy) ^ 2)

/-- The tracked row/output caps bound the output second variation along every
complete candidate segment.  This filter-independent geometric scaffold is
shared by the rational and smooth-cutoff forms of TeX `lem: decay ii`. -/
theorem ScheduledMMNNRun.postEntryNetworkSecondVariation_bound_of_trackedCaps
    {n r : ℕ} (run : ScheduledMMNNRun n r)
    (j : ℕ) (radius acceptedRadius stepRadius centerOutputCap rowEnergy : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k,
      |(run.postEntryTrajectory 0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, run.fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hstepRadius : 0 ≤ stepRadius)
    (haccepted : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory m) ≤ acceptedRadius)
    (hcomplete : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory m)
        (simultaneousStep (run.postEntryTrajectory m)
          (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
          (learningRate run.etaKick run.etaInfinity (m + 1))) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius) :
    ∀ m < j, ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      |networkSecondVariationAlong run.fixed (run.postEntryTrajectory m)
        (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
        (-learningRate run.etaKick run.etaInfinity (m + 1) * t) x| ≤
        scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
          trainableNormSq
            (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval) := by
  let eta : ℕ → ℝ := fun m ↦ learningRate run.etaKick run.etaInfinity (m + 1)
  let theta := run.postEntryTrajectory
  let Hf := scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy
  let P := Real.sqrt (((n : ℝ) + 1) * rowEnergy)
  have hU : 0 ≤ centerOutputCap + radius := add_nonneg hcenterCap hradius
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  intro m hm x t ht
  let gradient := populationGradient run.fixed (theta m) run.target.eval
  have hphase (k : Fin n) :
      outerPhaseDirectionalEnvelope run.fixed gradient k ≤
        P * Real.sqrt (trainableNormSq gradient) := by
    simpa only [P] using
      outerPhaseDirectionalEnvelope_le_sqrt_outerWeightRowEnergy_mul_sqrt_trainableNormSq
        run.fixed gradient k rowEnergy (hrow k)
  have hquadratic :
      networkSecondVariationUniformEnvelope run.fixed gradient
        (fun _ ↦ centerOutputCap + radius) ≤
          Hf * trainableNormSq gradient := by
    simpa only [Hf, scheduledFixedFilterHessianCap, P] using
      networkSecondVariationUniformEnvelope_le_quadratic_trainableNormSq
        run.fixed gradient (fun _ ↦ centerOutputCap + radius)
        (centerOutputCap + radius) P hU hP (fun _ ↦ le_rfl) hphase
  have hsegment : parameterPerturb (theta m) gradient (-eta m * t) =
      trainableCandidateSegment (theta m) gradient (eta m) t := by
    simp only [parameterPerturb, trainableCandidateSegment]
    congr 1
    ring
  have hball : trainableEuclideanDistance (theta 0)
      (parameterPerturb (theta m) gradient (-eta m * t)) ≤ radius := by
    rw [hsegment]
    exact trainableEuclideanDistance_center_candidateSegment_le
      (theta 0) (theta m) gradient (eta m) t acceptedRadius stepRadius radius
      hstepRadius ht.1 ht.2 (haccepted m hm) (hcomplete m hm) hmargin
  have hcap (k : Fin n) :
      |(parameterPerturb (theta m) gradient (-eta m * t)).outputAmplitude k| ≤
        centerOutputCap + radius := by
    calc
      _ ≤ |(theta 0).outputAmplitude k| + radius :=
        abs_outputAmplitude_le_of_trainableEuclideanDistance_le
          (theta 0) (parameterPerturb (theta m) gradient (-eta m * t))
          radius hball k
      _ ≤ centerOutputCap + radius := add_le_add (houtput k) (le_refl radius)
  simpa only [eta, theta, Hf] using
    (abs_networkSecondVariationAlong_le_networkSecondVariationAlongEnvelope
      run.fixed (theta m) gradient (-eta m * t) x).trans
      ((networkSecondVariationAlongEnvelope_le_uniformEnvelope
        run.fixed (theta m) gradient (-eta m * t)
        (fun _ ↦ centerOutputCap + radius) hcap).trans hquadratic)

/-- On a scheduled actual-population-gradient prefix, tracked ball geometry
and finite half descent bound the rational-low residual by entry size,
moving-kernel drift, and `2 Hf η∞ E`. -/
theorem ScheduledMMNNRun.positiveRidgeLowFilter_residual_bound_of_trackedCaps_halfDescent
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    {mu : ℝ} (hmu : 0 < mu)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (hstepNorm : ∀ m,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m‖ ≤ 2)
    (j : ℕ) (E radius acceptedRadius stepRadius centerOutputCap rowEnergy : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k,
      |(run.postEntryTrajectory 0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, run.fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hstepRadius : 0 ≤ stepRadius)
    (haccepted : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory m) ≤ acceptedRadius)
    (hcomplete : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory m)
        (simultaneousStep (run.postEntryTrajectory m)
          (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
          (learningRate run.etaKick run.etaInfinity (m + 1))) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ m < j,
      run.postEntryLossTrace (m + 1) ≤ run.postEntryLossTrace m -
        learningRate run.etaKick run.etaInfinity (m + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) :
    ‖positiveRidgeLowFilter
        (simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0)
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0)) hmu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory j)‖ ≤
      ‖positiveRidgeLowFilter
        (simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0)
        (populationL2TangentOperator_quadratic_nonneg run.fixed
          (run.postEntryTrajectory 0)) hmu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory 0)‖ +
        (∑ m ∈ Finset.range j,
          |learningRate run.etaKick run.etaInfinity (m + 1)| *
            (2 * ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m -
              simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0‖ *
                ‖simultaneousGDResidualL2 run.fixed run.target
                  run.postEntryTrajectory m‖)) +
          2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
            run.etaInfinity * E := by
  let eta : ℕ → ℝ := fun m ↦ learningRate run.etaKick run.etaInfinity (m + 1)
  let theta := run.postEntryTrajectory
  let Hf := scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy
  let gradientSq : ℕ → ℝ := fun m ↦
    trainableNormSq (populationGradient run.fixed (theta m) run.target.eval)
  have hHf : 0 ≤ Hf := by
    dsimp only [Hf, scheduledFixedFilterHessianCap]
    positivity
  have hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient run.fixed parameters run.target.eval)
        eta theta := by
    intro m
    simpa only [eta, theta, hgradient] using run.postEntry_exact_update m
  have hstep : ∀ m, 0 ≤ eta m ∧
      eta m * ‖simultaneousGDTangentOperator run.fixed theta m‖ ≤ 2 := by
    intro m
    have hb := learningRate_postEntry_bounds
      (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
    exact ⟨(lt_trans hInfinity hb.1).le, hstepNorm m⟩
  have hsecond0 := run.postEntryNetworkSecondVariation_bound_of_trackedCaps
    j radius acceptedRadius stepRadius centerOutputCap rowEnergy
    hradius hcenterCap houtput hrow hstepRadius haccepted hcomplete hmargin
  have hsecond : ∀ m < j, ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      |networkSecondVariationAlong run.fixed (theta m)
        (populationGradient run.fixed (theta m) run.target.eval) (-eta m * t) x| ≤
        Hf * gradientSq m := by
    simpa only [eta, theta, Hf, gradientSq] using hsecond0
  have hTaylor := simultaneousGD_positiveRidgeLowFilter_residual_bound_of_quadraticTaylorPrefix
    run.fixed run.target theta eta hn hGD hmu hstep j Hf hHf hsecond
  have hquad :
      (∑ m ∈ Finset.range j, (Hf * gradientSq m) * eta m ^ 2 / 2) ≤
        Hf * run.etaInfinity *
          (∑ m ∈ Finset.range j, eta m * gradientSq m) := by
    apply sum_quadraticTaylorPrefix_le_weightedGradientEnergy j eta gradientSq
      Hf run.etaInfinity hHf
    · intro m hm
      have hb := learningRate_postEntry_bounds
        (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
      exact ⟨(lt_trans hInfinity hb.1).le, hb.2.le⟩
    · intro m hm
      exact trainableNormSq_nonneg _
  have henergy : (∑ m ∈ Finset.range j, eta m * gradientSq m) ≤ 2 * E := by
    have hrun := run.postEntryWeightedGradientEnergy_le_of_halfDescent
      j E hentry hdescent
    simpa only [ScheduledMMNNRun.postEntryWeightedGradientEnergy, eta, theta,
      gradientSq, hgradient] using hrun
  have hTaylorBudget :
      (∑ m ∈ Finset.range j, (Hf * gradientSq m) * eta m ^ 2 / 2) ≤
        2 * Hf * run.etaInfinity * E := by
    calc
      _ ≤ Hf * run.etaInfinity *
            (∑ m ∈ Finset.range j, eta m * gradientSq m) := hquad
      _ ≤ Hf * run.etaInfinity * (2 * E) :=
        mul_le_mul_of_nonneg_left henergy (mul_nonneg hHf hInfinity.le)
      _ = 2 * Hf * run.etaInfinity * E := by ring
  calc
    _ ≤ ‖positiveRidgeLowFilter
          (simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0)
          (populationL2TangentOperator_quadratic_nonneg run.fixed
            (run.postEntryTrajectory 0)) hmu
          (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory 0)‖ +
        (∑ m ∈ Finset.range j,
          |learningRate run.etaKick run.etaInfinity (m + 1)| *
            (2 * ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m -
              simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0‖ *
                ‖simultaneousGDResidualL2 run.fixed run.target
                  run.postEntryTrajectory m‖)) +
        (∑ m ∈ Finset.range j, (Hf * gradientSq m) * eta m ^ 2 / 2) := by
      simpa only [eta, theta, gradientSq, Finset.sum_add_distrib, add_assoc] using hTaylor
    _ ≤ _ := by
      exact add_le_add (le_refl _) hTaylorBudget

/-- The smooth-cutoff counterpart of the preceding tracked-caps result.
The same segment-Hessian scaffold pays the Taylor sum, while the exact
smooth-filter recurrence supplies the entry residual and moving-kernel cost
required by TeX `lem: decay ii`. -/
theorem ScheduledMMNNRun.smoothSpectralLowFilter_residual_bound_of_trackedCaps_halfDescent
    {n r : ℕ} (run : ScheduledMMNNRun n r) (hn : n ≠ 0)
    (hgradient : ∀ parameters,
      run.parameterGradient parameters =
        populationGradient run.fixed parameters run.target.eval)
    (chi : ℝ → ℝ) (hcut : TeXSmoothSpectralCutoff chi)
    {mu : ℝ} (hmu : 0 < mu)
    (hInfinity : 0 < run.etaInfinity)
    (hKick : run.etaInfinity < run.etaKick)
    (j : ℕ)
    (hstepNorm : ∀ m < j,
      learningRate run.etaKick run.etaInfinity (m + 1) *
        ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m‖ ≤ 2)
    (E radius acceptedRadius stepRadius centerOutputCap rowEnergy : ℝ)
    (hradius : 0 ≤ radius) (hcenterCap : 0 ≤ centerOutputCap)
    (houtput : ∀ k,
      |(run.postEntryTrajectory 0).outputAmplitude k| ≤ centerOutputCap)
    (hrow : ∀ k, (∑ i, run.fixed.outerWeight k i ^ 2) ≤ rowEnergy)
    (hstepRadius : 0 ≤ stepRadius)
    (haccepted : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory 0)
        (run.postEntryTrajectory m) ≤ acceptedRadius)
    (hcomplete : ∀ m < j,
      trainableEuclideanDistance (run.postEntryTrajectory m)
        (simultaneousStep (run.postEntryTrajectory m)
          (populationGradient run.fixed (run.postEntryTrajectory m) run.target.eval)
          (learningRate run.etaKick run.etaInfinity (m + 1))) ≤ stepRadius)
    (hmargin : acceptedRadius + stepRadius ≤ radius)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hdescent : ∀ m < j,
      run.postEntryLossTrace (m + 1) ≤ run.postEntryLossTrace m -
        learningRate run.etaKick run.etaInfinity (m + 1) / 2 *
          trainableNormSq (run.parameterGradient (run.postEntryTrajectory m))) :
    ‖normalizedTangentSmoothSpectralLowFilterCLM run.fixed
        (run.postEntryTrajectory 0) chi mu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory j)‖ ≤
      ‖normalizedTangentSmoothSpectralLowFilterCLM run.fixed
        (run.postEntryTrajectory 0) chi mu
        (simultaneousGDResidualL2 run.fixed run.target run.postEntryTrajectory 0)‖ +
        (∑ m ∈ Finset.range j,
          |learningRate run.etaKick run.etaInfinity (m + 1)| *
            (2 * ‖simultaneousGDTangentOperator run.fixed run.postEntryTrajectory m -
              simultaneousGDTangentOperator run.fixed run.postEntryTrajectory 0‖ *
                ‖simultaneousGDResidualL2 run.fixed run.target
                  run.postEntryTrajectory m‖)) +
          2 * scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy *
            run.etaInfinity * E := by
  let eta : ℕ → ℝ := fun m ↦ learningRate run.etaKick run.etaInfinity (m + 1)
  let theta := run.postEntryTrajectory
  let Hf := scheduledFixedFilterHessianCap n (centerOutputCap + radius) rowEnergy
  let gradientSq : ℕ → ℝ := fun m ↦
    trainableNormSq (populationGradient run.fixed (theta m) run.target.eval)
  have hHf : 0 ≤ Hf := by
    dsimp only [Hf, scheduledFixedFilterHessianCap]
    positivity
  have hGD : IsExactSimultaneousGD
      (fun parameters ↦ populationGradient run.fixed parameters run.target.eval)
        eta theta := by
    intro m
    simpa only [eta, theta, hgradient] using run.postEntry_exact_update m
  have hstepPrefix : ∀ m < j, 0 ≤ eta m ∧
      eta m * ‖simultaneousGDTangentOperator run.fixed theta m‖ ≤ 2 := by
    intro m hm
    have hb := learningRate_postEntry_bounds
      (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
    exact ⟨(lt_trans hInfinity hb.1).le, hstepNorm m hm⟩
  have hsecond0 := run.postEntryNetworkSecondVariation_bound_of_trackedCaps
    j radius acceptedRadius stepRadius centerOutputCap rowEnergy
    hradius hcenterCap houtput hrow hstepRadius haccepted hcomplete hmargin
  have hsecond : ∀ m < j, ∀ x t, t ∈ Icc (0 : ℝ) 1 →
      |networkSecondVariationAlong run.fixed (theta m)
        (populationGradient run.fixed (theta m) run.target.eval) (-eta m * t) x| ≤
        Hf * gradientSq m := by
    simpa only [eta, theta, Hf, gradientSq] using hsecond0
  have hrec := simultaneousGD_smoothSpectralLowFilter_residual_bound_of_quadraticTaylorPrefix
    run.fixed run.target theta eta hn hGD chi hcut hmu j hstepPrefix Hf hHf hsecond
  have hquad :
      (∑ m ∈ Finset.range j, (Hf * gradientSq m) * eta m ^ 2 / 2) ≤
        Hf * run.etaInfinity *
          (∑ m ∈ Finset.range j, eta m * gradientSq m) := by
    apply sum_quadraticTaylorPrefix_le_weightedGradientEnergy j eta gradientSq
      Hf run.etaInfinity hHf
    · intro m hm
      have hb := learningRate_postEntry_bounds
        (Nat.succ_le_succ (Nat.zero_le m)) hInfinity hKick
      exact ⟨(lt_trans hInfinity hb.1).le, hb.2.le⟩
    · intro m hm
      exact trainableNormSq_nonneg _
  have henergy :
      (∑ m ∈ Finset.range j, eta m * gradientSq m) ≤ 2 * E := by
    have hrun := run.postEntryWeightedGradientEnergy_le_of_halfDescent
      j E hentry hdescent
    simpa only [ScheduledMMNNRun.postEntryWeightedGradientEnergy, eta, theta,
      gradientSq, hgradient] using hrun
  have hTaylorBudget :
      (∑ m ∈ Finset.range j, (Hf * gradientSq m) * eta m ^ 2 / 2) ≤
        2 * Hf * run.etaInfinity * E := by
    calc
      _ ≤ Hf * run.etaInfinity *
            (∑ m ∈ Finset.range j, eta m * gradientSq m) := hquad
      _ ≤ Hf * run.etaInfinity * (2 * E) :=
        mul_le_mul_of_nonneg_left henergy (mul_nonneg hHf hInfinity.le)
      _ = 2 * Hf * run.etaInfinity * E := by ring
  let D : ℕ → ℝ := fun m ↦
    |eta m| *
      (2 * ‖simultaneousGDTangentOperator run.fixed theta m -
        simultaneousGDTangentOperator run.fixed theta 0‖ *
          ‖simultaneousGDResidualL2 run.fixed run.target theta m‖)
  let Q : ℕ → ℝ := fun m ↦ (Hf * gradientSq m) * eta m ^ 2 / 2
  have hrec' :
      ‖normalizedTangentSmoothSpectralLowFilterCLM run.fixed (theta 0) chi mu
          (simultaneousGDResidualL2 run.fixed run.target theta j)‖ ≤
        ‖normalizedTangentSmoothSpectralLowFilterCLM run.fixed (theta 0) chi mu
          (simultaneousGDResidualL2 run.fixed run.target theta 0)‖ +
          ∑ m ∈ Finset.range j, (D m + Q m) := by
    simpa only [D, Q, eta, theta, gradientSq, Finset.sum_add_distrib, add_assoc] using hrec
  calc
    _ ≤ ‖normalizedTangentSmoothSpectralLowFilterCLM run.fixed (theta 0) chi mu
          (simultaneousGDResidualL2 run.fixed run.target theta 0)‖ +
        (∑ m ∈ Finset.range j, D m) +
          (∑ m ∈ Finset.range j, Q m) := by
      simpa only [Finset.sum_add_distrib, add_assoc] using hrec'
    _ ≤ ‖normalizedTangentSmoothSpectralLowFilterCLM run.fixed (theta 0) chi mu
          (simultaneousGDResidualL2 run.fixed run.target theta 0)‖ +
          (∑ m ∈ Finset.range j, D m) +
          2 * Hf * run.etaInfinity * E := by
      have htail :
          (∑ m ∈ Finset.range j, D m) +
            (∑ m ∈ Finset.range j, Q m) ≤
          (∑ m ∈ Finset.range j, D m) + 2 * Hf * run.etaInfinity * E := by
        linarith [hTaylorBudget]
      linarith [htail]
    _ = _ := by
      simp only [D, eta, theta, Hf]

end

end MMNNTrain

#print axioms MMNNTrain.ScheduledMMNNRun.positiveRidgeLowFilter_residual_bound_of_trackedCaps_halfDescent
#print axioms MMNNTrain.ScheduledMMNNRun.postEntryNetworkSecondVariation_bound_of_trackedCaps
#print axioms MMNNTrain.ScheduledMMNNRun.smoothSpectralLowFilter_residual_bound_of_trackedCaps_halfDescent
