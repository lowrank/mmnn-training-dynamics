import MMNNTrain.InitializationFullEntryManuscriptBudgetMargin
import MMNNTrain.InitializationFullEntryManuscriptBudgetPrefix
import MMNNTrain.InitializationFullEntryPostEntryTangentEnvelope

/-!
# Finite-horizon candidate-ball containment from the manuscript budget

The existing full-entry manuscript prefix proves containment for the literal
initialized trajectory once its candidate-margin and curvature-schedule
inputs are supplied.  This adapter replaces the margin input by the explicit
full-entry tangent-diagonal cap and its manuscript width calibration.  The
finite-horizon curvature schedule remains visible as a hypothesis.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The manuscript weighted-energy budget, explicit tangent-width
calibration, and stopped-ball curvature schedule place every actual
post-entry candidate segment through time `N` in the radius-`rho` ball about
the literal first post-entry iterate.

The condition `hstable` is the remaining time-uniform regularity/stability
input needed by the finite-prefix descent argument; this theorem does not
derive that analytic bound. -/
theorem fullEntryEvent_postEntryCandidateBall_distance_le_of_budget_width
    (target : RealTrigPolynomial) {n r : ℕ}
    (B A W H etaKick etaInfinity E rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hInfinity : 0 < etaInfinity) (hKick : etaInfinity < etaKick)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (N : ℕ)
    (hentry : initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ E)
    (hrho : 0 ≤ rho)
    (hbudget : 4 * E * etaInfinity * N ≤ (3 * rho / 4) ^ 2)
    (hwidth : 225 * etaInfinity *
      fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho ≤ 2 * N)
    (hstable : ∀ t < N,
      learningRate etaKick etaInfinity (t + 1) *
        populationLossLineUniformCurvatureQuadraticConstant n
          (B + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho) +
            (n : ℝ) * (A +
              (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho)) +
            target.coefficientSum)
          (A + (etaKick * Real.sqrt (fullEntryGradientNormSqCap target n r B A W) + rho))
          ((r : ℝ) * W ^ 2) ≤ 1) :
    ∀ t < N, ∀ s ∈ Icc (0 : ℝ) 1,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryTrajectory 0)
        ((initializedPopulationGradientRun target etaKick etaInfinity z).postEntryCandidateSegment
          t s) ≤ rho := by
  let run := initializedPopulationGradientRun target etaKick etaInfinity z
  have hentryRun : run.postEntryLossTrace 0 ≤ E := by
    simpa only [run, initializedMMNNPostEntryLoss] using hentry
  have hE : 0 ≤ E := by
    have hnonneg := run.postEntryLossTrace_nonneg 0
    linarith
  have hscalarMargin :
      4 * etaInfinity ^ 2 *
        (2 * fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho * E) ≤
          (rho / 10) ^ 2 :=
    candidateMargin_of_manuscriptBudget_and_widthCalibration etaInfinity E
      (fullEntryPostEntryTangentDiagonalCap target n r B A W etaKick rho)
      (N : ℝ) rho hE hInfinity.le (by simpa using hbudget) (by simpa using hwidth)
  have hmargin :=
    fullEntryEvent_candidateMargin_of_postEntryTangentCap target B A W H etaKick etaInfinity
      E rho hB hA hW hInfinity hKick z hz hE hrho hscalarMargin
  exact fullEntryEvent_initializedPopulationGradientRun_postEntry_candidateSegment_distance_le_of_manuscriptBudget
    target B A W H etaKick etaInfinity E rho hB hA hW hInfinity hKick z hz N hentry hrho
    hbudget hmargin hstable

#print axioms fullEntryEvent_postEntryCandidateBall_distance_le_of_budget_width

end

end MMNNTrain
