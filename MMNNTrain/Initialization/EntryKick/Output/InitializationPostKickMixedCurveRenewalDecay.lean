import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMixedCurveGaussianKernel
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickPointScoreSeparation

/-!
# Population old--new renewal decay on the entry shell

The point-score separation theorem feeds directly into the mixed Gaussian
kernel.  This is the deterministic population half of the manuscript's
renewal estimate.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The literal post-kick and initial hidden curves used by the renewal
operator. -/
def initializationPostFirstKickHiddenCurvePair
    (target : RealTrigPolynomial) {n r : ℕ} (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) :
    (ℝ → Fin r → ℝ) × (ℝ → Fin r → ℝ) :=
  (hiddenCurve (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval)
        (etaKick n r expansion)),
    hiddenCurve (decodeInitialization z).1 (decodeInitialization z).2)

/-- Uniform point-score separation makes the population old--new covariance
exponentially small at every physical source pair. -/
theorem fullEntryEvent_postFirstKickMixedPopulationKernel_le_renewal
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (target : RealTrigPolynomial)
    (hn : n ≠ 0) (hr : r ≠ 0)
    (expansion q Lambda s : ℝ) (hq : 0 ≤ q)
    (hscore : ∀ x ∈ Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      postKickMixedCurvePopulationGaussianKernel r
        (initializationPostFirstKickHiddenCurvePair target expansion z).1
        (initializationPostFirstKickHiddenCurvePair target expansion z).2 x y ≤
      Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2 := by
  intro x hx y hy
  have hsep := fullEntryEvent_uniformPointScoreEnergy_lower_oldNewSeparation_shellScale
    B A W H z hz target.continuous_eval hn hr expansion q Lambda s hq hscore
      hs hLambda hkick hold x hx y hy
  apply postKickMixedCurvePopulationGaussianKernel_le_exp_sq_of_norm_separation
    hr _ _ x y (Lambda / (2 * s ^ 2))
  · have hLambdaNonneg : 0 ≤ Lambda := by
      exact (by positivity : 0 ≤ 8 * s ^ 2).trans hLambda
    exact div_nonneg hLambdaNonneg (by positivity)
  · change Lambda / (2 * s ^ 2) ≤
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) x -
        hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 y‖ / Real.sqrt (r : ℝ)
    exact hsep

end

end MMNNTrain
