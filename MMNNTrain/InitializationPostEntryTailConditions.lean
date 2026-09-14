import MMNNTrain.InitializedEntryTailMainTheorem

/-!
Intrinsic and remaining fields of the initialized post-entry tail certificate.
-/

namespace MMNNTrain

noncomputable section

/-- The actual initialized post-entry population loss is nonnegative at every
time, independently of any stopped-path argument. -/
theorem initializedMMNNPostEntryLoss_nonneg {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ) (t : ℕ) :
    0 ≤ initializedMMNNPostEntryLoss target etaKick etaInfinity z t :=
  (initializedPopulationGradientRun target etaKick etaInfinity z).postEntryLossTrace_nonneg t

/-- The actual initialized post-entry squared gradient is nonnegative at every
time by the finite Euclidean/Frobenius norm identity. -/
theorem initializedMMNNPostEntryGradientSq_nonneg {n r : ℕ} (target : RealTrigPolynomial)
    (etaKick etaInfinity : ℝ) (z : InitializationCoordinate n r → ℝ) (t : ℕ) :
    0 ≤ initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t := by
  unfold initializedMMNNPostEntryGradientSq
  exact trainableNormSq_nonneg _

/-- Build the initialized scheduled tail from its remaining scalar, descent,
and strictly-positive-time PL fields.  The two sign fields are intrinsic to
the concrete MMNN definitions, so no analytic tail proof need repeat them. -/
theorem initializedMMNNPostEntry_scheduledTrajectoryTailConditions_of_descent_pl
    {n r : ℕ} (target : RealTrigPolynomial) (etaKick etaInfinity hessianBound nmu : ℝ)
    (z : InitializationCoordinate n r → ℝ) (hetaInfinity : 0 < etaInfinity)
    (hetaInfinity_lt_kick : etaInfinity < etaKick) (hhessian : 0 ≤ hessianBound)
    (hnmu : 0 ≤ nmu) (hstability : 2 * etaInfinity * hessianBound ≤ 1)
    (hrate_le_one : etaInfinity * nmu / 2 ≤ 1)
    (hdescent : ∀ t, initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
      initializedMMNNPostEntryLoss target etaKick etaInfinity z t -
        learningRate etaKick etaInfinity (t + 1) *
          (1 - hessianBound * learningRate etaKick etaInfinity (t + 1) / 2) *
            initializedMMNNPostEntryGradientSq target etaKick etaInfinity z t)
    (hpl_succ : ∀ t, nmu * initializedMMNNPostEntryLoss target etaKick etaInfinity z (t + 1) ≤
      initializedMMNNPostEntryGradientSq target etaKick etaInfinity z (t + 1)) :
    ScheduledTrajectoryTailConditions
      (initializedMMNNPostEntryLoss target etaKick etaInfinity z)
      (initializedMMNNPostEntryGradientSq target etaKick etaInfinity z)
      etaKick etaInfinity hessianBound nmu where
  loss_nonneg := initializedMMNNPostEntryLoss_nonneg target etaKick etaInfinity z
  gradientSq_nonneg := initializedMMNNPostEntryGradientSq_nonneg target etaKick etaInfinity z
  etaInfinity_pos := hetaInfinity
  etaInfinity_lt_kick := hetaInfinity_lt_kick
  hessian_nonneg := hhessian
  nmu_nonneg := hnmu
  stability := hstability
  rate_le_one := hrate_le_one
  taylor_descent := hdescent
  pl_succ := hpl_succ

end

end MMNNTrain
