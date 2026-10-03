import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetRenewal
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure

/-!
# Conditional probability adapter for mixed-kernel renewal

The analytic net controls the mixed kernel on the physical interval. The
population decay additionally requires a literal uniform point-score lower
bound. Their intersection directly bounds the exact amplitude correction;
the point-score probability remains an explicit input.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The literal point-score event required by the population renewal bound. -/
def initializationPostKickMixedPointScoreGoodEvent
    (target : RealTrigPolynomial) (n r : ℕ) (q : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ x ∈ Icc (-1 : ℝ) 1,
    initialHiddenKickPointScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z)
      (decodeInitialization z).1 x q}

/-- The exact stochastic intersection for mixed-kernel renewal. -/
def initializationPostKickMixedNetScoreGoodEvent
    (target : RealTrigPolynomial) (n r d L N : ℕ)
    (B A W H step epsilon expansion q : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickMixedAnalyticCurveNetGoodEvent target n r d L N
      B A W H step epsilon expansion ∩
    initializationPostKickMixedPointScoreGoodEvent target n r q

/-- Any separate probability bound for the point-score event adds exactly
one charge to the established mixed-net failure. -/
theorem measureReal_initializationPostKickMixedNetScoreGoodEvent_compl_le
    (target : RealTrigPolynomial) (n r d L N : ℕ)
    (B A W H step epsilon expansion q netFailure scoreFailure : ℝ)
    (hnet :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickMixedAnalyticCurveNetGoodEvent target n r d L N
          B A W H step epsilon expansion)ᶜ ≤ netFailure)
    (hscore :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickMixedPointScoreGoodEvent target n r q)ᶜ ≤ scoreFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickMixedNetScoreGoodEvent target n r d L N
        B A W H step epsilon expansion q)ᶜ ≤
      netFailure + scoreFailure := by
  rw [initializationPostKickMixedNetScoreGoodEvent, compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add hnet hscore)

/-- The proved analytic-net concentration supplies its explicit failure
budget. Only the point-score failure probability is an assumption. -/
theorem measureReal_initializationPostKickMixedNetScoreGoodEvent_compl_le_explicit
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H step epsilon expansion q scoreFailure : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hepsilon : 0 ≤ epsilon)
    (hscore :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickMixedPointScoreGoodEvent target n r q)ᶜ ≤ scoreFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickMixedNetScoreGoodEvent target n r d L N
        B A W H step epsilon expansion q)ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H +
        postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon + scoreFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let net := initializationPostKickMixedAnalyticCurveNetGoodEvent target n r d L N
    B A W H step epsilon expansion
  have hnetMeas : MeasurableSet net := by
    dsimp only [net, initializationPostKickMixedAnalyticCurveNetGoodEvent]
    exact (measurableSet_fullEntryEvent n r B A W H).inter
      (measurableSet_initializationPostKickMixedAnalyticCurveNetBadEvent
        n r d L N
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion)
        (initializationInitialAnalyticTaylorCoefficientRadius n r H)
        step epsilon).compl
  have hnetGood : 1 - (fullEntryGaussianFailureBudget n r B A W H +
      postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon) ≤ μ.real net := by
    exact measureReal_initializationPostKickMixedAnalyticCurveNetGoodEvent_lower
      target hn hr hN hB hA hW hH hepsilon
  have hnetSum : μ.real net + μ.real netᶜ = 1 :=
    probReal_add_probReal_compl hnetMeas
  have hnetFail : μ.real netᶜ ≤ fullEntryGaussianFailureBudget n r B A W H +
      postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon := by
    linarith
  exact measureReal_initializationPostKickMixedNetScoreGoodEvent_compl_le
    target n r d L N B A W H step epsilon expansion q
    (fullEntryGaussianFailureBudget n r B A W H +
      postKickMixedAnalyticCurveNetFailureBudget n r d L N epsilon)
    scoreFailure hnetFail hscore

/-- On the joint event, the existing analytic-net and population-decay
theorems give the exact output-amplitude correction bound on `[-1,1]`. -/
theorem norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedNetScore
    (target : RealTrigPolynomial) {n r d L N : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {B A W H step epsilon expansion q Lambda s : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon) (hq : 0 ≤ q)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    (holdReach :
      2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickMixedNetScoreGoodEvent target n r d L N
      B A W H step epsilon expansion q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s) :
    ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤
      |etaKick n r expansion| * (n : ℝ) *
        (Real.exp (-((Lambda / (2 * s ^ 2)) ^ 2 / 6)) / 2 +
          (epsilon + ((r : ℝ) * W +
            postKickMixedAnalyticCurveCommonEnvelope
              target n r d L B A W H step expansion / 3) *
            (2 * postKickMixedAnalyticCurveCommonApproximationError
                target n r d B A W H step expansion +
              postKickMixedAnalyticCurveCommonLipschitz
                target n r d L B A W H step expansion * (4 / N)))) *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := by
  exact norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedAnalyticCurveNet
    target hn hr hN hB hA hW hH hstep hepsilon hq hnewReach holdReach
      hz.1 hz.2 hs hLambda hkick hold

#print axioms measureReal_initializationPostKickMixedNetScoreGoodEvent_compl_le_explicit
#print axioms norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixedNetScore

end

end MMNNTrain
