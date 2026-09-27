import MMNNTrain.InitializationSharpFirstKickDisplacement
import MMNNTrain.InitializationFullEntryGaussianBudgetLogarithmicRank
import MMNNTrain.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure
import MMNNTrain.InitializationPostKickFineGridLogarithmicSchedule
import MMNNTrain.InitializationFullEntryGaussianTrainableUniformBound
import MMNNTrain.Paper.UniformInitializedGaussianFields

/-!
# High-probability packaging of the literal first post-entry displacement

This owner assembles the already-proved deterministic first-kick estimate on
an explicit intersection of the manuscript initial-residual event, the
scheduled regularity-ball event, and the shared-quantile full-entry event.
The three failure charges are combined without an independence assumption.
-/

namespace MMNNTrain

open Filter MeasureTheory

noncomputable section

/-- The explicit event on which the paper residual cap, full-entry bounds,
and the scheduled first-field/row regularity bounds all hold.  The full-entry
factor is kept explicit: it is not implied by membership in the regularity
event. -/
def initializationFirstKickPaperGoodEvent (R D : ℝ) (n : ℕ) :
    Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  fullEntryEvent n r
      (fullEntryGaussianTrainableThreshold n r δ)
      (fullEntryGaussianTrainableThreshold n r δ)
      (fullEntryGaussianOuterThreshold n r δ)
      (fullEntryGaussianTrainableThreshold n r δ) ∩
    (initializationPaperInitialResidualGoodEvent R D n ∩
      initializationPostKickRegularityBallScheduledGoodEvent R (D + 4) n)

/-- The first-kick packaging event is measurable. -/
theorem measurableSet_initializationFirstKickPaperGoodEvent
    (R D : ℝ) (n : ℕ) :
    MeasurableSet (initializationFirstKickPaperGoodEvent R D n) := by
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  exact (measurableSet_fullEntryEvent n r
      (fullEntryGaussianTrainableThreshold n r δ)
      (fullEntryGaussianTrainableThreshold n r δ)
      (fullEntryGaussianOuterThreshold n r δ)
      (fullEntryGaussianTrainableThreshold n r δ)).inter
    ((measurableSet_initializationPaperInitialResidualGoodEvent R D n).inter
      (measurableSet_initializationPostKickRegularityBallScheduledGoodEvent
        R (D + 4) n))

/-- The explicit intersection event fails with at most the existing inverse-
log charges: `100 (D+20)` for the initial residual, `1` for full entry, and
`14` for the scheduled regularity/row event.  The latter is scheduled at
`D+4`, then reduced to the common tolerance using `log n ≥ 1`. -/
theorem eventually_initializationFirstKickPaperGoodEvent_compl_le
    {R D : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
        Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
        (initializationFirstKickPaperGoodEvent R D n)ᶜ ≤
          (100 * (D + 20) + 15) * logarithmicTailTolerance n D := by
  have hfullBudget :=
    eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
      (by linarith : 0 < R) hD
  have hresidual := eventually_initializationPaperInitialResidualLemma
    (R := R) hD target htarget
  have hregularity :=
    eventually_initializationPostKickRegularityBallScheduledGoodEvent_failure_le
      R (D + 4) hR (by linarith)
  have hlogT : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hfullBudget, hresidual, hregularity,
    hlogT.eventually (eventually_ge_atTop 1)]
      with n hfullBudget hresidual hregularity hlog
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let B := fullEntryGaussianTrainableThreshold n r δ
  let A := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let H := fullEntryGaussianTrainableThreshold n r δ
  let full := fullEntryEvent n r B A W H
  let residual := initializationPaperInitialResidualGoodEvent R D n
  let regularity := initializationPostKickRegularityBallScheduledGoodEvent R (D + 4) n
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hbudget : fullEntryGaussianFailureBudget n r B A W H ≤ δ := by
    simpa only [r, δ, B, A, W, H] using hfullBudget
  have hB : 0 ≤ B := by dsimp [B]; exact Real.sqrt_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; exact Real.sqrt_nonneg _
  have hW : 0 ≤ W := by dsimp [W]; exact Real.sqrt_nonneg _
  have hH : 0 ≤ H := by dsimp [H]; exact Real.sqrt_nonneg _
  have hfullLower : 1 - fullEntryGaussianFailureBudget n r B A W H ≤
      μ.real full := by
    simpa only [μ, full] using
      initialization_fullEntry_measure_lower_bound_calibrated n r hB hA hW hH
  have hfullSum : μ.real full + μ.real fullᶜ = 1 := by
    exact probReal_add_probReal_compl
      (measurableSet_fullEntryEvent n r B A W H)
  have hfullTail : μ.real fullᶜ ≤ δ := by
    dsimp only [μ] at hfullLower hfullSum ⊢
    linarith
  have hresidualTail : μ.real residualᶜ ≤ 100 * (D + 20) * δ := by
    simpa only [μ, residual, r, δ] using hresidual.1
  have hregularityTail : μ.real regularityᶜ ≤ 14 * δ := by
    have hraw : μ.real regularityᶜ ≤
        14 * logarithmicTailTolerance n (D + 4) := by
      simpa only [μ, regularity] using hregularity
    have htol : logarithmicTailTolerance n (D + 4) ≤ δ := by
      unfold logarithmicTailTolerance
      apply Real.rpow_le_rpow_of_exponent_le hlog
      linarith
    exact hraw.trans (mul_le_mul_of_nonneg_left htol (by norm_num))
  have hbad : (full ∩ (residual ∩ regularity))ᶜ ⊆
      fullᶜ ∪ (residualᶜ ∪ regularityᶜ) := by
    intro sample hs
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    exact hs ⟨hnot.1, hnot.2.1, hnot.2.2⟩
  change μ.real (full ∩ (residual ∩ regularity))ᶜ ≤
    (100 * (D + 20) + 15) * δ
  calc
    μ.real (full ∩ (residual ∩ regularity))ᶜ ≤
        μ.real (fullᶜ ∪ (residualᶜ ∪ regularityᶜ)) :=
      measureReal_mono hbad (measure_ne_top _ _)
    _ ≤
        μ.real fullᶜ + μ.real (residualᶜ ∪ regularityᶜ) :=
      measureReal_union_le _ _
    _ ≤ μ.real fullᶜ + (μ.real residualᶜ + μ.real regularityᶜ) :=
      calc
        _ = μ.real (residualᶜ ∪ regularityᶜ) + μ.real fullᶜ := by ring
        _ ≤ (μ.real residualᶜ + μ.real regularityᶜ) + μ.real fullᶜ :=
          add_le_add_left (measureReal_union_le _ _) (μ.real fullᶜ)
        _ = _ := by ring
    _ ≤ δ + (100 * (D + 20) * δ + 14 * δ) :=
      add_le_add hfullTail (add_le_add hresidualTail hregularityTail)
    _ = (100 * (D + 20) + 15) * δ := by ring

/-- On the explicit high-probability event, the literal first post-entry
iterate obeys the already-proved paper-cap displacement estimate.  The
first-field scalar envelope is supplied by the manuscript schedule; this
theorem adds no new analytic event or Jacobian premise. -/
theorem eventually_initializationFirstKickPaperGoodEvent_moves_firstPostEntryPoint
    {R D lam : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (etaInfinity : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let Λ := (Real.log (n : ℝ)) ^ lam
      let E := initializationFirstKickPaperGoodEvent R D n
      ∀ sample : InitializationCoordinate n r → ℝ, sample ∈ E →
        trainableEuclideanDistance (decodeInitialization sample).2
          (initializedFirstPostEntryPoint target
            (etaKick n r Λ) etaInfinity sample) ≤
          (4 * (100 * (D + 24)) * (100 * (D + 20))) *
            Real.sqrt r * Λ / Real.sqrt (n : ℝ) *
              (1 + Real.log (n : ℝ)) *
                Real.sqrt (Real.log (Real.log (n : ℝ))) := by
  have hlogT : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogT : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogT
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_ge_atTop 1)
  have hwidth := eventually_logarithmicHiddenRank_succ_le_width R
  have hfieldEnvelope := eventually_initializedGaussianFieldThresholds_le_paperEnvelope
    R D hR hD
  have hresidual := eventually_initializationPaperInitialResidualLemma
    (R := R) hD target htarget
  have hHtwo := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D) hD.le
  filter_upwards [eventually_ge_atTop 40, hrank, hwidth,
    hlogT.eventually (eventually_ge_atTop 1),
    hloglogT.eventually (eventually_ge_atTop 1), hfieldEnvelope, hresidual, hHtwo]
      with n hn hrank hwidth hlog hloglog hfieldEnvelope hresidual hHtwo
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let Λ := (Real.log (n : ℝ)) ^ lam
  let B := fullEntryGaussianTrainableThreshold n r δ
  let A := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let H := fullEntryGaussianTrainableThreshold n r δ
  have hn2 : 2 ≤ n := by omega
  have hrankPos : 0 < r := by dsimp [r]; omega
  have hrankLe : r ≤ n := by dsimp only [r]; omega
  have hlogPos : 0 < Real.log (n : ℝ) := by linarith
  have hloglogPos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hExpansion : 0 ≤ Λ := by
    dsimp only [Λ]
    exact le_of_lt (Real.rpow_pos_of_pos hlogPos lam)
  have hHtwo' : H ≤ 2 := by
    simpa only [r, δ, H] using hHtwo
  have hfieldEnvelope' :
      postKickFirstFieldGaussianGridThreshold n (D + 4) + 1 / (n : ℝ) ≤
        100 * (D + 24) * Real.log (n : ℝ) /
          Real.sqrt (Real.log (Real.log (n : ℝ))) := by
    have hbase :
        postKickFirstFieldGaussianGridThreshold n (D + 4) + 1 / (n : ℝ) ≤
          100 * (D + 20) * Real.log (n : ℝ) /
            Real.sqrt (Real.log (Real.log (n : ℝ))) := by
      simpa only [r] using hfieldEnvelope.1
    have hcoef : 100 * (D + 20) ≤ 100 * (D + 24) := by nlinarith
    calc
      _ ≤ 100 * (D + 20) *
          (Real.log (n : ℝ) /
            Real.sqrt (Real.log (Real.log (n : ℝ)))) := by
        simpa only [div_eq_mul_inv, mul_assoc] using hbase
      _ ≤ 100 * (D + 24) *
          (Real.log (n : ℝ) /
            Real.sqrt (Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = 100 * (D + 24) * Real.log (n : ℝ) /
          Real.sqrt (Real.log (Real.log (n : ℝ))) := by ring
  have hresidualCap : ∀ sample,
      sample ∈ initializationPaperInitialResidualGoodEvent R D n →
        ‖residualL2 (decodeInitialization sample).1 (decodeInitialization sample).2
          target.continuous_eval‖ ≤
            100 * (D + 20) *
              Real.sqrt (Real.log (Real.log (n : ℝ))) := by
    intro sample hs
    have h := hresidual.2 sample hs
    simpa only [r, δ] using h.2.2
  have hH : 0 ≤ H := by dsimp [H]; exact Real.sqrt_nonneg _
  dsimp only
  intro sample hsample
  have hsample' : sample ∈
      (fullEntryEvent n r B A W H ∩
        (initializationPaperInitialResidualGoodEvent R D n ∩
          initializationPostKickRegularityBallScheduledGoodEvent R (D + 4) n)) := by
    simpa only [initializationFirstKickPaperGoodEvent, r, δ, B, A, W, H] using hsample
  exact initializedFirstKick_trainableDistance_le_of_paperCaps
    (R := R) (D := D) (n := n) hD hn2 hrankPos hrankLe sample target Λ etaInfinity
    B A W H hExpansion hH hHtwo'
    hsample'.1 hsample'.2.2
    (hresidualCap sample hsample'.2.1)
    hlog hloglog hfieldEnvelope'

/-- Combined probability-and-motion statement for the manuscript-selected
first-kick schedule `Λ=(log n)^lam`. -/
theorem eventually_initializationFirstKickPaperGoodEvent_highProbability_displacement
    {R D lam : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (etaInfinity : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      let Λ := (Real.log (n : ℝ)) ^ lam
      let E := initializationFirstKickPaperGoodEvent R D n
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real Eᶜ ≤
          (100 * (D + 20) + 15) * δ ∧
      ∀ sample : InitializationCoordinate n r → ℝ, sample ∈ E →
        trainableEuclideanDistance (decodeInitialization sample).2
          (initializedFirstPostEntryPoint target
            (etaKick n r Λ) etaInfinity sample) ≤
          (4 * (100 * (D + 24)) * (100 * (D + 20))) *
            Real.sqrt r * Λ / Real.sqrt (n : ℝ) *
              (1 + Real.log (n : ℝ)) *
                Real.sqrt (Real.log (Real.log (n : ℝ))) := by
  have htail := eventually_initializationFirstKickPaperGoodEvent_compl_le
    hR hD target htarget
  have hmove := eventually_initializationFirstKickPaperGoodEvent_moves_firstPostEntryPoint
    (lam := lam) hR hD target htarget etaInfinity
  filter_upwards [htail, hmove] with n htail hmove
  exact ⟨htail, hmove⟩

end

end MMNNTrain
