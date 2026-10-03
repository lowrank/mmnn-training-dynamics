import MMNNTrain.Initialization.Fields.Score.InitializationInitialCurveEnvelopeTailBridge
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickExactKickH10DerivativeBridge
import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickMixedNetDiagonalSchedule
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialCauchyHiddenGoodEventFailure
import MMNNTrain.Paper.ExactKickPointScoreScheduledClosure
import MMNNTrain.Model.Operators.PositiveRidgeLowFilterWidthOrder
import MMNNTrain.Initialization.EntryKick.Schedules.InitializationPostKickFullActualLowFilterEntryBudget
import MMNNTrain.Dynamics.Schedules.ExponentLedger
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickCombinedFieldGoodEvent
import MMNNTrain.Initialization.Trajectory.InitializationSelectedTA1ScheduledCapture

/-!
## Mathematical correspondence

Role: Actual-initialization event and probability assembly.
Mathematical content: Assembles the actual first-kick derivative shell, empirical ridge and
entry-loss estimates, and selected capture probability.
Lean entry: `eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate`.
Manuscript references (secondary): `lem: readable shell renewal`, `prop: entry package`, `thm:
scalar capture`, `thm: main`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# The scheduled exact-kick tail implies the physical derivative shell

Intersect the initialized analytic-curve envelope with the exact-kick
`H^10` event. The latter controls the entire order-two-through-eight
post-minus-pre derivative in Euclidean norm, so the literal post-kick curve
inherits the corresponding physical derivative shell by one triangle
inequality.
-/

namespace MMNNTrain

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The common initialized-envelope and exact-kick event for the physical
post-first-kick derivative shell. -/
def initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
    {n r N : ℕ} (target : RealTrigPolynomial) (nodeBound energyBound anchorBound : ℝ)
    (threshold K : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  initializationInitialCurveEnvelopeGoodEvent n r N nodeBound energyBound anchorBound ∩
    (exactKickPointH10ScheduledChordFailureEvent n r threshold K target)ᶜ

/-- The scheduled point-score `H^10` event controls the literal order-two
physical kick correction.  This inclusion turns its already-charged failure
event into the correction event consumed by the refined-shell ledger. -/
theorem measureReal_postFirstKickPhysicalSecondDerivativeCorrectionTailEvent_le_of_exactKickH10
    {n r : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold K : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ)) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1) (expansion : ℝ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
          n r target expansion
            (3 * |expansion| * (Real.log (n : ℝ)) ^ K)) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (exactKickPointH10ScheduledChordFailureEvent n r threshold K target) := by
  have hsubset :
      initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
        n r target expansion (3 * |expansion| * (Real.log (n : ℝ)) ^ K) ⊆
      exactKickPointH10ScheduledChordFailureEvent n r threshold K target := by
    intro z hz
    by_contra hgood
    obtain ⟨i, x, hx, hlarge⟩ := hz
    have hcorrection :=
      (exactKickPointH10Event_controls_physical_derivative_corrections
        hn hr threshold K hthreshold hlog target htarget z hgood expansion).1
        ⟨2, by omega⟩ i x hx
    have hbound :
        |initializationPostFirstKickPhysicalSecondDerivativeCorrection
            target expansion z i x| ≤
          3 * |expansion| * (Real.log (n : ℝ)) ^ K := by
      simpa [initializationPostFirstKickPhysicalSecondDerivativeCorrection,
        initializationInitialPhysicalHiddenSecondDerivative] using hcorrection
    exact (not_lt_of_ge hbound) hlarge
  exact measureReal_mono hsubset (measure_ne_top _ _)

/-- Replace the old full-entry second-derivative charge by the sharper
scheduled exact-kick `H^10` charge.  The mesh term is unchanged; the nonlinear
correction now costs the explicit inverse-log tail from the exact-kick
schedule, at the manuscript scale `3 * |expansion| * (log n)^K`. -/
theorem eventually_measureReal_refinedSecondDerivativeGoodEvent_compl_le_exactKickH10Schedule
    (target : RealTrigPolynomial) (expansion : ℝ)
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let r := logarithmicHiddenRank R n
      let δ := logarithmicTailTolerance n D
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold n r 1 2 δ
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
      let kickBound := 3 * |expansion| * (Real.log (n : ℝ)) ^ K
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      μ.real (initializationPostFirstKickRefinedSecondDerivativeGoodEvent
        n r n target expansion nodeBound energyBound kickBound)ᶜ ≤
        ((100 * (D + 20) + 2) * δ + 2 * ((n : ℝ) ^ D)⁻¹) := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have htail := eventually_measureReal_exactKickPointH10ScheduledChordFailureEvent_le
    hR hD hK target htarget
  have hrank := (tendsto_logarithmicHiddenRank_atTop hRpos).eventually
    (Filter.eventually_ge_atTop 25)
  have hδsmall := eventually_logarithmicTailTolerance_lt hD zero_lt_one
  have hthreshold := eventually_projectedRowNet_threshold_le_half_div_power_failure
    R D hRpos hD
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, 1 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 1)
  filter_upwards [htail, hrank, hδsmall, hthreshold, hlog,
    Filter.eventually_gt_atTop (1 : ℕ)] with n htail hrank hδsmall hthreshold hlog hn
  dsimp only at htail ⊢
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold n r 1 2 δ
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
  let kickBound := 3 * |expansion| * (Real.log (n : ℝ)) ^ K
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
    ((n : ℝ) ^ (-D))
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hnpos
  have hrank25 : 25 ≤ r := by simpa [r] using hrank
  have hrank' : 1 ≤ r := by omega
  have hr0 : r ≠ 0 := by omega
  have hδ : 0 < δ := by
    dsimp [δ]
    exact logarithmicTailTolerance_pos hn D
  have hnodeδlt : δ < 4 * ((n + 1 : ℕ) : ℝ) * (r : ℝ) *
      (({2} : Finset ℕ).card : ℝ) := by
    have hrReal : 1 ≤ (r : ℝ) := by exact_mod_cast hrank'
    have hnReal : 1 ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos n
    have hδsmall' : δ < 1 := by simpa only [δ] using hδsmall
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    nlinarith
  have hrowδle : δ ≤ 4 * (r : ℝ) * (n : ℝ) := by
    have hrReal : 1 ≤ (r : ℝ) := by exact_mod_cast hrank'
    have hnReal : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_of_lt hnpos)
    have hδsmall' : δ < 1 := by simpa only [δ] using hδsmall
    nlinarith
  have hnodeBound : 0 < nodeBound := by
    dsimp only [nodeBound]
    exact initializationUnitIntervalMeshEnergy_nodeThreshold_pos
      n r 1 2 hr0 (by norm_num) hδ
      (by simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using hnodeδlt)
  have henergyBound : 0 ≤ energyBound := by
    dsimp only [energyBound]
    exact initializationUnitIntervalMeshEnergy_rowThreshold_nonneg
      n r hn0 hr0 hδ hrowδle
  have hthreshold' : threshold ≤ (n : ℝ) / (2 * (r : ℝ)) := by
    simpa [r, threshold] using hthreshold
  have hmeshENN :=
    initialization_unitIntervalMesh_energyMeshBadEvent_measure_le_failureBudget
    n r n {2} hnpos
    (by intro m hm; simp only [Finset.mem_singleton] at hm; omega)
    hn0 hnodeBound henergyBound
  have hbudgetTop : initializationUnitIntervalMeshEnergyFailureBudget
      n r n {2} nodeBound energyBound ≠ ∞ := by
    unfold initializationUnitIntervalMeshEnergyFailureBudget
    apply ENNReal.add_ne_top.mpr
    constructor
    · apply ENNReal.mul_ne_top
      · exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
      · apply ENNReal.sum_ne_top.mpr
        intro m _
        exact ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top
  have hmeshReal : μ.real
      (initializationSourceGridEnergyMeshBadEvent
        n r (unitIntervalMesh n) {2} nodeBound energyBound) ≤
      (initializationUnitIntervalMeshEnergyFailureBudget
        n r n {2} nodeBound energyBound).toReal := by
    rw [Measure.real]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hbudgetTop).mpr hmeshENN
  have hledger := initializationUnitIntervalMeshEnergy_realLedger_le_failureBudget
    n r n 2 {2} hn0 hr0 (by simp) hδ (le_of_lt hnodeδlt)
    (by intro m hm; simp only [Finset.mem_singleton] at hm; omega)
  have hmeshCharge :
      (initializationUnitIntervalMeshEnergyFailureBudget
        n r n {2} nodeBound energyBound).toReal ≤ δ := by
    rw [initializationUnitIntervalMeshEnergyFailureBudget_toReal]
    simpa only [nodeBound, energyBound, Finset.card_singleton] using hledger
  have hmeshFailure := hmeshReal.trans hmeshCharge
  have hcorrection : μ.real
      (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
        n r target expansion kickBound) ≤
        100 * (D + 20) * δ + 2 * ((n : ℝ) ^ D)⁻¹ + δ := by
    have htransfer :=
      measureReal_postFirstKickPhysicalSecondDerivativeCorrectionTailEvent_le_of_exactKickH10
        hnpos hrank25 threshold K
        hthreshold' hlog target htarget expansion
    have htail' : μ.real
        (exactKickPointH10ScheduledChordFailureEvent n r threshold K target) ≤
          100 * (D + 20) * δ + 2 * ((n : ℝ) ^ D)⁻¹ + δ := by
      simpa [μ, r, δ, threshold] using htail
    exact htransfer.trans htail'
  have hcomplement :=
    measureReal_refinedSecondDerivativeGoodEvent_compl_le_of_componentTails
      target expansion nodeBound energyBound kickBound δ
      (100 * (D + 20) * δ + 2 * ((n : ℝ) ^ D)⁻¹ + δ)
      hmeshFailure hcorrection
  calc
    μ.real (initializationPostFirstKickRefinedSecondDerivativeGoodEvent
        n r n target expansion nodeBound energyBound kickBound)ᶜ ≤
      δ + (100 * (D + 20) * δ + 2 * ((n : ℝ) ^ D)⁻¹ + δ) := by
        simpa only [μ, nodeBound, energyBound, kickBound,
          initializationPostFirstKickRefinedSecondDerivativeGoodEvent] using hcomplement
    _ = (100 * (D + 20) + 2) * δ + 2 * ((n : ℝ) ^ D)⁻¹ := by ring

/-- On the common event, each physical post-kick derivative of order two
through eight has the initialized envelope plus the sharp exact-kick scale. -/
theorem norm_initializationPostFirstKickPhysicalHiddenDerivativeVector_le_of_exactKickH10Event
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    (hN : 0 < N) (hτ : 0 ≤ energyBound) (hnode : 0 ≤ nodeBound)
    {z : InitializationCoordinate n r → ℝ}
    (hzInit : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    (hn : 0 < n) (hr : 25 ≤ r) (threshold K : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ)) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1)
    (hzKick : z ∉ exactKickPointH10ScheduledChordFailureEvent n r threshold K target)
    (expansion : ℝ) (m : Fin 7) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z
      (m.1 + 2) x‖ ≤ Real.sqrt (r : ℝ) *
        (nodeBound +
          (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) +
          3 * |expansion| * (Real.log (n : ℝ)) ^ K) := by
  let post := initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z
    (m.1 + 2) x
  let initial := initializationInitialPhysicalHiddenDerivativeVector z (m.1 + 2) x
  have hkick :=
    (exactKickPointH10Event_controls_physical_derivative_corrections
      hn hr threshold K hthreshold hlog target htarget z hzKick expansion).2 m x hx
  have hinitial := initializationInitialCurveEnvelopeGoodEvent_physicalPositiveDerivativeVector_norm_le
    hN hτ hnode hzInit (m.1 + 2) (by omega) (by omega) hx
  have hinitial' : ‖initial‖ ≤ Real.sqrt (r : ℝ) *
      (nodeBound +
        (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N)) := by
    simpa [initial, initializationInitialPhysicalHiddenDerivativeVector] using hinitial
  have hdecomp : post = (post - initial) + initial := by
    dsimp [post, initial]
    abel
  calc
    ‖post‖ = ‖(post - initial) + initial‖ := by
      exact congrArg (fun v : EuclideanSpace ℝ (Fin r) => ‖v‖) hdecomp
    _ ≤ ‖post - initial‖ + ‖initial‖ := norm_add_le _ _
    _ ≤ 3 * Real.sqrt (r : ℝ) * |expansion| * (Real.log (n : ℝ)) ^ K +
        Real.sqrt (r : ℝ) *
          (nodeBound +
            (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N)) :=
      add_le_add hkick hinitial'
    _ = Real.sqrt (r : ℝ) *
        (nodeBound +
          (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) +
          3 * |expansion| * (Real.log (n : ℝ)) ^ K) := by ring

/-- Event form of the pointwise physical derivative shell implication. -/
theorem initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_bounds
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    (hN : 0 < N) (hτ : 0 ≤ energyBound) (hnode : 0 ≤ nodeBound)
    (target : RealTrigPolynomial) (expansion threshold K : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
      (N := N) target nodeBound energyBound anchorBound threshold K)
    (hn : 0 < n) (hr : 25 ≤ r)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ)) (htarget : populationNormSq target.eval = 1) :
    ∀ m : Fin 7, ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z
        (m.1 + 2) x‖ ≤ Real.sqrt (r : ℝ) *
          (nodeBound +
            (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) +
            3 * |expansion| * (Real.log (n : ℝ)) ^ K) := by
  intro m x hx
  have hzKick : z ∉ exactKickPointH10ScheduledChordFailureEvent n r threshold K target := by
    simpa only [Set.mem_compl_iff] using hz.2
  exact norm_initializationPostFirstKickPhysicalHiddenDerivativeVector_le_of_exactKickH10Event
    hN hτ hnode hz.1 hn hr threshold K hthreshold hlog target htarget
    hzKick expansion m hx

/-- A physical Euclidean curvature bound gives the sharp tangent Lipschitz
constant directly, without an additional coordinate aggregation factor. -/
theorem norm_postFirstKickTangentVector_sub_le_of_physicalSecondDerivative
    {n r : ℕ} (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) {C : ℝ}
    (hbound : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z 2 t‖ ≤ C)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖initializationPostFirstKickTangentVector target expansion z y -
        initializationPostFirstKickTangentVector target expansion z x‖ ≤ C * |y - x| := by
  let fixed := (decodeInitialization z).1
  let post := simultaneousStep (decodeInitialization z).2
    (populationGradient fixed (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)
  let f (t : ℝ) := WithLp.toLp 2 (fun i : Fin r ↦ deriv (hiddenCoordinate fixed post i) t)
  let f' (t : ℝ) := WithLp.toLp 2
    (fun i : Fin r ↦ deriv (deriv (hiddenCoordinate fixed post i)) t)
  have hsmooth (i : Fin r) : ContDiff ℝ 2 (hiddenCoordinate fixed post i) := by
    unfold hiddenCoordinate innerFeature
    fun_prop
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have hpi : HasDerivAt (fun s i ↦ deriv (hiddenCoordinate fixed post i) s)
        (fun i ↦ deriv (deriv (hiddenCoordinate fixed post i)) t) t :=
      hasDerivAt_pi.mpr (fun i ↦ ((hsmooth i).differentiable_deriv_two t).hasDerivAt)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ ℝ)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t hpi
  have hsecond (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      f' t = initializationPostFirstKickPhysicalHiddenDerivativeVector
        target expansion z 2 t := by
    ext i
    change deriv (deriv (hiddenCoordinate fixed post i)) t = _
    rw [show deriv (deriv (hiddenCoordinate fixed post i)) =
      iteratedDeriv 2 (hiddenCoordinate fixed post i) by
        rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]]
    exact (iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num)) (hsmooth i).contDiffAt ht).symm
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hd t).hasDerivWithinAt)
    (fun t ht ↦ by rw [hsecond t ht]; exact hbound t ht) hx hy
  have heq (t : ℝ) : f t = initializationPostFirstKickTangentVector target expansion z t := by
    ext i
    simp only [f, initializationPostFirstKickTangentVector,
      hiddenCurveCompactifiedDividedDifferenceEuclideanVector_apply,
      hiddenCurveCompactifiedDividedDifference, hiddenCoordinateCompactifiedDividedDifference,
      ite_eq_left, fixed, post]
  simpa only [heq, Real.norm_eq_abs] using h

#print axioms norm_postFirstKickTangentVector_sub_le_of_physicalSecondDerivative

/-- The existing exact-kick event supplies both differential fields of the
refined parametrix shell. Only the separately charged chord bounds remain. -/
theorem refinedPhysicalParametrixShell_of_exactKickPhysicalDerivativeShell
    {n r N : ℕ} {nodeBound energyBound anchorBound : ℝ}
    (hN : 0 < N) (hτ : 0 ≤ energyBound) (hnode : 0 ≤ nodeBound)
    (target : RealTrigPolynomial) (expansion threshold K : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
      (N := N) target nodeBound energyBound anchorBound threshold K)
    (hn : 0 < n) (hr : 25 ≤ r)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ)) (htarget : populationNormSq target.eval = 1)
    {lower upper : ℝ}
    (hlower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hupper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper) :
    let C := Real.sqrt (r : ℝ) * (nodeBound +
      (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) +
      3 * |expansion| * (Real.log (n : ℝ)) ^ K)
    target.initializationPostFirstKickRefinedPhysicalParametrixShell
      expansion z lower upper C C := by
  dsimp only
  apply target.initializationPostFirstKickRefinedPhysicalParametrixShell_of_tangentLipschitz
    expansion (by positivity) hlower hupper
  intro x hx y hy
  apply norm_postFirstKickTangentVector_sub_le_of_physicalSecondDerivative
    target expansion z _ hx hy
  intro t ht
  exact initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_bounds
    hN hτ hnode target expansion threshold K hz hn hr hthreshold hlog htarget
    ⟨0, by omega⟩ t ht

#print axioms refinedPhysicalParametrixShell_of_exactKickPhysicalDerivativeShell

/-- The initialized curve envelope and scheduled exact-kick tail have the
explicit additive failure charge inherited from their two source schedules. -/
theorem eventually_measureReal_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_lower
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let N := n ^ 2
      let δ := initializationInitialCurveEnvelopeFailureAllocation n D
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
        initializationInitialCurveEnvelopeMeshOrders.card 11 δ
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
      let anchorBound := initializationHiddenZeroTaylorThreshold r δ
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-D))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      1 - ((100 * (D + 20) + 2) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹) ≤
        μ.real (initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
            (N := N) target nodeBound energyBound anchorBound threshold K) := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hInit := eventually_initializationInitialCurveEnvelopeGoodEvent_logPower hRpos hD
  have hKick := eventually_measureReal_exactKickPointH10ScheduledChordFailureEvent_le
    hR hD hK target htarget
  filter_upwards [hInit, hKick] with n hInit hKick
  let r := logarithmicHiddenRank R n
  let N := n ^ 2
  let δ := initializationInitialCurveEnvelopeFailureAllocation n D
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
    initializationInitialCurveEnvelopeMeshOrders.card 11 δ
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
  let anchorBound := initializationHiddenZeroTaylorThreshold r δ
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
    ((n : ℝ) ^ (-D))
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hgood : 1 - logarithmicTailTolerance n D ≤
      μ.real (initializationInitialCurveEnvelopeGoodEvent n r N nodeBound energyBound
        anchorBound) := by
    simpa [r, N, δ, nodeBound, energyBound, anchorBound, μ] using hInit.1
  have htail : μ.real (exactKickPointH10ScheduledChordFailureEvent n r threshold K target) ≤
      100 * (D + 20) * logarithmicTailTolerance n D + 2 * ((n : ℝ) ^ D)⁻¹ +
        logarithmicTailTolerance n D := by
    simpa [r, threshold, μ] using hKick
  have hjoint := measureReal_inter_compl_lower_of_measure_le μ
    (initializationInitialCurveEnvelopeGoodEvent n r N nodeBound energyBound anchorBound)
    (exactKickPointH10ScheduledChordFailureEvent n r threshold K target) hgood htail
  have hcombined :
      1 - ((100 * (D + 20) + 2) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹) ≤
        μ.real (initializationInitialCurveEnvelopeGoodEvent n r N nodeBound energyBound
          anchorBound ∩
          (exactKickPointH10ScheduledChordFailureEvent n r threshold K target)ᶜ) := by
    nlinarith [hjoint]
  simpa [initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent,
    r, N, δ, nodeBound, energyBound, anchorBound, threshold, μ] using hcombined

/-- The width-polynomial residue is dominated by the inverse-log tolerance,
so the common physical-shell event has a single explicit logarithmic charge. -/
theorem eventually_measureReal_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_lower_logTail
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let N := n ^ 2
      let δ := initializationInitialCurveEnvelopeFailureAllocation n D
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
        initializationInitialCurveEnvelopeMeshOrders.card 11 δ
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
      let anchorBound := initializationHiddenZeroTaylorThreshold r δ
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-D))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      let good := initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
        (n := n) (r := r) (N := N) target nodeBound energyBound anchorBound threshold K
      1 - (100 * (D + 20) + 4) * logarithmicTailTolerance n D ≤ μ.real good := by
  have hbase :=
    eventually_measureReal_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_lower
      hR hD hK target htarget
  have hlog :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 1)
  filter_upwards [hbase, hlog, eventually_gt_atTop 1] with n hbase hlog hn
  let r := logarithmicHiddenRank R n
  let N := n ^ 2
  let δ := initializationInitialCurveEnvelopeFailureAllocation n D
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
    initializationInitialCurveEnvelopeMeshOrders.card 11 δ
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
  let anchorBound := initializationHiddenZeroTaylorThreshold r δ
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
    ((n : ℝ) ^ (-D))
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
    (n := n) (r := r) (N := N) target nodeBound energyBound anchorBound threshold K
  have hprob :
      1 - ((100 * (D + 20) + 2) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹) ≤ μ.real good := by
    simpa [good, r, N, δ, nodeBound, energyBound, anchorBound, threshold, μ] using hbase
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hLpos : 0 < Real.log (n : ℝ) := lt_trans (by norm_num) hlog
  have hLleN : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hnReal.le
  have hpoly : (n : ℝ) ^ (-D : ℝ) ≤ logarithmicTailTolerance n D := by
    have h := Real.rpow_le_rpow_of_nonpos hLpos hLleN (by linarith : -D ≤ 0)
    simpa [logarithmicTailTolerance] using h
  have hpolyInv : ((n : ℝ) ^ D)⁻¹ ≤ logarithmicTailTolerance n D := by
    rw [← Real.rpow_neg hnReal.le]
    exact hpoly
  have htolNonneg : 0 ≤ logarithmicTailTolerance n D := by
    unfold logarithmicTailTolerance
    exact Real.rpow_nonneg hLpos.le _
  have hcharge :
      ((100 * (D + 20) + 2) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹) ≤
          (100 * (D + 20) + 4) * logarithmicTailTolerance n D := by
    calc
      _ ≤ (100 * (D + 20) + 2) * logarithmicTailTolerance n D +
          2 * logarithmicTailTolerance n D :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpolyInv (by norm_num))
      _ = (100 * (D + 20) + 4) * logarithmicTailTolerance n D := by ring
  have hcompare :
      1 - (100 * (D + 20) + 4) * logarithmicTailTolerance n D ≤
        1 - ((100 * (D + 20) + 2) * logarithmicTailTolerance n D +
          2 * ((n : ℝ) ^ D)⁻¹) := by linarith
  have hresult := hcompare.trans hprob
  simpa [good, r, N, δ, nodeBound, energyBound, anchorBound, threshold, μ] using hresult

/-- The scheduled physical-shell event has probability at least one half
eventually, so its derivative bounds hold on a nonempty common event. -/
theorem eventually_measureReal_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_gt_half
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let N := n ^ 2
      let δ := initializationInitialCurveEnvelopeFailureAllocation n D
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
        initializationInitialCurveEnvelopeMeshOrders.card 11 δ
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
      let anchorBound := initializationHiddenZeroTaylorThreshold r δ
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-D))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      let good := initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
        (n := n) (r := r) (N := N) target nodeBound energyBound anchorBound threshold K
      (1 / 2 : ℝ) < μ.real good := by
  have hCpos : 0 < 100 * (D + 20) + 4 := by positivity
  have hsmall := eventually_logarithmicTailTolerance_lt hD
    (show 0 < 1 / (2 * (100 * (D + 20) + 4)) by positivity)
  have hbase := eventually_measureReal_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_lower_logTail
    hR hD hK target htarget
  filter_upwards [hsmall, hbase] with n hsmall hbase
  let r := logarithmicHiddenRank R n
  let N := n ^ 2
  let δ := initializationInitialCurveEnvelopeFailureAllocation n D
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
    initializationInitialCurveEnvelopeMeshOrders.card 11 δ
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
  let anchorBound := initializationHiddenZeroTaylorThreshold r δ
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
    ((n : ℝ) ^ (-D))
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
    (n := n) (r := r) (N := N) target nodeBound energyBound anchorBound threshold K
  have hbound :
      1 - (100 * (D + 20) + 4) * logarithmicTailTolerance n D ≤ μ.real good := by
    simpa [good, r, N, δ, nodeBound, energyBound, anchorBound, threshold, μ] using hbase
  have hcharge : (100 * (D + 20) + 4) * logarithmicTailTolerance n D < 1 / 2 := by
    calc
      _ < (100 * (D + 20) + 4) *
          (1 / (2 * (100 * (D + 20) + 4))) :=
        mul_lt_mul_of_pos_left hsmall hCpos
      _ = 1 / 2 := by field_simp [ne_of_gt hCpos]
  have hpositive : (1 / 2 : ℝ) <
      1 - (100 * (D + 20) + 4) * logarithmicTailTolerance n D := by linarith
  exact hpositive.trans_le hbound

/-- Keep the initialized derivative envelope divided by the actual kick
scale, instead of charging an extra logarithmic power to both contributions. -/
theorem eventually_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_normalizedEnvelope
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let N := n ^ 2
      let δ := initializationInitialCurveEnvelopeFailureAllocation n D
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
        initializationInitialCurveEnvelopeMeshOrders.card 11 δ
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
      let anchorBound := initializationHiddenZeroTaylorThreshold r δ
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-D))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      let good := initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
        (n := n) (r := r) (N := N) target nodeBound energyBound anchorBound threshold K
      1 - ((100 * (D + 20) + 2) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹) ≤ μ.real good ∧
      ∀ z ∈ good, ∀ m : Fin 7, ∀ x ∈ Icc (-1 : ℝ) 1,
        ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target
          ((Real.log (n : ℝ)) ^ lambda) z (m.1 + 2) x‖ /
            (Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda) ≤
          (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4) / (Real.log (n : ℝ)) ^ lambda +
            3 * (Real.log (n : ℝ)) ^ K := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hprob := eventually_measureReal_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_lower
    hR hD hK target htarget
  have hinit := eventually_initializationInitialCurveEnvelopeGoodEvent_logPower hRpos hD
  have hlog4 : ∀ᶠ n : ℕ in atTop, 4 ≤ Real.log (n : ℝ) := by
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4)
  have hthresholdEvent := eventually_projectedRowNet_threshold_le_half_div_power_failure
    R D hRpos hD
  have hrank : ∀ᶠ n : ℕ in atTop, 25 ≤ logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 25)
  filter_upwards [hprob, hinit, hlog4, hrank, hthresholdEvent,
    eventually_gt_atTop 1] with n hprob hinit hlog4 hrank hthresholdEvent hn
  let r := logarithmicHiddenRank R n
  let N := n ^ 2
  let δ := initializationInitialCurveEnvelopeFailureAllocation n D
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
    initializationInitialCurveEnvelopeMeshOrders.card 11 δ
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
  let anchorBound := initializationHiddenZeroTaylorThreshold r δ
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
    ((n : ℝ) ^ (-D))
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let good := initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
    (n := n) (r := r) (N := N) target nodeBound energyBound anchorBound threshold K
  let L := Real.log (n : ℝ)
  let expansion := L ^ lambda
  have hprob' :
      1 - ((100 * (D + 20) + 2) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹) ≤ μ.real good := by
    simpa [good, r, N, δ, nodeBound, energyBound, anchorBound, threshold, μ] using hprob
  have hL : 4 ≤ L := by simpa [L] using hlog4
  have hLpos : 0 < L := by linarith
  have hr : 25 ≤ r := by simpa [r] using hrank
  have hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)) := by
    simpa [r, threshold] using hthresholdEvent
  have hsqrtR : 0 < Real.sqrt (r : ℝ) := by
    apply Real.sqrt_pos.2
    exact_mod_cast (show 0 < r by omega)
  have hexpansionPos : 0 < expansion := Real.rpow_pos_of_pos hLpos _
  have hden : 0 < Real.sqrt (r : ℝ) * expansion := mul_pos hsqrtR hexpansionPos
  refine ⟨hprob', ?_⟩
  intro z hz m x hx
  have hH10 : z ∉ exactKickPointH10ScheduledChordFailureEvent n r threshold K target := by
    simpa only [Set.mem_compl_iff] using hz.2
  have hzInit : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound := hz.1
  have hInitBound := hinit.2 z hzInit x hx (m.1 + 2) (by omega)
  have hInitNormalized :
      ‖initializationInitialPhysicalHiddenDerivativeVector z (m.1 + 2) x‖ /
          Real.sqrt (r : ℝ) ≤ L ^ (D / 3 + 3 / 4) := by
    have hSource :
        ‖WithLp.toLp 2 (fun i : Fin r ↦ iteratedDerivWithin (m.1 + 2)
          (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
          (Icc (-1 : ℝ) 1) x)‖ / Real.sqrt (r : ℝ) ≤
            L ^ (D / 3 + 3 / 4) := by
      simpa [r, L] using hInitBound
    have hSourceInitial :
        ‖initializationInitialPhysicalHiddenDerivativeVector z (m.1 + 2) x‖ /
            Real.sqrt (r : ℝ) ≤ L ^ (D / 3 + 3 / 4) := by
      simpa [initializationInitialPhysicalHiddenDerivativeVector] using hSource
    exact hSourceInitial
  have hInitialNorm :
      ‖initializationInitialPhysicalHiddenDerivativeVector z (m.1 + 2) x‖ ≤
        Real.sqrt (r : ℝ) * L ^ (D / 3 + 3 / 4) :=
  calc
    ‖initializationInitialPhysicalHiddenDerivativeVector z (m.1 + 2) x‖ ≤
        L ^ (D / 3 + 3 / 4) * Real.sqrt (r : ℝ) :=
      (div_le_iff₀ hsqrtR).mp hInitNormalized
    _ = Real.sqrt (r : ℝ) * L ^ (D / 3 + 3 / 4) := by ring
  have hKickRaw := (exactKickPointH10Event_controls_physical_derivative_corrections
    (Nat.zero_lt_of_lt hn) hr threshold K hthreshold (by linarith [hLpos])
    target htarget z hH10 expansion).2 m x hx
  have hKick : ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target
      expansion z (m.1 + 2) x -
        initializationInitialPhysicalHiddenDerivativeVector z (m.1 + 2) x‖ ≤
      3 * Real.sqrt (r : ℝ) * expansion * L ^ K := by
    simpa [abs_of_nonneg hexpansionPos.le] using hKickRaw
  let hPost := initializationPostFirstKickPhysicalHiddenDerivativeVector target
    expansion z (m.1 + 2) x
  let initial := initializationInitialPhysicalHiddenDerivativeVector z (m.1 + 2) x
  have hKick' : ‖hPost - initial‖ ≤
      3 * Real.sqrt (r : ℝ) * expansion * L ^ K := by
    simpa [hPost, initial] using hKick
  have hdecomp : hPost = (hPost - initial) + initial := by
    dsimp [hPost, initial]
    abel
  have hPostNorm : ‖hPost‖ ≤ 3 * Real.sqrt (r : ℝ) * expansion * L ^ K +
      Real.sqrt (r : ℝ) * L ^ (D / 3 + 3 / 4) := by
    calc
      ‖hPost‖ = ‖(hPost - initial) + initial‖ := congrArg
        (fun v : EuclideanSpace ℝ (Fin r) ↦ ‖v‖) hdecomp
      _ ≤ ‖hPost - initial‖ + ‖initial‖ := norm_add_le _ _
      _ ≤ 3 * Real.sqrt (r : ℝ) * expansion * L ^ K +
          Real.sqrt (r : ℝ) * L ^ (D / 3 + 3 / 4) := add_le_add hKick' hInitialNorm
  have hnormalized : ‖hPost‖ / (Real.sqrt (r : ℝ) * expansion) ≤
      L ^ (D / 3 + 3 / 4) / expansion + 3 * L ^ K := by
    apply (div_le_iff₀ hden).2
    calc
      ‖hPost‖ ≤ 3 * Real.sqrt (r : ℝ) * expansion * L ^ K +
          Real.sqrt (r : ℝ) * L ^ (D / 3 + 3 / 4) := hPostNorm
      _ = (L ^ (D / 3 + 3 / 4) / expansion + 3 * L ^ K) *
          (Real.sqrt (r : ℝ) * expansion) := by
        field_simp
        ring
  simpa [hPost, expansion, L] using hnormalized

/-- With a logarithmic expansion scale, the common event gives the manuscript's
uniform normalized derivative shell through order eight. -/
theorem eventually_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_logPower
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (hlambda : 0 ≤ lambda) (hinitPower : D / 3 + 3 / 4 ≤ K)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let N := n ^ 2
      let δ := initializationInitialCurveEnvelopeFailureAllocation n D
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
        initializationInitialCurveEnvelopeMeshOrders.card 11 δ
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
      let anchorBound := initializationHiddenZeroTaylorThreshold r δ
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-D))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      let good := initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
        (n := n) (r := r) (N := N) target nodeBound energyBound anchorBound threshold K
      1 - ((100 * (D + 20) + 2) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹) ≤ μ.real good ∧
      ∀ z ∈ good, ∀ m : Fin 7, ∀ x ∈ Icc (-1 : ℝ) 1,
        ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target
          ((Real.log (n : ℝ)) ^ lambda) z (m.1 + 2) x‖ /
            (Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda) ≤
          (Real.log (n : ℝ)) ^ (K + 1) := by
  have hbase :=
    eventually_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_normalizedEnvelope
      hR hD hK target htarget (lambda := lambda)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (4 : ℝ))
  filter_upwards [hbase, hlog] with n hn hell
  change 4 ≤ Real.log (n : ℝ) at hell
  have hellone : 1 ≤ Real.log (n : ℝ) := by linarith
  have hellpos : 0 < Real.log (n : ℝ) := by linarith
  have hexp : 1 ≤ (Real.log (n : ℝ)) ^ lambda := Real.one_le_rpow hellone hlambda
  have hinit : (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4) / (Real.log (n : ℝ)) ^ lambda ≤
      (Real.log (n : ℝ)) ^ K := by
    apply (div_le_iff₀ (by positivity : 0 < (Real.log (n : ℝ)) ^ lambda)).mpr
    calc
      _ ≤ (Real.log (n : ℝ)) ^ K :=
        Real.rpow_le_rpow_of_exponent_le hellone hinitPower
      _ ≤ (Real.log (n : ℝ)) ^ K * (Real.log (n : ℝ)) ^ lambda := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (by positivity)
  have hfour : 4 * (Real.log (n : ℝ)) ^ K ≤ (Real.log (n : ℝ)) ^ (K + 1) := by
    calc
      _ ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ K :=
        mul_le_mul_of_nonneg_right hell (by positivity)
      _ = (Real.log (n : ℝ)) ^ (1 : ℝ) * (Real.log (n : ℝ)) ^ K := by
        rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hellpos]; congr 1; ring
  dsimp only at hn ⊢
  refine ⟨hn.1, ?_⟩
  intro z hz m x hx
  exact (hn.2 z hz m x hx).trans (by linarith)

/-- The common event supplies exactly the normalized physical-shell
curvature scale, by absorbing initial and kick contributions separately. -/
theorem eventually_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_normalizedShell
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (hdominance : D / 3 + 3 / 4 < lambda + 2 * K)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let N := n ^ 2
      let δ := initializationInitialCurveEnvelopeFailureAllocation n D
      let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
        initializationInitialCurveEnvelopeMeshOrders.card 11 δ
      let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
      let anchorBound := initializationHiddenZeroTaylorThreshold r δ
      let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r
        ((n : ℝ) ^ (-D))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      let good := initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
        (n := n) (r := r) (N := N) target nodeBound energyBound anchorBound threshold K
      1 - ((100 * (D + 20) + 2) * logarithmicTailTolerance n D +
        2 * ((n : ℝ) ^ D)⁻¹) ≤ μ.real good ∧
      ∀ z ∈ good, ∀ m : Fin 7, ∀ x ∈ Icc (-1 : ℝ) 1,
        ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target
          ((Real.log (n : ℝ)) ^ lambda) z (m.1 + 2) x‖ ≤
          3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
            (Real.log (n : ℝ)) ^ (2 * K) := by
  have hbase :=
    eventually_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_normalizedEnvelope
      hR hD hK target htarget (lambda := lambda)
  have hinit := eventually_const_mul_log_rpow_le_log_rpow
    1 (D / 3 + 3 / 4 - lambda) (2 * K) (by linarith)
  have hkick := eventually_const_mul_log_rpow_le_log_rpow 3 K (2 * K) (by linarith)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (0 : ℝ))
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_ge_atTop (1 : ℕ))
  filter_upwards [hbase, hinit, hkick, hlog, hrank] with n hn hi hk hell hr
  change 0 < Real.log (n : ℝ) at hell
  have hscale : 0 < (Real.log (n : ℝ)) ^ lambda := by positivity
  have hsqrt : 0 < Real.sqrt (logarithmicHiddenRank R n : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (show 0 < logarithmicHiddenRank R n by omega)
  have hden : 0 < Real.sqrt (logarithmicHiddenRank R n : ℝ) *
      (Real.log (n : ℝ)) ^ lambda := mul_pos hsqrt hscale
  have hinitBound : (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4) /
      (Real.log (n : ℝ)) ^ lambda ≤ (Real.log (n : ℝ)) ^ (2 * K) := by
    simpa only [one_mul, Real.rpow_sub hell] using hi
  have hscalar : (Real.log (n : ℝ)) ^ (D / 3 + 3 / 4) /
      (Real.log (n : ℝ)) ^ lambda + 3 * (Real.log (n : ℝ)) ^ K ≤
        3 * (Real.log (n : ℝ)) ^ (2 * K) := by
    nlinarith [Real.rpow_nonneg hell.le (2 * K)]
  dsimp only at hn ⊢
  refine ⟨hn.1, ?_⟩
  intro z hz m x hx
  have hnorm := (div_le_iff₀ hden).mp ((hn.2 z hz m x hx).trans hscalar)
  convert hnorm using 1 <;> first | rfl | ring

/-- The actual lower/upper chord and physical derivative events assemble
the literal normalized refined shell with a completely supplied probability
ledger. The scalar exponent hypotheses suffice for all three constituents. -/
theorem eventually_measureReal_normalizedRefinedPhysicalParametrixShell_lower
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K < lambda)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      1 - ((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) ≤
        μ.real {z | target.initializationPostFirstKickRefinedPhysicalParametrixShell
          scale z lower upper upper upper} := by
  have hK : 0 < K := by linarith
  have hlow := eventually_measureReal_actualPostKickChordLower_normalizedShell_compl_le
    (lambda := lambda) hR hD.le hKgap (by linarith) target
  have hupp := eventually_measureReal_actualPostKickChordUpper_normalizedShell_compl_le
    (lambda := lambda) hR hD hK (by linarith) target htarget
  have hphys :=
    eventually_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_normalizedShell
      (lambda := lambda) hR hD hK (by linarith) target htarget
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hlow, hupp, hphys, hlog] with n hl hu hp hell
  change 0 < Real.log (n : ℝ) at hell
  let r := logarithmicHiddenRank R n
  let ell := Real.log (n : ℝ)
  let scale := ell ^ lambda
  let S := ell ^ (2 * K)
  let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
  let upper := 3 * Real.sqrt (r : ℝ) * scale * S
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let N := n ^ 2
  let δ := initializationInitialCurveEnvelopeFailureAllocation n D
  let nodeBound := initializationUnitIntervalMeshEnergyNodeThreshold N r
    initializationInitialCurveEnvelopeMeshOrders.card 11 δ
  let energyBound := initializationUnitIntervalMeshEnergyRowThreshold n r δ
  let anchorBound := initializationHiddenZeroTaylorThreshold r δ
  let threshold := initializationOuterWeightProjectedEnergyNetThreshold n r ((n : ℝ) ^ (-D))
  let good := initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent
    (n := n) (r := r) (N := N) target nodeBound energyBound anchorBound threshold K
  let lowerEvent := initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
    n r target scale lower
  let upperEvent := initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
    n r target scale upper
  have hgood : 1 - ((100 * (D + 20) + 2) * logarithmicTailTolerance n D +
      2 * ((n : ℝ) ^ D)⁻¹) ≤ μ.real good := hp.1
  have hlower : μ.real lowerEventᶜ ≤ 10 * logarithmicTailTolerance n (D + 1) := hl
  have hupper : μ.real upperEventᶜ ≤ 100 * (D + 20) * logarithmicTailTolerance n D +
      2 * ((n : ℝ) ^ D)⁻¹ + 2 * logarithmicTailTolerance n D := hu
  have hfirst := measureReal_inter_compl_lower_of_measure_le μ good lowerEventᶜ hgood hlower
  simp only [compl_compl] at hfirst
  have hsecond := measureReal_inter_compl_lower_of_measure_le μ
    (good ∩ lowerEvent) upperEventᶜ hfirst hupper
  simp only [compl_compl] at hsecond
  have hsubset : (good ∩ lowerEvent) ∩ upperEvent ⊆
      {z | target.initializationPostFirstKickRefinedPhysicalParametrixShell
        scale z lower upper upper upper} := by
    intro z hz
    apply target.initializationPostFirstKickRefinedPhysicalParametrixShell_of_tangentLipschitz
      scale (by dsimp only [upper, scale, S, ell]; positivity) hz.1.2 hz.2
    intro x hx y hy
    apply norm_postFirstKickTangentVector_sub_le_of_physicalSecondDerivative
      target scale z _ hx hy
    intro t ht
    exact hp.2 z hz.1.1 ⟨0, by omega⟩ t ht
  dsimp only
  have hmeasure := hsecond.trans (measureReal_mono hsubset)
  linarith

/-- On the actual normalized shell, both literal basis defects satisfy a
prescribed inverse-log rate with the supplied shell probability unchanged. -/
theorem eventually_normalizedRefinedPhysicalShell_basisDefects_le_logRate
    {R D K lambda rate tolerance : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K + 2 * rate < lambda)
    (hrate : 0 ≤ rate) (htolerance : 0 < tolerance)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      let cutoff := 160 * ell ^ (2 * K - lambda) *
        Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      let good := {z | target.initializationPostFirstKickRefinedPhysicalParametrixShell
        scale z lower upper upper upper}
      ∃ (hr : r ≠ 0) (hlower : 0 < lower) (hupper : 0 ≤ upper)
        (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff),
        (1 - ((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) ≤
          μ.real good) ∧
        ∀ z ∈ good, ∃ hz : target.initializationPostFirstKickRefinedPhysicalParametrixShell
          scale z lower upper upper upper,
          ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
            (a := 1) (b := 0) hr target scale hlower hupper hscale hcutoff hz.1 hz.2.1‖ ≤
            tolerance * ell ^ (-rate) ∧
          ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
            (a := -target.cosine 0) (b := 1) hr target scale hlower hupper hscale hcutoff
              hz.1 hz.2.1‖ ≤ tolerance * ell ^ (-rate) := by
  have hK : 0 ≤ K := by linarith
  have hgap : 10 * K < lambda := by linarith
  have hprob := eventually_measureReal_normalizedRefinedPhysicalParametrixShell_lower
    hR hD hKgap hgap target htarget
  have hgeom := RealTrigPolynomial.eventually_normalizedRadialShell_window_calibration
    hK hgap
  have hzero := RealTrigPolynomial.eventually_radialLocalizedRadius_le_logRate
    target (a := 1) (b := 0) hK hrate hlambda htolerance
  have hcenter := RealTrigPolynomial.eventually_radialLocalizedRadius_le_logRate
    target (a := -target.cosine 0) (b := 1) hK hrate hlambda htolerance
  have hrank := (tendsto_logarithmicHiddenRank_atTop
    (by linarith : 0 < R)).eventually (eventually_ge_atTop (1 : ℕ))
  filter_upwards [hprob, hgeom, hzero, hcenter, hrank] with n hp hg h0 h1 hrank
  let r := logarithmicHiddenRank R n
  have hr : r ≠ 0 := by dsimp only [r]; omega
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr)
  have hell : 0 < Real.log (n : ℝ) := by linarith [hg.1]
  have hscale : 0 < (Real.log (n : ℝ)) ^ lambda := by positivity
  have hS : 0 < (Real.log (n : ℝ)) ^ (2 * K) := by positivity
  have hlower : 0 < (r : ℝ) * ((Real.log (n : ℝ)) ^ lambda) ^ 2 /
      (9 * ((Real.log (n : ℝ)) ^ (2 * K)) ^ 2) := by positivity
  have hupper : 0 ≤ 3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
      (Real.log (n : ℝ)) ^ (2 * K) := by positivity
  have hc := hg.2 r hr
  dsimp only at hc ⊢
  refine ⟨hr, hlower, hupper, hscale, hc.1, hp, ?_⟩
  intro z hz
  refine ⟨hz, ?_, ?_⟩
  · exact (target.norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_radialLocalizedRadius
      (a := 1) (b := 0) hr _ _ hlower hupper hupper hupper hscale
      (by positivity) hc.1 hc.2.1 hc.2.2.1 hz hc.2.2.2).trans (h0 r hr)
  · exact (target.norm_initializationPostFirstKick_affineHardCutoffParametrixDefectL2_le_radialLocalizedRadius
      (a := -target.cosine 0) (b := 1) hr _ _ hlower hupper hupper hupper hscale
      (by positivity) hc.1 hc.2.1 hc.2.2.1 hz hc.2.2.2).trans (h1 r hr)

/-- On the actual normalized shell, both literal affine basis defects satisfy
the safe tolerance eventually. Probability, window geometry and radial radii
are supplied by the existing estimates, not additional event hypotheses. -/
theorem eventually_normalizedRefinedPhysicalShell_safeBasisDefects
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K < lambda)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      let cutoff := 160 * ell ^ (2 * K - lambda) *
        Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      let good := {z | target.initializationPostFirstKickRefinedPhysicalParametrixShell
        scale z lower upper upper upper}
      ∃ (hr : r ≠ 0) (hlower : 0 < lower) (hupper : 0 ≤ upper)
        (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff),
        (1 - ((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) ≤
          μ.real good) ∧
        ∀ z ∈ good, ∃ hz : target.initializationPostFirstKickRefinedPhysicalParametrixShell
          scale z lower upper upper upper,
          ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
            (a := 1) (b := 0) hr target scale hlower hupper hscale hcutoff hz.1 hz.2.1‖ ≤
            target.initializationPostFirstKickSafeDefectBasisTolerance ∧
          ‖initializationPostFirstKickAffineTargetHardCutoffDefectL2
            (a := -target.cosine 0) (b := 1) hr target scale hlower hupper hscale hcutoff
              hz.1 hz.2.1‖ ≤ target.initializationPostFirstKickSafeDefectBasisTolerance := by
  simpa only [neg_zero, Real.rpow_zero, mul_one] using
    eventually_normalizedRefinedPhysicalShell_basisDefects_le_logRate
      (rate := 0) (tolerance := target.initializationPostFirstKickSafeDefectBasisTolerance)
      hR hD hKgap (by simpa using hlambda) (by norm_num)
      target.initializationPostFirstKickSafeDefectBasisTolerance_pos target htarget

/-- The actual shell/net event supplies the literal covariance
reconstruction remainder at the selected inverse-log rate. -/
theorem eventually_normalizedPhysicalShell_analyticNet_safeParametrixLogBudget
    {R D K lambda rate : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K + 2 * rate < lambda)
    (hrate : 0 ≤ rate)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      let cutoff := 160 * ell ^ (2 * K - lambda) *
        Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      let δ := logarithmicTailTolerance n D
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B B W B target scale
      let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
      let epsilon := postKickMixedRenewalHoeffdingAccuracy n
      let net := initializationPostKickAnalyticCurveNetGoodEvent
        n r d L (n ^ 25 - 1) B B W B radius step epsilon
      let shell := {z | target.initializationPostFirstKickRefinedPhysicalParametrixShell
        scale z lower upper upper upper}
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∃ (hr : r ≠ 0) (hlower : 0 < lower) (hupper : 0 ≤ upper)
        (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff),
        (1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
          μ.real (shell ∩ net)) ∧
        ∀ z ∈ shell ∩ net, ∃ hz : target.initializationPostFirstKickRefinedPhysicalParametrixShell
          scale z lower upper upper upper,
          z ∈ net ∧
          RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
              hr target scale hlower hupper hscale hcutoff hz.1 hz.2.1 +
            initializationPostKickAnalyticCurveNetOperatorError
                n r d L (n ^ 25 - 1) B B W B step epsilon target scale *
              RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
                hr target scale hlower hupper hscale hcutoff hz.1 hz.2.1 ≤ (1 / 2 : ℝ) * ell ^ (-rate) := by
  have hK : 0 ≤ K := by linarith
  have hlambda0 : 0 ≤ lambda := by linarith
  have hRpos : 0 < R := by linarith
  have hbasis := eventually_normalizedRefinedPhysicalShell_basisDefects_le_logRate
    (tolerance := target.initializationPostFirstKickSafeDefectBasisTolerance)
    hR hD hKgap hlambda hrate target.initializationPostFirstKickSafeDefectBasisTolerance_pos
      target htarget
  have hnet := eventually_measureReal_analyticCurveNetGoodEvent_renewalSchedule_lower
    target Dnet hRpos hD (fun n ↦ (Real.log (n : ℝ)) ^ lambda)
  have hoperator := eventually_normalizedShell_weightedAnalyticCurveNetOperatorError_le_logRate
    target Dnet (tolerance := 1 / 4) hRpos hD.le hK hlambda0 hrate (by norm_num)
  filter_upwards [hbasis, hnet, hoperator, eventually_ge_atTop 2] with n hb hn ho hn2
  dsimp only at hb hn ho ⊢
  rcases hb with ⟨hr, hlower, hupper, hscale, hcutoff, hp, hb⟩
  let r := logarithmicHiddenRank R n
  let scale := (Real.log (n : ℝ)) ^ lambda
  let S := (Real.log (n : ℝ)) ^ (2 * K)
  let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
  let upper := 3 * Real.sqrt (r : ℝ) * scale * S
  let δ := logarithmicTailTolerance n D
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius n r B B W B target scale
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  let net := initializationPostKickAnalyticCurveNetGoodEvent
    n r d L (n ^ 25 - 1) B B W B radius step epsilon
  let shell : Set (InitializationCoordinate n r → ℝ) :=
    {z | target.initializationPostFirstKickRefinedPhysicalParametrixShell
    scale z lower upper upper upper}
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hB : 0 ≤ B := by dsimp only [B, fullEntryGaussianTrainableThreshold]; positivity
  have hW : 0 ≤ W := by dsimp only [W, fullEntryGaussianOuterThreshold]; positivity
  have hL : 0 < L := analyticCurveNetPolynomialGridParameter_pos (by norm_num) hn2
  have hstep : 0 ≤ step := (postKickMixedAnalyticCurveCanonicalStep_pos
    target hB hB hW hB hL).le
  have hepsilon : 0 ≤ epsilon := by
    dsimp only [epsilon, postKickMixedRenewalHoeffdingAccuracy]; positivity
  have hmeas : MeasurableSet net := by
    exact (measurableSet_fullEntryEvent n r B B W B).inter
      (measurableSet_initializationPostKickFiniteCurveNetEndpointGridBadEvent
        (n := n) (N := n ^ 25 - 1)
        (postKickAnalyticTaylorCoefficientGrid r d L radius step) epsilon).compl
  have hcompl : μ.real netᶜ ≤ δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
    have hsum := probReal_add_probReal_compl (μ := μ) hmeas
    change 1 - (δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))) ≤ μ.real net at hn
    linarith
  have hinter := measureReal_inter_compl_lower_of_measure_le μ shell netᶜ hp hcompl
  simp only [compl_compl] at hinter
  refine ⟨hr, hlower, hupper, hscale, hcutoff, ?_, ?_⟩
  · change 1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
        4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
        (δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤ μ.real (shell ∩ net)
    linarith
  · intro z hz
    rcases hb z hz.1 with ⟨hshell, h0, h1⟩
    refine ⟨hshell, hz.2, ?_⟩
    let w := (Real.log (n : ℝ)) ^ (-rate)
    let s := Real.sqrt target.centeredTargetL2Energy⁻¹
    let t := target.initializationPostFirstKickSafeDefectBasisTolerance
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have ht : t * (1 + s) = 1 / 4 := by
      dsimp only [t, s, RealTrigPolynomial.initializationPostFirstKickSafeDefectBasisTolerance]
      field_simp
    have hdefect : RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
        hr target scale hlower hupper hscale hcutoff hshell.1 hshell.2.1 ≤ w / 4 := by
      unfold RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
      calc
        _ ≤ t * w + s * (t * w) := add_le_add h0 (mul_le_mul_of_nonneg_left h1 hs)
        _ = (t * (1 + s)) * w := by ring
        _ = w / 4 := by rw [ht]; ring
    have herr := initializationPostKickAnalyticCurveNetOperatorError_nonneg
      (n := n) (r := r) (d := d) (L := L) (N := n ^ 25 - 1)
      hB hB hW hB hstep hepsilon target scale
    have hnorm := target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant_le_radius
      hr scale hlower hupper hscale hcutoff hshell.1 hshell.2.1
    have hnorm' : 1 +
        RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
          hr target scale hlower hupper hscale hcutoff hshell.1 hshell.2.1 ≤
        1 + target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius r upper := by
      linarith
    have hop : initializationPostKickAnalyticCurveNetOperatorError
        n r d L (n ^ 25 - 1) B B W B step epsilon target scale *
        RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
          hr target scale hlower hupper hscale hcutoff hshell.1 hshell.2.1 ≤ w / 4 := by
      unfold RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
      apply (mul_le_mul_of_nonneg_left hnorm' herr).trans
      change initializationPostKickAnalyticCurveNetOperatorError
        n r d L (n ^ 25 - 1) B B W B step epsilon target scale *
        (1 + target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius r upper) ≤ w / 4
      convert ho using 1 <;> first | rfl | ring
    change _ ≤ (1 / 2 : ℝ) * w
    linarith

/-- The actual shell and analytic net leave a fixed half-margin in the
literal safe budget on their common event with its supplied probability. -/
theorem eventually_normalizedPhysicalShell_analyticNet_safeParametrixHalfBudget
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K < lambda)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      let cutoff := 160 * ell ^ (2 * K - lambda) *
        Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      let δ := logarithmicTailTolerance n D
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B B W B target scale
      let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
      let epsilon := postKickMixedRenewalHoeffdingAccuracy n
      let net := initializationPostKickAnalyticCurveNetGoodEvent
        n r d L (n ^ 25 - 1) B B W B radius step epsilon
      let shell := {z | target.initializationPostFirstKickRefinedPhysicalParametrixShell
        scale z lower upper upper upper}
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∃ (hr : r ≠ 0) (hlower : 0 < lower) (hupper : 0 ≤ upper)
        (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff),
        (1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
          μ.real (shell ∩ net)) ∧
        ∀ z ∈ shell ∩ net, ∃ hz : target.initializationPostFirstKickRefinedPhysicalParametrixShell
          scale z lower upper upper upper,
          z ∈ net ∧
          RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
              hr target scale hlower hupper hscale hcutoff hz.1 hz.2.1 +
            initializationPostKickAnalyticCurveNetOperatorError
                n r d L (n ^ 25 - 1) B B W B step epsilon target scale *
              RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
                hr target scale hlower hupper hscale hcutoff hz.1 hz.2.1 ≤ 1 / 2 := by
  simpa only [neg_zero, Real.rpow_zero, mul_one] using
    eventually_normalizedPhysicalShell_analyticNet_safeParametrixLogBudget
      (rate := 0) hR hD hKgap (by simpa using hlambda) (by norm_num) target htarget Dnet

/-- The actual normalized shell and the calibrated analytic net supply a
common event with a strict literal safe-parametrix budget. No basis defect,
operator accuracy, shell geometry or event probability is a caller premise. -/
theorem eventually_normalizedPhysicalShell_analyticNet_safeParametrixBudget
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K < lambda)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let ell := Real.log (n : ℝ)
      let scale := ell ^ lambda
      let S := ell ^ (2 * K)
      let lower := (r : ℝ) * scale ^ 2 / (9 * S ^ 2)
      let upper := 3 * Real.sqrt (r : ℝ) * scale * S
      let cutoff := 160 * ell ^ (2 * K - lambda) *
        Real.sqrt ((lambda + 10 * K + 1) * Real.log ell)
      let δ := logarithmicTailTolerance n D
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B B W B target scale
      let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
      let epsilon := postKickMixedRenewalHoeffdingAccuracy n
      let net := initializationPostKickAnalyticCurveNetGoodEvent
        n r d L (n ^ 25 - 1) B B W B radius step epsilon
      let shell := {z | target.initializationPostFirstKickRefinedPhysicalParametrixShell
        scale z lower upper upper upper}
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∃ (hr : r ≠ 0) (hlower : 0 < lower) (hupper : 0 ≤ upper)
        (hscale : 0 < scale) (hcutoff : 0 ≤ cutoff),
        (1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (δ + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
          μ.real (shell ∩ net)) ∧
        ∀ z ∈ shell ∩ net, ∃ hz : target.initializationPostFirstKickRefinedPhysicalParametrixShell
          scale z lower upper upper upper,
          z ∈ net ∧
          RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
              hr target scale hlower hupper hscale hcutoff hz.1 hz.2.1 +
            initializationPostKickAnalyticCurveNetOperatorError
                n r d L (n ^ 25 - 1) B B W B step epsilon target scale *
              RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
                hr target scale hlower hupper hscale hcutoff hz.1 hz.2.1 < 1 := by
  filter_upwards [eventually_normalizedPhysicalShell_analyticNet_safeParametrixHalfBudget
    hR hD hKgap hlambda target htarget Dnet] with n hn
  dsimp only at hn ⊢
  rcases hn with ⟨hr, hlower, hupper, hscale, hcutoff, hp, hb⟩
  refine ⟨hr, hlower, hupper, hscale, hcutoff, hp, ?_⟩
  intro z hz
  rcases hb z hz with ⟨hshell, hnet, hhalf⟩
  exact ⟨hshell, hnet, lt_of_le_of_lt hhalf (by norm_num)⟩

/-- At the selected ridge scale, the safe norm term and shrinking
reconstruction term both fit the target low-filter square rate. -/
theorem eventually_normalizedShell_lowFilterCoefficient_le_logRate
    (target : RealTrigPolynomial) {K lambda rate : ℝ}
    (hK : 0 ≤ K) (hrate : 0 ≤ rate) (hgap : 10 * K + 2 * rate < lambda) :
    ∀ᶠ n : ℕ in atTop,
      let ell := Real.log (n : ℝ)
      let rho := ell ^ (-(2 * lambda + 4 * K + 1))
      1 ≤ ell ∧ ∀ r : ℕ, r ≠ 0 → ∀ B ε : ℝ,
        0 ≤ B → B ≤ 1 +
          target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius r
            (3 * Real.sqrt (r : ℝ) * ell ^ lambda * ell ^ (2 * K)) →
        0 ≤ ε → ε ≤ (1 / 2 : ℝ) * ell ^ (-rate) →
        2 * rho * B * (1 + ε) + 4 * ε ^ 2 ≤ 2 * ell ^ (-2 * rate) := by
  let C : ℝ := 12 / Real.sqrt (6 * Real.pi) *
    (1 + Real.sqrt target.centeredTargetL2Energy⁻¹ *
      (|target.cosine 0| + target.coefficientSum))
  have hC : 0 ≤ C := by
    have hcoeff := target.coefficientSum_nonneg
    dsimp only [C]
    positivity
  have hsmall := eventually_const_mul_log_rpow_le_log_rpow
    (3 * (1 + C)) (lambda + 2 * K) (2 * lambda + 4 * K + 1 - 2 * rate)
    (by linarith)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hsmall, hlog] with n hn hell
  change 1 ≤ Real.log (n : ℝ) at hell
  have hellpos : 0 < Real.log (n : ℝ) := by linarith
  dsimp only
  refine ⟨hell, ?_⟩
  intro r hr B ε hB hBupper hε hεupper
  have hone : 1 ≤ (Real.log (n : ℝ)) ^ (lambda + 2 * K) :=
    Real.one_le_rpow hell (by linarith)
  rw [target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius_normalizedShell hr,
    mul_assoc C, ← Real.rpow_add hellpos] at hBupper
  have hBbound : B ≤ (1 + C) * (Real.log (n : ℝ)) ^ (lambda + 2 * K) := by
    nlinarith
  have hmain : 3 * (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1)) * B ≤
      (Real.log (n : ℝ)) ^ (-2 * rate) := by
    calc
      _ ≤ (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1)) *
          (3 * (1 + C) * (Real.log (n : ℝ)) ^ (lambda + 2 * K)) := by
        nlinarith [mul_le_mul_of_nonneg_left hBbound
          (by positivity : 0 ≤ 3 * (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1)))]
      _ ≤ (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1)) *
          (Real.log (n : ℝ)) ^ (2 * lambda + 4 * K + 1 - 2 * rate) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by rw [← Real.rpow_add hellpos]; congr 1; ring
  have hweight : (Real.log (n : ℝ)) ^ (-rate) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hell (by linarith)
  have hsquare := pow_le_pow_left₀ hε hεupper 2
  have hpowers : ((Real.log (n : ℝ)) ^ (-rate)) ^ 2 =
      (Real.log (n : ℝ)) ^ (-2 * rate) := by
    rw [pow_two, ← Real.rpow_add hellpos]
    congr 1
    ring
  rw [mul_pow, hpowers] at hsquare
  have hhalf : ε ≤ 1 / 2 := by nlinarith
  have hfactor := mul_le_mul_of_nonneg_left hhalf
    (by positivity : 0 ≤ 2 * (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1)) * B)
  nlinarith

#print axioms eventually_normalizedShell_lowFilterCoefficient_le_logRate

/-- The selected all-target resolvent rate on the actual physical-shell/net
event, shared by the rational and smooth entry-filter estimates. -/
theorem eventually_measureReal_normalizedPhysicalShell_actualTargetRidgeQuadratic_lower
    {R D K lambda rate : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K)
    (hlambda : 10 * K + 2 * rate < lambda) (hrate : 0 ≤ rate)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∃ (hn : n ≠ 0) (hrho : 0 < rho),
        1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
        μ.real {z : InitializationCoordinate n r → ℝ |
          ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
            rho * inner ℝ (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent
              target (etaKick n r scale) z rho hrho f) f ≤
              2 * (Real.log (n : ℝ)) ^ (-2 * rate) * ‖f‖ ^ 2} := by
  have hK : 0 ≤ K := by linarith
  have hbudget := eventually_normalizedPhysicalShell_analyticNet_safeParametrixLogBudget
    hR hD hKgap hlambda hrate target htarget Dnet
  have hscalar := eventually_normalizedShell_lowFilterCoefficient_le_logRate target hK hrate hlambda
  filter_upwards [hbudget, hscalar, eventually_ge_atTop 2] with n hn hs hn2
  dsimp only at hn hs ⊢
  rcases hn with ⟨hr, hlower, hupper, hscale, hcutoff, hp, hb⟩
  let r := logarithmicHiddenRank R n
  let scale := (Real.log (n : ℝ)) ^ lambda
  let δ := logarithmicTailTolerance n D
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  have hB : 0 ≤ B := by dsimp only [B, fullEntryGaussianTrainableThreshold]; positivity
  have hW : 0 ≤ W := by dsimp only [W, fullEntryGaussianOuterThreshold]; positivity
  have hL : 0 < L := analyticCurveNetPolynomialGridParameter_pos (by norm_num) hn2
  have hstep : 0 < step := postKickMixedAnalyticCurveCanonicalStep_pos target hB hB hW hB hL
  have hepsilon : 0 ≤ epsilon := by
    dsimp only [epsilon, postKickMixedRenewalHoeffdingAccuracy]; positivity
  have hN : 0 < n ^ 25 - 1 := by
    have : 1 < n ^ 25 := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hreach := postKickMixedAnalyticCurve_newRadius_le_canonicalStep_mul
    (n := n) (r := r) (B := B) (A := B) (W := W) (H := B) (expansion := scale) target hL
  have hnzero : n ≠ 0 := by omega
  have hell : 0 < Real.log (n : ℝ) := by linarith [hs.1]
  have hrho : 0 < (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1)) := by positivity
  refine ⟨hnzero, hrho, hp.trans (measureReal_mono ?_)⟩
  intro z hz
  rcases hb z hz with ⟨hshell, hnet, hsmall⟩
  let cutoff := 160 * (Real.log (n : ℝ)) ^ (2 * K - lambda) *
    Real.sqrt ((lambda + 10 * K + 1) * Real.log (Real.log (n : ℝ)))
  let upper := 3 * Real.sqrt (r : ℝ) * scale * (Real.log (n : ℝ)) ^ (2 * K)
  let lower := (r : ℝ) * scale ^ 2 / (9 * ((Real.log (n : ℝ)) ^ (2 * K)) ^ 2)
  let error := initializationPostKickAnalyticCurveNetOperatorError
    n r d L (n ^ 25 - 1) B B W B step epsilon target scale
  have herror : 0 ≤ error := initializationPostKickAnalyticCurveNetOperatorError_nonneg
    (n := n) (r := r) (d := d) (L := L) (N := n ^ 25 - 1)
    hB hB hW hB hstep.le hepsilon target scale
  have hoperator : ‖initializationPostFirstKickOutputFeatureCovariance
      target (etaKick n r scale) z - postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target scale z)‖ ≤ error := by
    simpa only [error, initializationPostKickAnalyticCurveNetOperatorError] using
      norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_of_analyticCurveNet
        hnzero hr hN hB hB hW hB hstep hepsilon target scale hreach hnet
  let normBound := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant
    hr target scale hlower hupper hscale hcutoff hshell.1 hshell.2.1
  let remainder := RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant
    hr target scale hlower hupper hscale hcutoff hshell.1 hshell.2.1 + error * normBound
  have hnorm : 0 ≤ normBound :=
    (target.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant_pos
      hr scale hlower hupper hscale hcutoff hshell.1 hshell.2.1).le
  have hnormUpper : normBound ≤ 1 +
      target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius r upper := by
    have h := target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant_le_radius
      hr scale hlower hupper hscale hcutoff hshell.1 hshell.2.1
    dsimp only [normBound,
      RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffSafeParametrixNormConstant]
    linarith
  have hrem : 0 ≤ remainder := by
    dsimp only [remainder, RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant]
    positivity
  have hcoefficient := hs.2 r hr normBound remainder hnorm hnormUpper hrem hsmall
  intro f hf
  have hfilter := postFirstKickOutputRidgeQuadratic_le_of_safeHardCutoffParametrix
    target hnzero hr scale hlower hupper hscale hcutoff herror hrho
      hshell.1 hshell.2.1 hoperator f hf
  exact hfilter.trans (mul_le_mul_of_nonneg_right hcoefficient (sq_nonneg ‖f‖))


#print axioms eventually_measureReal_normalizedPhysicalShell_actualTargetRidgeQuadratic_lower

/-- With its actual shell/net probability ledger, every manuscript target
subspace has the selected inverse-log bound for the full tangent low filter. -/
theorem eventually_measureReal_normalizedPhysicalShell_fullActualTargetLowFilter_lower
    {R D K lambda rate : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K)
    (hlambda : 10 * K + 2 * rate < lambda) (hrate : 0 ≤ rate)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∃ (hn : n ≠ 0) (hrho : 0 < rho),
        1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
        μ.real {z : InitializationCoordinate n r → ℝ |
          ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
            ‖positiveRidgeLowFilter
                (populationL2TangentOperator (decodeInitialization z).1
                  (simultaneousStep (decodeInitialization z).2
                    (populationGradient (decodeInitialization z).1
                      (decodeInitialization z).2 target.eval) (etaKick n r scale)))
                (populationL2TangentOperator_quadratic_nonneg (decodeInitialization z).1
                  (simultaneousStep (decodeInitialization z).2
                    (populationGradient (decodeInitialization z).1
                      (decodeInitialization z).2 target.eval) (etaKick n r scale)))
                (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hrho) f‖ ^ 2 ≤
              2 * (Real.log (n : ℝ)) ^ (-2 * rate) * ‖f‖ ^ 2} := by
  have hquad := eventually_measureReal_normalizedPhysicalShell_actualTargetRidgeQuadratic_lower
    hR hD hKgap hlambda hrate target htarget Dnet
  filter_upwards [hquad] with n hn
  dsimp only at hn ⊢
  rcases hn with ⟨hnzero, hrho, hprob⟩
  refine ⟨hnzero, hrho, hprob.trans (measureReal_mono ?_)⟩
  intro z hz f hf
  exact (sq_norm_postFirstKickFullActualLowFilter_le_outputRidgeQuadratic
    target hnzero
    (etaKick n (logarithmicHiddenRank R n) ((Real.log (n : ℝ)) ^ lambda))
    z hrho f).trans (hz f hf)

#print axioms eventually_measureReal_normalizedPhysicalShell_fullActualTargetLowFilter_lower

/-- The actual shell/net probability theorem for the manuscript smooth
target filter, including constant modes and all admissible cutoff functions. -/
theorem eventually_measureReal_normalizedPhysicalShell_smoothTargetLowFilter_lower
    {R D K lambda rate : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K)
    (hlambda : 10 * K + 2 * rate < lambda) (hrate : 0 ≤ rate)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∃ (hn : n ≠ 0) (hrho : 0 < rho),
        1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
        μ.real {z : InitializationCoordinate n r → ℝ |
          ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
          ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
            ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval) (etaKick n r scale))
              chi rho f‖ ^ 2 ≤
              6 * (Real.log (n : ℝ)) ^ (-2 * rate) * ‖f‖ ^ 2} := by
  have hquad := eventually_measureReal_normalizedPhysicalShell_actualTargetRidgeQuadratic_lower
    hR hD hKgap hlambda hrate target htarget Dnet
  filter_upwards [hquad] with n hn
  dsimp only at hn ⊢
  rcases hn with ⟨hnzero, hrho, hprob⟩
  refine ⟨hnzero, hrho, hprob.trans (measureReal_mono ?_)⟩
  intro z hz chi hcut f hf
  have hfilter := sq_norm_postFirstKickSmoothLowFilter_le_outputRidgeQuadratic
    target hnzero
    (etaKick n (logarithmicHiddenRank R n) ((Real.log (n : ℝ)) ^ lambda))
    z hrho chi hcut f
  exact hfilter.trans (by
    have hbound := mul_le_mul_of_nonneg_left (hz f hf) (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith)

#print axioms eventually_measureReal_normalizedPhysicalShell_smoothTargetLowFilter_lower

/-- The existing shared Gaussian quantiles give the actual target/bias
norm cap, with their inverse-logarithmic failure charge. -/
theorem eventually_measureReal_targetBiasResidual_norm_bad_le_logTail
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    {R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | 9 / 8 < ‖initializationPostFirstKickTargetBiasResidual target z‖} ≤
          logarithmicTailTolerance n D := by
  have hbudget := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    hR hD
  have hcap := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_one_eighth
    (R := R) hD.le
  have htargetNorm : ‖target.evalL2‖ ≤ 1 := by
    rw [target.norm_evalL2_eq_one_of_populationNormSq_eq_one htarget]
  filter_upwards [hbudget, hcap] with n hb hc
  dsimp only at hb hc ⊢
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hprob := initialization_fullEntry_measure_lower_bound_calibrated n r
    (B := B) (A := B) (W := W) (H := B)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcompl := probReal_add_probReal_compl (μ := μ)
    (measurableSet_fullEntryEvent n r B B W B)
  have hsub : {z | 9 / 8 < ‖initializationPostFirstKickTargetBiasResidual target z‖} ⊆
      (fullEntryEvent n r B B W B)ᶜ := by
    intro z hz hfull
    exact (not_lt_of_ge (target.norm_initializationPostFirstKickTargetBiasResidual_le_of_normalized
      B B W B hc htargetNorm z hfull)) hz
  have hmono := measureReal_mono (μ := μ) hsub
  change 1 - fullEntryGaussianFailureBudget n r B B W B ≤
    μ.real (fullEntryEvent n r B B W B) at hprob
  linarith

#print axioms eventually_measureReal_targetBiasResidual_norm_bad_le_logTail

/-- The actual smooth target/bias entry component meets its `1/96` budget
at the selected shell ridge, with only the proved initialization charges. -/
theorem eventually_measureReal_normalizedPhysicalShell_smoothTargetBias_lower
    {R D K lambda zeta : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K)
    (hlambda : 10 * K + zeta + 2 < lambda) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      1 - ((((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
        4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
        (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) +
        logarithmicTailTolerance n D) ≤
        μ.real {z : InitializationCoordinate n r → ℝ |
          ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
            ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval) (etaKick n r scale))
              chi rho (initializationPostFirstKickTargetBiasResidual target z)‖ ≤
                Real.sqrt (logarithmicTailTolerance n zeta) / 96} := by
  have hfilter := eventually_measureReal_normalizedPhysicalShell_smoothTargetLowFilter_lower
    hR hD hKgap (lambda := lambda) (rate := zeta / 2 + 1)
    (by linarith) (by linarith) target htarget Dnet
  have hbias := eventually_measureReal_targetBiasResidual_norm_bad_le_logTail
    target htarget (by linarith : 0 < R) hD
  have hscalar := eventually_const_mul_log_rpow_le_log_rpow
    ((96 : ℝ) ^ 2 * 6 * (9 / 8 : ℝ) ^ 2) (-2 * (zeta / 2 + 1)) (-zeta) (by linarith)
  filter_upwards [hfilter, hbias, hscalar] with n hn hb hs
  dsimp only at hn hb ⊢
  rcases hn with ⟨hnzero, hrho, hprob⟩
  let μ : Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
    initializationProbabilitySpace n (logarithmicHiddenRank R n)
  let bad : Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
    {z | 9 / 8 < ‖initializationPostFirstKickTargetBiasResidual target z‖}
  have hinter := measureReal_inter_compl_lower_of_measure_le μ _ bad hprob hb
  refine le_trans ?_ (hinter.trans (measureReal_mono ?_))
  · linarith
  ·
    intro z hz chi hcut
    let f := initializationPostFirstKickTargetBiasResidual target z
    have hf : f ∈ target.targetL2Subspace := by
      change (decodeInitialization z).2.outputBias • RealTrigPolynomial.oneL2 -
        target.evalL2 ∈ target.targetL2Subspace
      simpa only [one_smul] using target.smul_oneL2_sub_smul_evalL2_mem_targetL2Subspace
        (decodeInitialization z).2.outputBias 1
    have hnorm : ‖f‖ ≤ 9 / 8 := le_of_not_gt hz.2
    have hsq := hz.1 chi hcut f hf
    have hnormSq := pow_le_pow_left₀ (norm_nonneg f) hnorm 2
    have hweighted := mul_le_mul_of_nonneg_left hnormSq
      (by positivity : 0 ≤ 6 * (Real.log (n : ℝ)) ^ (-2 * (zeta / 2 + 1)))
    have htolerance : 0 ≤ logarithmicTailTolerance n zeta := by
      unfold logarithmicTailTolerance
      exact Real.rpow_nonneg (Real.log_natCast_nonneg n) _
    have hroot := Real.sq_sqrt htolerance
    have hrootNonneg := Real.sqrt_nonneg (logarithmicTailTolerance n zeta)
    change _ ≤ Real.sqrt (logarithmicTailTolerance n zeta) / 96
    change Real.sqrt (logarithmicTailTolerance n zeta) ^ 2 =
      (Real.log (n : ℝ)) ^ (-zeta) at hroot
    nlinarith [norm_nonneg (normalizedTangentSmoothSpectralLowFilter
      (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval)
        (etaKick n (logarithmicHiddenRank R n) ((Real.log (n : ℝ)) ^ lambda)))
      chi ((Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))) f)]

#print axioms eventually_measureReal_normalizedPhysicalShell_smoothTargetBias_lower

/-- The three actual entry components give the manuscript smooth residual
filter at one kick and ridge, with their proved failure charges added. -/
theorem eventually_measureReal_normalizedPhysicalShell_smoothEntryResidual_lower
    {R D K lambda zeta : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K)
    (hlambda : 10 * K + zeta + 2 < lambda) (hzeta : 0 < zeta)
    (hfirst : 2 * (((max D zeta + 1) + 5) / 3 + 3 / 4) + 2 ≤ lambda)
    (hmargin : zeta + (lambda - 2) / 2 < (2 / 3 : ℝ) * (lambda + 4 * K + 1))
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        1 - ((((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) +
          3 * logarithmicTailTolerance n D) ≤
          μ.real {z : InitializationCoordinate n r → ℝ |
            ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval) (etaKick n r scale))
              chi rho (initializationPostFirstKickOutputResidual target (etaKick n r scale) z)‖ ≤
                Real.sqrt (logarithmicTailTolerance n zeta) / 32} := by
  have htargetTail := eventually_measureReal_normalizedPhysicalShell_smoothTargetBias_lower
    hR hD hKgap hlambda hzeta target htarget Dnet
  have hfieldTail := eventually_measureReal_actualLowFilterField_bad_le_normalizedShellRate
    target htarget Dnet (R := R) (D := D) (K := K) (zeta := zeta) (lambda := lambda)
    hR hD.le (by linarith) (by linarith [le_max_left D zeta]) hmargin
  have hcorrectionTail :=
    eventually_measureReal_actualFirstUpdateCorrection_bad_le_logTail_of_largeKickExponent
      target htarget (R := R) (D := D) (zeta := zeta) (lambda := lambda) hR hD.le Dnet hfirst
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [htargetTail, hfieldTail, hcorrectionTail, hlog, eventually_ge_atTop 2]
    with n ht hf hc hell hn2
  dsimp only at ht hf hc ⊢
  change 1 ≤ Real.log (n : ℝ) at hell
  intro chi hcut
  let r := logarithmicHiddenRank R n
  let scale := (Real.log (n : ℝ)) ^ lambda
  let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let fieldBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | Real.sqrt (logarithmicTailTolerance n zeta) / 96 <
      ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval) (etaKick n r scale))
        chi rho (initializationPostFirstKickOutputInitialAmplitudeField
          target (etaKick n r scale) z)‖}
  let correctionBad : Set (InitializationCoordinate n r → ℝ) :=
    {z | Real.sqrt (logarithmicTailTolerance n zeta) / 96 <
      ‖initializationPostFirstKickOutputBiasCorrection target (etaKick n r scale) z‖ +
      ‖initializationPostFirstKickOutputAmplitudeCorrection target (etaKick n r scale) z‖}
  have hfirstEvent := measureReal_inter_compl_lower_of_measure_le μ _ fieldBad ht (hf chi hcut)
  have hsecondEvent := measureReal_inter_compl_lower_of_measure_le
    μ _ correctionBad hfirstEvent hc
  refine le_trans ?_ (hsecondEvent.trans (measureReal_mono ?_))
  · linarith
  · intro z hz
    have hrho : 0 < rho := by
      dsimp only [rho]
      exact Real.rpow_pos_of_pos (by linarith) _
    exact initializationPostFirstKickSmoothLowFilter_le_of_component_filters
      (target := target) (eta := etaKick n r scale) (mu := rho)
      (eps := logarithmicTailTolerance n zeta) (hmu := hrho)
      (by omega : n ≠ 0) chi hcut (hz.1.1 chi hcut)
      (le_of_not_gt hz.1.2) (le_of_not_gt hz.2)

#print axioms eventually_measureReal_normalizedPhysicalShell_smoothEntryResidual_lower

/-- Explicit entry exponents depend only on the requested confidence and
tolerance, not the target. They discharge all entry calibration inequalities. -/
theorem eventually_measureReal_actualSmoothEntryResidual_selectedExponents
    {R D zeta : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let K := D + 2
    let lambda := 20 * K + 6 * zeta + 10 * D + 100
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        1 - ((((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) +
          3 * logarithmicTailTolerance n D) ≤
          μ.real {z : InitializationCoordinate n r → ℝ |
            ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval) (etaKick n r scale))
              chi rho (initializationPostFirstKickOutputResidual target (etaKick n r scale) z)‖ ≤
                Real.sqrt (logarithmicTailTolerance n zeta) / 32} := by
  let K := D + 2
  let lambda := 20 * K + 6 * zeta + 10 * D + 100
  have hKgap : (D + 1) / 3 + 3 / 8 < 2 * K := by dsimp only [K]; linarith
  have hgap : 10 * K + zeta + 2 < lambda := by dsimp only [lambda, K]; linarith
  have hmax : max D zeta ≤ D + zeta := max_le (by linarith) (by linarith)
  have hfirst : 2 * (((max D zeta + 1) + 5) / 3 + 3 / 4) + 2 ≤ lambda := by
    dsimp only [lambda, K]
    linarith
  have hmargin : zeta + (lambda - 2) / 2 < (2 / 3 : ℝ) * (lambda + 4 * K + 1) := by
    dsimp only [lambda, K]
    linarith
  exact eventually_measureReal_normalizedPhysicalShell_smoothEntryResidual_lower
    hR hD hKgap hgap hzeta hfirst hmargin target htarget Dnet

#print axioms eventually_measureReal_actualSmoothEntryResidual_selectedExponents

/-- The selected actual entry estimate directly supplies the literal initialized
run's time-zero residual, uniformly in the later learning rate. -/
theorem eventually_measureReal_actualRun_smoothEntryResidual_selectedExponents
    {R D zeta : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let K := D + 2
    let lambda := 20 * K + 6 * zeta + 10 * D + 100
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        1 - ((((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) +
          3 * logarithmicTailTolerance n D) ≤
          μ.real {z : InitializationCoordinate n r → ℝ |
            ∀ etaInfinity : ℝ,
            ‖normalizedTangentSmoothSpectralLowFilter
              (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
              ((initializedPopulationGradientRun target
                (etaKick n r scale) etaInfinity z).postEntryTrajectory 0) chi rho
              (residualL2
                (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
                ((initializedPopulationGradientRun target
                  (etaKick n r scale) etaInfinity z).postEntryTrajectory 0)
                target.continuous_eval)‖ ≤
                Real.sqrt (logarithmicTailTolerance n zeta) / 32} := by
  have hentry := eventually_measureReal_actualSmoothEntryResidual_selectedExponents hR hD hzeta target htarget Dnet
  filter_upwards [hentry] with n hn
  dsimp only at hn ⊢
  intro chi hcut
  refine (hn chi hcut).trans (measureReal_mono ?_)
  intro z hz etaInfinity
  simpa only [Set.mem_setOf_eq, initializedPopulationGradientRun, exactPopulationGradientRun,
    concreteScheduledMMNNRun, ScheduledMMNNRun.postEntryTrajectory,
    populationGradientTrajectory, learningRate_zero,
    initializationPostFirstKickOutputResidual] using hz

#print axioms eventually_measureReal_actualRun_smoothEntryResidual_selectedExponents

/-- The selected smooth-entry estimate and absolute first-loss cap hold on
one actual initialization event for every later learning rate. -/
theorem eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_selectedExponents
    {R D zeta : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let K := D + 2
    let lambda := 20 * K + 6 * zeta + 10 * D + 100
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        1 - ((((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
          4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
          (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) +
          5 * logarithmicTailTolerance n D) ≤
          μ.real {z : InitializationCoordinate n r → ℝ |
            ∀ etaInfinity : ℝ,
            ‖normalizedTangentSmoothSpectralLowFilter
              (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
              ((initializedPopulationGradientRun target
                (etaKick n r scale) etaInfinity z).postEntryTrajectory 0) chi rho
              (residualL2
                (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
                ((initializedPopulationGradientRun target
                  (etaKick n r scale) etaInfinity z).postEntryTrajectory 0)
                target.continuous_eval)‖ ≤
                Real.sqrt (logarithmicTailTolerance n zeta) / 32 ∧
              initializedMMNNPostEntryLoss target (etaKick n r scale) etaInfinity z 0 ≤ 2} := by
  have hentry := eventually_measureReal_actualRun_smoothEntryResidual_selectedExponents hR hD hzeta target htarget Dnet
  have hkick : 2 * (((D + 1) + 5) / 3 + 3 / 4) + 2 ≤
      20 * (D + 2) + 6 * zeta + 10 * D + 100 := by linarith
  have hloss := eventually_exists_paperScheduledFirstUpdateLoss_le_two_event_of_largeKickExponent
    target htarget (R := R) (D := D)
    (lambda := 20 * (D + 2) + 6 * zeta + 10 * D + 100) hR hD.le Dnet hkick
  filter_upwards [hentry, hloss] with n hn hl
  dsimp only at hn hl ⊢
  rcases hl with ⟨good, hgood, hcap⟩
  intro chi hcut
  let r := logarithmicHiddenRank R n
  let scale := (Real.log (n : ℝ)) ^ (20 * (D + 2) + 6 * zeta + 10 * D + 100)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let bad : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∃ etaInfinity, 2 < initializedMMNNPostEntryLoss target
      (etaKick n r scale) etaInfinity z 0}
  have hbad : μ.real bad ≤ 2 * logarithmicTailTolerance n D := by
    refine (measureReal_mono ?_).trans hgood
    rintro z ⟨etaInfinity, hz⟩ hzg
    exact (not_lt_of_ge (hcap etaInfinity z hzg)) hz
  have hinter := measureReal_inter_compl_lower_of_measure_le μ _ bad (hn chi hcut) hbad
  refine le_trans ?_ (hinter.trans (measureReal_mono ?_))
  · linarith
  · intro z hz etaInfinity
    exact ⟨hz.1 etaInfinity, le_of_not_gt (fun h ↦ hz.2 ⟨etaInfinity, h⟩)⟩

#print axioms eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_selectedExponents

/-- The selected entry ledger has the manuscript inverse-log rate;
polynomial width and stretched-exponential charges are absorbed internally. -/
theorem eventually_actualSmoothEntryFailureLedger_le_logTail
    {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop,
      (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
        4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
        (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) +
        5 * logarithmicTailTolerance n D ≤
      (200 * (D + 20) + 21) * logarithmicTailTolerance n D := by
  have hwidth := eventually_const_mul_width_neg_rpow_le_half_logTail 4 D D hD
  have hexpWidth := eventually_const_mul_width_neg_rpow_le_half_logTail
    1 1 D (by norm_num)
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 1
    (by norm_num : (0 : ℝ) < 1 / 5)).comp_tendsto
    tendsto_natCast_atTop_atTop).const_mul_left (4 : ℝ)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hwidth, hexpWidth, hsmall.eventuallyLE, hlog, eventually_ge_atTop 2]
    with n hw he hs hell hn
  change 1 ≤ Real.log (n : ℝ) at hell
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.rpow_neg hnp.le D] at hw
  have hlogPower : 4 * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    simpa only [Function.comp_apply, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 4 * Real.log (n : ℝ)),
      abs_of_nonneg (Real.rpow_nonneg hnp.le _)] using hs
  have hexp : Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) ≤ (n : ℝ)⁻¹ := by
    calc
      _ ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log hnp]
  have he' : (n : ℝ)⁻¹ ≤ logarithmicTailTolerance n D / 2 := by
    simpa only [one_mul, Real.rpow_neg_one] using he
  have hmono := logarithmicTailTolerance_antitone_of_log_ge_one hell
    (show D ≤ D + 1 by linarith)
  linarith [hexp.trans he']

#print axioms eventually_actualSmoothEntryFailureLedger_le_logTail

/-- The literal-run entry event and first-loss cap have the manuscript
inverse-log failure rate after the finite-width ledger is absorbed. -/
theorem eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_le_confidenceRate
    {R D zeta : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let K := D + 2
    let lambda := 20 * K + 6 * zeta + 10 * D + 100
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        1 - (200 * (D + 20) + 21) * logarithmicTailTolerance n D ≤
          μ.real {z : InitializationCoordinate n r → ℝ |
            ∀ etaInfinity : ℝ,
            ‖normalizedTangentSmoothSpectralLowFilter
              (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
              ((initializedPopulationGradientRun target
                (etaKick n r scale) etaInfinity z).postEntryTrajectory 0) chi rho
              (residualL2
                (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
                ((initializedPopulationGradientRun target
                  (etaKick n r scale) etaInfinity z).postEntryTrajectory 0)
                target.continuous_eval)‖ ≤
                Real.sqrt (logarithmicTailTolerance n zeta) / 32 ∧
              initializedMMNNPostEntryLoss target (etaKick n r scale) etaInfinity z 0 ≤ 2} := by
  have hentry := eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_selectedExponents hR hD hzeta target htarget Dnet
  have hledger := eventually_actualSmoothEntryFailureLedger_le_logTail hD
  filter_upwards [hentry, hledger] with n hn hl
  dsimp only at hn ⊢
  intro chi hcut
  exact (sub_le_sub_left hl 1).trans (hn chi hcut)

#print axioms eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_le_confidenceRate

/-- A one-unit confidence shift absorbs the joint entry coefficient. The
literal initialized run has the paper smooth-entry bound and absolute first
loss cap with failure at most the requested inverse-log tolerance. -/
theorem eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_le_paperRate
    {R D zeta : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let confidence := D + 1
    let K := confidence + 2
    let lambda := 20 * K + 6 * zeta + 10 * confidence + 100
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        1 - logarithmicTailTolerance n D ≤
          μ.real {z : InitializationCoordinate n r → ℝ |
            ∀ etaInfinity : ℝ,
            ‖normalizedTangentSmoothSpectralLowFilter
              (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
              ((initializedPopulationGradientRun target
                (etaKick n r scale) etaInfinity z).postEntryTrajectory 0) chi rho
              (residualL2
                (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
                ((initializedPopulationGradientRun target
                  (etaKick n r scale) etaInfinity z).postEntryTrajectory 0)
                target.continuous_eval)‖ ≤
                Real.sqrt (logarithmicTailTolerance n zeta) / 32 ∧
              initializedMMNNPostEntryLoss target (etaKick n r scale) etaInfinity z 0 ≤ 2} := by
  have hentry := eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_le_confidenceRate
    (D := D + 1) hR (by linarith) hzeta target htarget Dnet
  have hcharge := eventually_const_mul_logarithmicTailTolerance_succ_lt
    (200 * ((D + 1) + 20) + 21) D (by positivity)
  filter_upwards [hentry, hcharge] with n hn hc
  dsimp only at hn ⊢
  intro chi hcut
  exact (sub_le_sub_left hc.le 1).trans (hn chi hcut)

#print axioms eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_le_paperRate

/-- The actual paper-rate entry event at the rank and later learning rate
selected by the existing stopped-capture ledger. -/
theorem eventually_measureReal_actualRun_selectedCaptureEntry_le_paperRate
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let confidence := D + 1
    let K := confidence + 2
    let lambda := 20 * K + 6 * zeta + 10 * confidence + 100
    let Q := lambda + 4 * K + 1
    let R := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(Q + lambda))
      let etaInfinity := MMNNTrain.etaInfinity n Mη
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        1 - logarithmicTailTolerance n D ≤
          μ.real {z : InitializationCoordinate n r → ℝ |
            ‖normalizedTangentSmoothSpectralLowFilter
              (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
              ((initializedPopulationGradientRun target
                (etaKick n r scale) etaInfinity z).postEntryTrajectory 0) chi rho
              (residualL2
                (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
                ((initializedPopulationGradientRun target
                  (etaKick n r scale) etaInfinity z).postEntryTrajectory 0)
                target.continuous_eval)‖ ≤
                Real.sqrt (logarithmicTailTolerance n zeta) / 32 ∧
              initializedMMNNPostEntryLoss target (etaKick n r scale) etaInfinity z 0 ≤ 2} := by
  let K := (D + 1) + 2
  let lambda := 20 * K + 6 * zeta + 10 * (D + 1) + 100
  let Q := lambda + 4 * K + 1
  let R := selectedRankExponent lambda Q lambda zeta (1 / 4)
  have hR : 2 ≤ R := by
    have hledger := actualSmoothEntryExponents_selectedCaptureLedger hD hzeta
    dsimp only at hledger
    rcases hledger with ⟨_, _, _, _, _, _, hR, _, _⟩
    exact hR
  have hentry := eventually_measureReal_actualRun_smoothEntryResidual_and_firstLoss_le_paperRate
    hR hD hzeta target htarget Dnet
  filter_upwards [hentry] with n hn
  dsimp only at hn ⊢
  have hridge : -(2 * lambda + 4 * K + 1) = -(Q + lambda) := by
    dsimp only [Q]
    ring
  dsimp only [K, lambda, Q] at hridge
  intro chi hcut
  refine (hn chi hcut).trans (measureReal_mono ?_)
  intro z hz
  have h := hz (MMNNTrain.etaInfinity n (selectedStepExponent lambda (1 / 4)))
  rw [hridge] at h
  exact h

#print axioms eventually_measureReal_actualRun_selectedCaptureEntry_le_paperRate

/-- The actual entry event, analytic net and initialized spatial-field package
hold together at the selected capture schedule, with their supplied charges. -/
theorem eventually_measureReal_actualRun_selectedCaptureCommonEvent_lower
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let confidence : ℝ := D + 1
    let K : ℝ := confidence + 2
    let lambda : ℝ := 20 * K + 6 * zeta + 10 * confidence + 100
    let Q : ℝ := lambda + 4 * K + 1
    let R : ℝ := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(Q + lambda))
      let etaInfinity := MMNNTrain.etaInfinity n Mη
      let δ := logarithmicTailTolerance n D
      let B := fullEntryGaussianTrainableThreshold n r δ
      let W := fullEntryGaussianOuterThreshold n r δ
      let d := analyticCurveNetTaylorDegree (41 + Dnet) n
      let L := analyticCurveNetPolynomialGridParameter 40 n
      let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B B W B target scale
      let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
      let net : Set (InitializationCoordinate n r → ℝ) :=
        initializationPostKickAnalyticCurveNetGoodEvent n r d L (n ^ 25 - 1)
          B B W B radius step (postKickMixedRenewalHoeffdingAccuracy n)
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      ∀ chi : ℝ → ℝ, TeXSmoothSpectralCutoff chi →
        1 - (18 * logarithmicTailTolerance n D +
          Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))) ≤
          μ.real {z : InitializationCoordinate n r → ℝ |
            z ∈ net ∧
            z ∈ initializationPostKickTA1InputGoodEvent R D target n ∧
            ‖normalizedTangentSmoothSpectralLowFilter
              (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
              ((initializedPopulationGradientRun target
                (etaKick n r scale) etaInfinity z).postEntryTrajectory 0) chi rho
              (residualL2
                (initializedPopulationGradientRun target (etaKick n r scale) etaInfinity z).fixed
                ((initializedPopulationGradientRun target
                  (etaKick n r scale) etaInfinity z).postEntryTrajectory 0)
                target.continuous_eval)‖ ≤
                Real.sqrt (logarithmicTailTolerance n zeta) / 32 ∧
              initializedMMNNPostEntryLoss target (etaKick n r scale) etaInfinity z 0 ≤ 2} := by
  let K := (D + 1) + 2
  let lambda := 20 * K + 6 * zeta + 10 * (D + 1) + 100
  let Q := lambda + 4 * K + 1
  let R := selectedRankExponent lambda Q lambda zeta (1 / 4)
  have hR : 2 ≤ R := by
    have hledger := actualSmoothEntryExponents_selectedCaptureLedger hD hzeta
    dsimp only at hledger
    rcases hledger with ⟨_, _, _, _, _, _, hR, _, _⟩
    exact hR
  have hentry := eventually_measureReal_actualRun_selectedCaptureEntry_le_paperRate
    hD hzeta target htarget Dnet
  have hnet := eventually_measureReal_analyticCurveNetGoodEvent_renewalSchedule_lower
    target Dnet (R := R) (Dtail := D) (by linarith) hD
    (fun n ↦ (Real.log (n : ℝ)) ^ lambda)
  have hTA1 := eventually_initializationPostKickTA1InputGoodEvent_failure_le
    (R := R) (D := D) (target := target) hR hD
  filter_upwards [hentry, hnet, hTA1] with n he hn ht
  dsimp only at he hn ht ⊢
  let r := logarithmicHiddenRank R n
  let scale := (Real.log (n : ℝ)) ^ lambda
  let δ := logarithmicTailTolerance n D
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let radius := initializationPostFirstKickAnalyticTaylorCoefficientRadius n r B B W B target scale
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
  let net : Set (InitializationCoordinate n r → ℝ) :=
    initializationPostKickAnalyticCurveNetGoodEvent n r d L (n ^ 25 - 1)
    B B W B radius step (postKickMixedRenewalHoeffdingAccuracy n)
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hmeas : MeasurableSet net := by
    exact (measurableSet_fullEntryEvent n r B B W B).inter
      (measurableSet_initializationPostKickFiniteCurveNetEndpointGridBadEvent
        (n := n) (N := n ^ 25 - 1)
        (postKickAnalyticTaylorCoefficientGrid r d L radius step)
        (postKickMixedRenewalHoeffdingAccuracy n)).compl
  have hnetFailure : μ.real netᶜ ≤
      logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
    have hsum := probReal_add_probReal_compl (μ := μ) hmeas
    change 1 - (logarithmicTailTolerance n D +
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))) ≤ μ.real net at hn
    linarith
  intro chi hcut
  have hfirst := measureReal_inter_compl_lower_of_measure_le μ _ netᶜ (he chi hcut) hnetFailure
  have hsecond := measureReal_inter_compl_lower_of_measure_le μ _
    (initializationPostKickTA1InputGoodEvent R D target n)ᶜ hfirst ht
  simp only [compl_compl] at hsecond
  refine le_trans ?_ (hsecond.trans (measureReal_mono ?_))
  · linarith
  · intro z hz
    exact ⟨hz.1.2, hz.2, hz.1.1⟩

#print axioms eventually_measureReal_actualRun_selectedCaptureCommonEvent_lower

/-- The actual common initialization event supplies the least hit, its
geometric prefix, and the one-step source-index reserve, with the entry cap. -/
theorem eventually_measureReal_actualRun_selectedFirstHitGeometric_lower
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let K : ℝ := (D + 1) + 2
    let lambda : ℝ := 20 * K + 6 * zeta + 10 * (D + 1) + 100
    let Q : ℝ := lambda + 4 * K + 1
    let R : ℝ := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    let MT := selectedTimeExponent lambda Q lambda (1 / 4)
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let kick := etaKick n r ((Real.log (n : ℝ)) ^ lambda)
      let late := MMNNTrain.etaInfinity n Mη
      1 - (18 * logarithmicTailTolerance n D +
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | let loss := initializedMMNNPostEntryLoss target kick late z
            let epsilon := logarithmicTailTolerance n zeta
            let rate := late * ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 2
            loss 0 ≤ 2 ∧ ∃ tau : ℕ,
              tau ≤ paperHorizon (loss 0) epsilon rate ∧
              tau + 1 ≤ logarithmicHorizon n MT ∧ loss tau ≤ epsilon ∧
              (∀ t < tau, epsilon < loss t) ∧
              (∀ t ≤ tau, loss t ≤ Real.exp (-rate * (t : ℝ)) * loss 0)} := by
  let K := (D + 1) + 2
  let lambda := 20 * K + 6 * zeta + 10 * (D + 1) + 100
  let Q := lambda + 4 * K + 1
  let Keff := (2 / 3 : ℝ) * (Q - 1 / 4) - zeta
  let Ktgt := lambda - zeta - 1 / 4
  have hledger := actualSmoothEntryExponents_selectedCaptureLedger hD hzeta
  dsimp only at hledger
  rcases hledger with ⟨hK, hKeff, hKtgt, hQ, hlam, hanc, _, _, _⟩
  have hQ' : selectedQExponent zeta Keff (1 / 4) = Q := hQ
  have hlam' : selectedLambdaExponent zeta Ktgt K (1 / 4) = lambda := hlam
  have hanc' : selectedAnchorExponent lambda = lambda := hanc
  have hpoint := eventually_selectedTA1FirstHitGeometric_of_net_TA1_and_actualEntry
    target hzeta hKeff hKtgt hK (by norm_num : (0 : ℝ) < 1 / 4) hD htarget
  -- Keep the dimension-dependent instances inside a single parameterized
  -- predicate while rewriting its scalar arguments, rather than their types.
  let P (rank q lam anc : ℝ) : Prop :=
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank rank n
      let B := fullEntryGaussianTrainableThreshold n r (logarithmicTailTolerance n D)
      let W := fullEntryGaussianOuterThreshold n r (logarithmicTailTolerance n D)
      let kick := etaKick n r ((Real.log (n : ℝ)) ^ lam)
      let late := MMNNTrain.etaInfinity n (selectedStepExponent anc (1 / 4))
      ∀ (d L netN : ℕ) (radius step accuracy : ℝ) (chi : ℝ → ℝ),
        TeXSmoothSpectralCutoff chi →
        ∀ z : InitializationCoordinate n r → ℝ,
          z ∈ initializationPostKickAnalyticCurveNetGoodEvent
            n r d L netN B B W B radius step accuracy →
          z ∈ initializationPostKickTA1InputGoodEvent rank D target n →
          ‖normalizedTangentSmoothSpectralLowFilter (decodeInitialization z).1
            ((initializedPopulationGradientRun target kick late z).postEntryTrajectory 0)
            chi ((Real.log (n : ℝ)) ^ (-(q + lam)))
            (residualL2 (decodeInitialization z).1
              ((initializedPopulationGradientRun target kick late z).postEntryTrajectory 0)
              target.continuous_eval)‖ ≤ Real.sqrt (logarithmicTailTolerance n zeta) / 32 →
          initializedMMNNPostEntryLoss target kick late z 0 ≤ 2 →
          let loss := initializedMMNNPostEntryLoss target kick late z
          let epsilon := logarithmicTailTolerance n zeta
          let rate := late * ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(q + lam))) / 2
          ∃ tau : ℕ,
            tau ≤ paperHorizon (loss 0) epsilon rate ∧
            tau + 1 ≤ logarithmicHorizon n (selectedTimeExponent anc q lam (1 / 4)) ∧
            loss tau ≤ epsilon ∧ (∀ t < tau, epsilon < loss t) ∧
            (∀ t ≤ tau, loss t ≤ Real.exp (-rate * (t : ℝ)) * loss 0)
  have hp : P (selectedTA1CaptureRankScale zeta Keff Ktgt K (1 / 4))
      (selectedQExponent zeta Keff (1 / 4))
      (selectedLambdaExponent zeta Ktgt K (1 / 4))
      (selectedAnchorExponent (selectedLambdaExponent zeta Ktgt K (1 / 4))) := hpoint
  have hRank : selectedTA1CaptureRankScale zeta Keff Ktgt K (1 / 4) =
      selectedRankExponent lambda Q lambda zeta (1 / 4) := by
    simp only [selectedTA1CaptureRankScale, selectedTA1CaptureLambda, hQ', hlam', hanc']
  rw [hRank, hQ', hlam', hanc'] at hp
  dsimp only [P] at hp
  have hcommon := eventually_measureReal_actualRun_selectedCaptureCommonEvent_lower
    hD hzeta target htarget Dnet
  filter_upwards [hcommon, hp] with n hn hp
  dsimp only at hn hp ⊢
  let chi : ℝ → ℝ := fun t ↦ min 1 (max 0 (2 - t))
  have hcut : TeXSmoothSpectralCutoff chi := by
    constructor
    · intro t ht
      exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
    · intro t ht h1
      exact min_eq_left ((by linarith : (1 : ℝ) ≤ 2 - t).trans (le_max_right _ _))
    · intro t ht
      dsimp [chi]
      rw [max_eq_left (by linarith : 2 - t ≤ (0 : ℝ))]
      norm_num
    · intro t ht h32
      exact le_min (by norm_num)
        ((by linarith : (1 / 2 : ℝ) ≤ 2 - t).trans (le_max_right _ _))
  refine (hn chi hcut).trans (measureReal_mono ?_)
  intro z hz
  exact ⟨hz.2.2.2,
    hp _ _ _ _ _ _ chi hcut z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2⟩


#print axioms eventually_measureReal_actualRun_selectedFirstHitGeometric_lower

/-- Actual selected-schedule first hitting and the absolute entry-loss cap
on the common initialization event. No analytic or capture record is assumed. -/
theorem eventually_measureReal_actualRun_selectedCaptureHitting_lower
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let K : ℝ := (D + 1) + 2
    let lambda : ℝ := 20 * K + 6 * zeta + 10 * (D + 1) + 100
    let Q : ℝ := lambda + 4 * K + 1
    let R : ℝ := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    let MT := selectedTimeExponent lambda Q lambda (1 / 4)
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let kick := etaKick n r ((Real.log (n : ℝ)) ^ lambda)
      let late := MMNNTrain.etaInfinity n Mη
      1 - (18 * logarithmicTailTolerance n D +
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4))) ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | initializedMMNNPostEntryLoss target kick late z 0 ≤ 2 ∧
            HitsBy (initializedMMNNPostEntryLoss target kick late z)
              (logarithmicTailTolerance n zeta) (logarithmicHorizon n MT)} := by
  have h := eventually_measureReal_actualRun_selectedFirstHitGeometric_lower hD hzeta target htarget Dnet
  filter_upwards [h] with n hn
  dsimp only at hn ⊢
  refine hn.trans (measureReal_mono ?_)
  intro z hz
  rcases hz.2 with ⟨tau, _, hbound, hhit, _, _⟩
  exact ⟨hz.1, tau, by omega, hhit⟩

#print axioms eventually_measureReal_actualRun_selectedCaptureHitting_lower

/-- The stretched-exponential renewal charge fits any fixed inverse-log rate. -/
theorem eventually_stretchedRenewalCharge_le_logTail (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) ≤ logarithmicTailTolerance n D := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 5)).comp_tendsto tendsto_natCast_atTop_atTop
  have htail := eventually_exp_neg_mul_log_rpow_le_logTail (1 / 4) 2 D
    (by norm_num) (by norm_num)
  filter_upwards [hsmall.eventuallyLE, htail, eventually_ge_atTop (2 : ℕ)]
    with n hs ht hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hscale : (Real.log (n : ℝ)) ^ (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hs
  refine le_trans (Real.exp_le_exp.mpr ?_) ht
  nlinarith [hscale]

#print axioms eventually_stretchedRenewalCharge_le_logTail

/-- The actual selected post-entry hitting event has the manuscript inverse-log
confidence rate, with an absolute joint coefficient. -/
theorem eventually_measureReal_actualRun_selectedCaptureHitting_paperRate
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let K : ℝ := (D + 1) + 2
    let lambda : ℝ := 20 * K + 6 * zeta + 10 * (D + 1) + 100
    let Q : ℝ := lambda + 4 * K + 1
    let R : ℝ := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    let MT := selectedTimeExponent lambda Q lambda (1 / 4)
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let kick := etaKick n r ((Real.log (n : ℝ)) ^ lambda)
      let late := MMNNTrain.etaInfinity n Mη
      1 - 19 * logarithmicTailTolerance n D ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | initializedMMNNPostEntryLoss target kick late z 0 ≤ 2 ∧
            HitsBy (initializedMMNNPostEntryLoss target kick late z)
              (logarithmicTailTolerance n zeta) (logarithmicHorizon n MT)} := by
  have h := eventually_measureReal_actualRun_selectedCaptureHitting_lower hD hzeta target htarget Dnet
  have hcharge := eventually_stretchedRenewalCharge_le_logTail D
  filter_upwards [h, hcharge] with n hn hc
  dsimp only at hn ⊢
  refine le_trans ?_ hn
  linarith

#print axioms eventually_measureReal_actualRun_selectedCaptureHitting_paperRate

/-- The actual least-hit geometric certificate has the paper inverse-log failure rate. -/
theorem eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) (Dnet : ℕ) :
    let K : ℝ := (D + 1) + 2
    let lambda : ℝ := 20 * K + 6 * zeta + 10 * (D + 1) + 100
    let Q : ℝ := lambda + 4 * K + 1
    let R : ℝ := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    let MT := selectedTimeExponent lambda Q lambda (1 / 4)
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let kick := etaKick n r ((Real.log (n : ℝ)) ^ lambda)
      let late := MMNNTrain.etaInfinity n Mη
      1 - 19 * logarithmicTailTolerance n D ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | let loss := initializedMMNNPostEntryLoss target kick late z
            let epsilon := logarithmicTailTolerance n zeta
            let rate := late * ((n : ℝ) * (Real.log (n : ℝ)) ^ (-(Q + lambda))) / 2
            loss 0 ≤ 2 ∧ ∃ tau : ℕ,
              tau ≤ paperHorizon (loss 0) epsilon rate ∧
              tau + 1 ≤ logarithmicHorizon n MT ∧ loss tau ≤ epsilon ∧
              (∀ t < tau, epsilon < loss t) ∧
              (∀ t ≤ tau, loss t ≤ Real.exp (-rate * (t : ℝ)) * loss 0)} := by
  have h := eventually_measureReal_actualRun_selectedFirstHitGeometric_lower hD hzeta target htarget Dnet
  have hcharge := eventually_stretchedRenewalCharge_le_logTail D
  filter_upwards [h, hcharge] with n hn hc
  dsimp only at hn ⊢
  refine le_trans ?_ hn
  linarith


#print axioms eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate










/-- The actual common event supplies the deterministic positive radius
ridge for every manuscript target, including constant targets. -/
theorem eventually_measureReal_normalizedPhysicalShell_empiricalTargetRidge_lower_allTargets
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K < lambda)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let upper := 3 * Real.sqrt (r : ℝ) * scale * (Real.log (n : ℝ)) ^ (2 * K)
      let rho := 1 / (4 * (1 +
        target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius r upper) ^ 2)
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      0 < rho ∧
      1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
        4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
        (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
        μ.real {z : InitializationCoordinate n r → ℝ |
          ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
            rho * ‖f‖ ^ 2 ≤ inner ℝ
              (normalizedOutputFeatureCovariance (decodeInitialization z).1
                (simultaneousStep (decodeInitialization z).2
                  (populationGradient (decodeInitialization z).1
                    (decodeInitialization z).2 target.eval) (etaKick n r scale)) f) f} := by
  filter_upwards [eventually_normalizedPhysicalShell_analyticNet_safeParametrixHalfBudget
    hR hD hKgap hlambda target htarget Dnet, eventually_ge_atTop 2] with n hn hn2
  dsimp only at hn ⊢
  rcases hn with ⟨hr, hlower, hupper, hscale, hcutoff, hp, hb⟩
  let r := logarithmicHiddenRank R n
  let scale := (Real.log (n : ℝ)) ^ lambda
  let δ := logarithmicTailTolerance n D
  let B := fullEntryGaussianTrainableThreshold n r δ
  let W := fullEntryGaussianOuterThreshold n r δ
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  let L := analyticCurveNetPolynomialGridParameter 40 n
  let step := postKickMixedAnalyticCurveCanonicalStep target n r L B B W B scale
  let epsilon := postKickMixedRenewalHoeffdingAccuracy n
  have hB : 0 ≤ B := by dsimp only [B, fullEntryGaussianTrainableThreshold]; positivity
  have hW : 0 ≤ W := by dsimp only [W, fullEntryGaussianOuterThreshold]; positivity
  have hL : 0 < L := analyticCurveNetPolynomialGridParameter_pos (by norm_num) hn2
  have hstep : 0 < step := postKickMixedAnalyticCurveCanonicalStep_pos target hB hB hW hB hL
  have hepsilon : 0 ≤ epsilon := by
    dsimp only [epsilon, postKickMixedRenewalHoeffdingAccuracy]; positivity
  have hN : 0 < n ^ 25 - 1 := by
    have : 1 < n ^ 25 := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hreach := postKickMixedAnalyticCurve_newRadius_le_canonicalStep_mul
    (n := n) (r := r) (B := B) (A := B) (W := W) (H := B) (expansion := scale) target hL
  refine ⟨?_, hp.trans (measureReal_mono ?_)⟩
  · have hrad := target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius_nonneg
      (logarithmicHiddenRank R n) hupper
    positivity
  · intro z hz
    rcases hb z hz with ⟨hshell, hnet, hhalf⟩
    intro f hf
    exact target.quadratic_lower_on_targetL2Subspace_of_analyticCurveNet_halfBudget_radius_allTargets
      (show n ≠ 0 by omega) hr hN scale hB hB hW hB hstep hepsilon
      hlower hupper hscale hcutoff hreach hnet hshell.1 hshell.2.1 hhalf f hf

/-- The actual common shell/net event supplies a quantitative empirical
ridge on the target subspace, with a deterministic positive radius-based
constant and the complete previously calibrated probability charge. -/
theorem eventually_measureReal_normalizedPhysicalShell_empiricalTargetRidge_lower
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K < lambda)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy) (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let upper := 3 * Real.sqrt (r : ℝ) * scale * (Real.log (n : ℝ)) ^ (2 * K)
      let rho := 1 / (4 * (1 +
        target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius r upper) ^ 2)
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      0 < rho ∧
      1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
        4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
        (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
        μ.real {z : InitializationCoordinate n r → ℝ |
          ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
            rho * ‖f‖ ^ 2 ≤ inner ℝ
              (normalizedOutputFeatureCovariance (decodeInitialization z).1
                (simultaneousStep (decodeInitialization z).2
                  (populationGradient (decodeInitialization z).1
                    (decodeInitialization z).2 target.eval) (etaKick n r scale)) f) f} := by
  clear hcenteredEnergy
  exact eventually_measureReal_normalizedPhysicalShell_empiricalTargetRidge_lower_allTargets
    hR hD hKgap hlambda target htarget Dnet

/-- Absorb the fixed target-dependent norm-radius coefficient into one
additional logarithmic power. The normalized ridge rate is uniform in rank. -/
theorem eventually_normalizedShell_radiusRidge_ge_logPower
    (target : RealTrigPolynomial) {K lambda : ℝ} (hK : 0 ≤ K) (hlambda : 0 ≤ lambda) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≠ 0 →
      (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1)) ≤
        1 / (4 * (1 + target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius r
          (3 * Real.sqrt (r : ℝ) * (Real.log (n : ℝ)) ^ lambda *
            (Real.log (n : ℝ)) ^ (2 * K))) ^ 2) := by
  let C : ℝ := 12 / Real.sqrt (6 * Real.pi) *
    (1 + Real.sqrt target.centeredTargetL2Energy⁻¹ *
      (|target.cosine 0| + target.coefficientSum))
  have hC : 0 ≤ C := by
    have hcoeff := target.coefficientSum_nonneg
    dsimp only [C]
    positivity
  have hsmall := eventually_const_mul_log_rpow_le_log_rpow
    (4 * (1 + C) ^ 2) (2 * (lambda + 2 * K)) (2 * lambda + 4 * K + 1) (by linarith)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hsmall, hlog] with n hs hell
  change 1 ≤ Real.log (n : ℝ) at hell
  have hellpos : 0 < Real.log (n : ℝ) := by linarith
  have hone : 1 ≤ (Real.log (n : ℝ)) ^ (lambda + 2 * K) :=
    Real.one_le_rpow hell (by linarith)
  have hnorm : 1 + C * (Real.log (n : ℝ)) ^ (lambda + 2 * K) ≤
      (1 + C) * (Real.log (n : ℝ)) ^ (lambda + 2 * K) := by nlinarith
  have hsquare : ((Real.log (n : ℝ)) ^ (lambda + 2 * K)) ^ 2 =
      (Real.log (n : ℝ)) ^ (2 * (lambda + 2 * K)) := by
    rw [pow_two, ← Real.rpow_add hellpos]
    congr 1
    ring
  have hden : 4 * (1 + C * (Real.log (n : ℝ)) ^ (lambda + 2 * K)) ^ 2 ≤
      (Real.log (n : ℝ)) ^ (2 * lambda + 4 * K + 1) := by
    calc
      _ ≤ 4 * ((1 + C) * (Real.log (n : ℝ)) ^ (lambda + 2 * K)) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm 2) (by norm_num)
      _ = 4 * (1 + C) ^ 2 * (Real.log (n : ℝ)) ^ (2 * (lambda + 2 * K)) := by
        rw [mul_pow, hsquare]
        ring
      _ ≤ _ := hs
  intro r hr
  rw [target.initializationPostFirstKickTargetHardCutoffParametrixNormRadius_normalizedShell
    hr, mul_assoc C, ← Real.rpow_add hellpos, Real.rpow_neg hellpos.le, ← one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

/-- Every unit-norm manuscript target has the actual inverse-log ridge,
without an extra centered-energy or nonconstant-target premise. -/
theorem eventually_measureReal_normalizedPhysicalShell_empiricalTargetLogRidge_lower_allTargets
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K < lambda)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
        4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
        (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
        μ.real {z : InitializationCoordinate n r → ℝ |
          ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
            rho * ‖f‖ ^ 2 ≤ inner ℝ
              (normalizedOutputFeatureCovariance (decodeInitialization z).1
                (simultaneousStep (decodeInitialization z).2
                  (populationGradient (decodeInitialization z).1
                    (decodeInitialization z).2 target.eval) (etaKick n r scale)) f) f} := by
  have hK : 0 ≤ K := by linarith
  have hlambda0 : 0 ≤ lambda := by linarith
  have hprob := eventually_measureReal_normalizedPhysicalShell_empiricalTargetRidge_lower_allTargets
    hR hD hKgap hlambda target htarget Dnet
  have hrate := eventually_normalizedShell_radiusRidge_ge_logPower target hK hlambda0
  have hrank := (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
    (eventually_ge_atTop (1 : ℕ))
  filter_upwards [hprob, hrate, hrank] with n hp hr hs
  dsimp only at hp ⊢
  apply hp.2.trans (measureReal_mono ?_)
  intro z hz f hf
  exact (mul_le_mul_of_nonneg_right (hr (logarithmicHiddenRank R n) (by omega))
    (sq_nonneg ‖f‖)).trans (hz f hf)

/-- The actual first-kick target covariance has the explicit inverse-log
ridge rate, with the fully supplied shell/net probability bound. -/
theorem eventually_measureReal_normalizedPhysicalShell_empiricalTargetLogRidge_lower
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K < lambda)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy) (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      1 - (((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
        4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
        (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) ≤
        μ.real {z : InitializationCoordinate n r → ℝ |
          ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
            rho * ‖f‖ ^ 2 ≤ inner ℝ
              (normalizedOutputFeatureCovariance (decodeInitialization z).1
                (simultaneousStep (decodeInitialization z).2
                  (populationGradient (decodeInitialization z).1
                    (decodeInitialization z).2 target.eval) (etaKick n r scale)) f) f} := by
  clear hcenteredEnergy
  exact eventually_measureReal_normalizedPhysicalShell_empiricalTargetLogRidge_lower_allTargets
    hR hD hKgap hlambda target htarget Dnet

/-- The first-loss cap and actual all-target ridge hold on one initialization
event, at the same kick scale, with their proved failure charges added. -/
theorem eventually_measureReal_firstLoss_and_empiricalTargetLogRidge_lower
    {R D K lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (hKgap : (D + 1) / 3 + 3 / 8 < 2 * K) (hlambda : 10 * K < lambda)
    (hlambdaFirst : 2 * (((D + 1) + 5) / 3 + 3 / 4) + 2 ≤ lambda)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (Dnet : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let scale := (Real.log (n : ℝ)) ^ lambda
      let rho := (Real.log (n : ℝ)) ^ (-(2 * lambda + 4 * K + 1))
      let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
      1 - ((((200 * (D + 20) + 4) * logarithmicTailTolerance n D +
        4 * ((n : ℝ) ^ D)⁻¹ + 10 * logarithmicTailTolerance n (D + 1)) +
        (logarithmicTailTolerance n D + Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))) +
        2 * logarithmicTailTolerance n D) ≤
        μ.real {z : InitializationCoordinate n r → ℝ |
          (∀ etaInfinity,
            initializedMMNNPostEntryLoss target (etaKick n r scale) etaInfinity z 0 ≤ 2) ∧
          ∀ f : Lp ℝ 2 normalizedIntervalMeasure, f ∈ target.targetL2Subspace →
            rho * ‖f‖ ^ 2 ≤ inner ℝ
              (normalizedOutputFeatureCovariance (decodeInitialization z).1
                (simultaneousStep (decodeInitialization z).2
                  (populationGradient (decodeInitialization z).1
                    (decodeInitialization z).2 target.eval) (etaKick n r scale)) f) f} := by
  have hridge :=
    eventually_measureReal_normalizedPhysicalShell_empiricalTargetLogRidge_lower_allTargets
      hR hD hKgap hlambda target htarget Dnet
  have hloss := eventually_exists_paperScheduledFirstUpdateLoss_le_two_event_of_largeKickExponent
    target htarget hR hD.le Dnet hlambdaFirst
  filter_upwards [hridge, hloss] with n hn hfirst
  dsimp only at hn hfirst ⊢
  rcases hfirst with ⟨good, hgood, hcap⟩
  let μ : Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
    initializationProbabilitySpace n (logarithmicHiddenRank R n)
  let bad : Set (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ) :=
    {z | ∃ etaInfinity, 2 < initializedMMNNPostEntryLoss target
      (etaKick n (logarithmicHiddenRank R n) ((Real.log (n : ℝ)) ^ lambda)) etaInfinity z 0}
  have hbad : μ.real bad ≤ 2 * logarithmicTailTolerance n D := by
    apply (measureReal_mono (show bad ⊆ goodᶜ from ?_)).trans hgood
    rintro z ⟨etaInfinity, hz⟩ hzg
    exact (not_lt_of_ge (hcap etaInfinity z hzg)) hz
  have hinter := measureReal_inter_compl_lower_of_measure_le μ _ bad hn hbad
  apply le_trans ?_ (hinter.trans (measureReal_mono ?_))
  · linarith
  · intro z hz
    refine ⟨?_, hz.1⟩
    intro etaInfinity
    exact le_of_not_gt (fun h ↦ hz.2 ⟨etaInfinity, h⟩)

end

#print axioms eventually_measureReal_firstLoss_and_empiricalTargetLogRidge_lower
#print axioms eventually_measureReal_normalizedPhysicalShell_empiricalTargetRidge_lower_allTargets
#print axioms eventually_measureReal_normalizedPhysicalShell_empiricalTargetLogRidge_lower_allTargets
#print axioms eventually_normalizedShell_radiusRidge_ge_logPower
#print axioms eventually_measureReal_normalizedPhysicalShell_empiricalTargetLogRidge_lower
#print axioms eventually_measureReal_normalizedPhysicalShell_empiricalTargetRidge_lower
#print axioms eventually_normalizedPhysicalShell_analyticNet_safeParametrixHalfBudget
#print axioms eventually_normalizedPhysicalShell_analyticNet_safeParametrixLogBudget
#print axioms eventually_normalizedPhysicalShell_analyticNet_safeParametrixBudget
#print axioms eventually_normalizedRefinedPhysicalShell_safeBasisDefects
#print axioms eventually_normalizedRefinedPhysicalShell_basisDefects_le_logRate
#print axioms measureReal_postFirstKickPhysicalSecondDerivativeCorrectionTailEvent_le_of_exactKickH10
#print axioms eventually_measureReal_refinedSecondDerivativeGoodEvent_compl_le_exactKickH10Schedule
#print axioms eventually_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_logPower
#print axioms eventually_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_normalizedEnvelope
#print axioms eventually_initializationPostFirstKickExactKickPhysicalDerivativeShellGoodEvent_normalizedShell
#print axioms eventually_measureReal_normalizedRefinedPhysicalParametrixShell_lower

end MMNNTrain
