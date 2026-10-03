import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickExactKickPhysicalShell
import MMNNTrain.Dynamics.StoppedPath.InitializedRunScalarContinuity
import Mathlib.MeasureTheory.Function.Floor

/-!
## Mathematical correspondence

Role: Complete main theorem.
Mathematical content: For each confidence and accuracy exponent, target-independent schedules give
actual GD first hitting with high probability, entry loss at most two, and pre-hit geometric decay.
Lean entry: `finiteWidthFirstHitting`, `sourceFiniteWidthLossMinimum_le_of_mem`.
Manuscript references (secondary): `thm: main`, `eq: main hitting conclusion`, `eq: main geometric
conclusion`, `eq: main explicit horizon`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Manuscript finite-width first hitting

This owner reindexes the verified actual-initialization stopped certificate
at the manuscript's source iterate one. The analytic and deterministic
estimates are reused from their existing owners.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

/-- The manuscript event, including the absolute entry cap, least hit after
the first update, geometric prefix, and explicit ceiling horizon. -/
def sourceFiniteWidthFirstHittingEvent {n r : ℕ} (target : RealTrigPolynomial)
    (kick late mu epsilon : ℝ) (horizon : ℕ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | let loss := (initializedPopulationGradientRun target kick late z).lossTrace
    loss 1 ≤ 2 ∧ ∃ tau : ℕ,
      1 ≤ tau ∧ tau ≤ horizon ∧
      tau ≤ 1 + ⌈(4 / (late * ((n : ℝ) * mu))) * Real.log (2 * loss 1 / epsilon)⌉₊ ∧
      loss tau ≤ epsilon ∧
      (∀ m, 1 ≤ m → m < tau → epsilon < loss m) ∧
      (∀ m, 1 ≤ m → m ≤ tau → loss m ≤
        Real.exp (-(late * ((n : ℝ) * mu) / 2) * ((m - 1 : ℕ) : ℝ)) * loss 1)}

/-- The full headline event is measurable under the actual product law:
its scalar losses are continuous, and all time quantifiers are countable. -/
theorem measurableSet_sourceFiniteWidthFirstHittingEvent {n r : ℕ}
    (target : RealTrigPolynomial) (kick late mu epsilon : ℝ) (horizon : ℕ) :
    MeasurableSet (sourceFiniteWidthFirstHittingEvent (n := n) (r := r)
      target kick late mu epsilon horizon) := by
  let loss := fun (m : ℕ) (z : InitializationCoordinate n r → ℝ) ↦
    (initializedPopulationGradientRun target kick late z).lossTrace m
  have hl : ∀ m, Measurable (loss m) := fun m ↦
    (continuous_initializedPopulationGradientRun_lossTrace target kick late m).measurable
  have harg : Measurable (fun z ↦ (4 / (late * ((n : ℝ) * mu))) *
      Real.log (2 * loss 1 z / epsilon)) :=
    measurable_const.mul (((measurable_const.mul (hl 1)).div_const epsilon).log)
  have hceil : Measurable (fun z ↦ 1 + ⌈(4 / (late * ((n : ℝ) * mu))) *
      Real.log (2 * loss 1 z / epsilon)⌉₊) := measurable_const.add harg.nat_ceil
  have hs : ∀ tau : ℕ, MeasurableSet {z | 1 ≤ tau ∧ tau ≤ horizon ∧
      tau ≤ 1 + ⌈(4 / (late * ((n : ℝ) * mu))) * Real.log (2 * loss 1 z / epsilon)⌉₊ ∧
      loss tau z ≤ epsilon ∧
      (∀ m, 1 ≤ m → m < tau → epsilon < loss m z) ∧
      (∀ m, 1 ≤ m → m ≤ tau → loss m z ≤
        Real.exp (-(late * ((n : ℝ) * mu) / 2) * ((m - 1 : ℕ) : ℝ)) * loss 1 z)} := by
    intro tau
    by_cases h1 : 1 ≤ tau
    · by_cases hN : tau ≤ horizon
      · have hb : MeasurableSet {z | ∀ m, 1 ≤ m → m < tau → epsilon < loss m z} := by
          simpa only [Set.ofPred_forall] using MeasurableSet.iInter (fun m ↦
            MeasurableSet.iInter (fun (_ : 1 ≤ m) ↦
              MeasurableSet.iInter (fun (_ : m < tau) ↦
                measurableSet_lt measurable_const (hl m))))
        have hg : MeasurableSet {z | ∀ m, 1 ≤ m → m ≤ tau → loss m z ≤
            Real.exp (-(late * ((n : ℝ) * mu) / 2) * ((m - 1 : ℕ) : ℝ)) * loss 1 z} := by
          simpa only [Set.ofPred_forall, Pi.mul_apply] using MeasurableSet.iInter (fun m ↦
            MeasurableSet.iInter (fun (_ : 1 ≤ m) ↦
              MeasurableSet.iInter (fun (_ : m ≤ tau) ↦
                measurableSet_le (hl m) (measurable_const.mul (hl 1)))))
        simpa only [h1, hN, true_and, Set.ofPred_and] using
          (measurableSet_le measurable_const hceil).inter
            ((measurableSet_le (hl tau) measurable_const).inter (hb.inter hg))
      · simp [hN]
    · simp [h1]
  simpa only [sourceFiniteWidthFirstHittingEvent, Set.ofPred_and, Set.ofPred_exists] using
    (measurableSet_le (hl 1) measurable_const).inter (MeasurableSet.iUnion hs)

#print axioms measurableSet_sourceFiniteWidthFirstHittingEvent

/-- The literal finite minimum in the manuscript's hitting conclusion,
including source iterate zero. The range is always nonempty. -/
def sourceFiniteWidthLossMinimum {n r : ℕ} (target : RealTrigPolynomial)
    (kick late : ℝ) (horizon : ℕ) (z : InitializationCoordinate n r → ℝ) : ℝ := by
  classical
  let losses := (Finset.range (horizon + 1)).image
    (initializedPopulationGradientRun target kick late z).lossTrace
  exact losses.min' (Finset.Nonempty.image
    (Finset.nonempty_range_add_one (n := horizon)) _)

/-- The least-hit event implies exactly the finite-minimum inequality
`eq: main hitting conclusion`, not just a terminal-loss estimate. -/
theorem sourceFiniteWidthLossMinimum_le_of_mem {n r : ℕ}
    (target : RealTrigPolynomial) (kick late mu epsilon : ℝ) (horizon : ℕ)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ sourceFiniteWidthFirstHittingEvent target kick late mu epsilon horizon) :
    sourceFiniteWidthLossMinimum target kick late horizon z ≤ epsilon := by
  classical
  rcases hz with ⟨_, tau, _, htau, _, hhit, _, _⟩
  unfold sourceFiniteWidthLossMinimum
  exact (Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨tau, Finset.mem_range.mpr (Nat.lt_succ_of_le htau), rfl⟩)).trans hhit

#print axioms sourceFiniteWidthLossMinimum_le_of_mem

/-- The least post-entry hit is the least source hit at or after iterate one.
The source-index reserve comes from the selected scalar horizon ledger. -/
theorem mem_sourceFiniteWidthFirstHittingEvent_of_postEntry
    {n r : ℕ} (target : RealTrigPolynomial) (kick late mu epsilon : ℝ)
    (horizon : ℕ) (z : InitializationCoordinate n r → ℝ)
    (hentry : initializedMMNNPostEntryLoss target kick late z 0 ≤ 2)
    (h : ∃ tau : ℕ,
      tau ≤ paperHorizon (initializedMMNNPostEntryLoss target kick late z 0) epsilon
        (late * ((n : ℝ) * mu) / 2) ∧
      tau + 1 ≤ horizon ∧
      initializedMMNNPostEntryLoss target kick late z tau ≤ epsilon ∧
      (∀ t < tau, epsilon < initializedMMNNPostEntryLoss target kick late z t) ∧
      (∀ t ≤ tau, initializedMMNNPostEntryLoss target kick late z t ≤
        Real.exp (-(late * ((n : ℝ) * mu) / 2) * (t : ℝ)) *
          initializedMMNNPostEntryLoss target kick late z 0)) :
    z ∈ sourceFiniteWidthFirstHittingEvent target kick late mu epsilon horizon := by
  rcases h with ⟨t, ht, hsource, hhit, hbefore, hgeo⟩
  have hceiling : paperHorizon (initializedMMNNPostEntryLoss target kick late z 0)
      epsilon (late * ((n : ℝ) * mu) / 2) =
      ⌈(4 / (late * ((n : ℝ) * mu))) * Real.log
        (2 * initializedMMNNPostEntryLoss target kick late z 0 / epsilon)⌉₊ := by
    unfold paperHorizon
    rw [div_div_eq_mul_div]
    norm_num
  change (initializedPopulationGradientRun target kick late z).lossTrace 1 ≤ 2 ∧ _
  refine ⟨hentry, t + 1, by omega, hsource, ?_, hhit, ?_, ?_⟩
  · rw [hceiling] at ht
    simpa only [initializedMMNNPostEntryLoss, ScheduledMMNNRun.postEntryLossTrace,
      zero_add, Nat.succ_eq_add_one, Nat.add_comm] using Nat.succ_le_succ ht
  · intro m hm hmt
    have hindex : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hb := hbefore (m - 1) (by omega)
    simpa only [initializedMMNNPostEntryLoss, ScheduledMMNNRun.postEntryLossTrace,
      hindex] using hb
  · intro m hm hmt
    have hindex : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hg := hgeo (m - 1) (by omega)
    simpa only [initializedMMNNPostEntryLoss, ScheduledMMNNRun.postEntryLossTrace,
      hindex, zero_add] using hg

#print axioms mem_sourceFiniteWidthFirstHittingEvent_of_postEntry

/-- The actual initialization probability bound in manuscript source indices,
with the geometric estimate stopped at the least hit. -/
theorem eventually_measureReal_sourceFiniteWidthFirstHittingEvent
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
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
      let mu := (Real.log (n : ℝ)) ^ (-(Q + lambda))
      1 - 19 * logarithmicTailTolerance n D ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          (sourceFiniteWidthFirstHittingEvent target kick late mu
            (logarithmicTailTolerance n zeta) (logarithmicHorizon n MT)) := by
  have h := eventually_measureReal_actualRun_selectedFirstHitGeometric_paperRate
    hD hzeta target htarget 1
  filter_upwards [h] with n hn
  dsimp only at hn ⊢
  refine hn.trans (measureReal_mono ?_)
  intro z hz
  exact mem_sourceFiniteWidthFirstHittingEvent_of_postEntry target _ _ _ _ _ z hz.1 hz.2

#print axioms eventually_measureReal_sourceFiniteWidthFirstHittingEvent

/-- Manuscript `thm: main`: the explicit positive exponents are selected before
the target, while only the eventual width threshold may depend on it.
The absolute entry cap is two and the failure constant is nineteen. -/
theorem finiteWidthFirstHitting
    {D zeta : ℝ} (hD : 0 < D) (hzeta : 0 < zeta) :
    let K : ℝ := (D + 1) + 2
    let lambda : ℝ := 20 * K + 6 * zeta + 10 * (D + 1) + 100
    let Q : ℝ := lambda + 4 * K + 1
    let R : ℝ := selectedRankExponent lambda Q lambda zeta (1 / 4)
    let Mη := selectedStepExponent lambda (1 / 4)
    let MT := selectedTimeExponent lambda Q lambda (1 / 4)
    0 < Q ∧ 0 < lambda ∧ 0 < R ∧ 0 < Mη ∧ 0 < MT ∧
    ∀ target : RealTrigPolynomial, populationNormSq target.eval = 1 →
      ∃ n0 : ℕ, 2 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
        let r := logarithmicHiddenRank R n
        let kick := etaKick n r ((Real.log (n : ℝ)) ^ lambda)
        let late := MMNNTrain.etaInfinity n Mη
        let mu := (Real.log (n : ℝ)) ^ (-(Q + lambda))
        1 - 19 * logarithmicTailTolerance n D ≤
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
            (sourceFiniteWidthFirstHittingEvent target kick late mu
              (logarithmicTailTolerance n zeta) (logarithmicHorizon n MT)) := by
  let K : ℝ := (D + 1) + 2
  let lambda : ℝ := 20 * K + 6 * zeta + 10 * (D + 1) + 100
  let Q : ℝ := lambda + 4 * K + 1
  have hK : 0 < K := by dsimp [K]; linarith
  have hlam : 0 < lambda := by dsimp [lambda]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨hQ, hlam, ?_, ?_, ?_, ?_⟩
  · dsimp only [selectedRankExponent]
    positivity
  · dsimp only [selectedStepExponent]
    positivity
  · exact selectedTimeExponent_pos hlam.le hQ hlam (by norm_num)
  · intro target htarget
    have h := eventually_measureReal_sourceFiniteWidthFirstHittingEvent hD hzeta target htarget
    rcases eventually_atTop.1 (h.and (eventually_ge_atTop (2 : ℕ))) with ⟨n0, hn0⟩
    refine ⟨n0, (hn0 n0 le_rfl).2, ?_⟩
    intro n hn
    exact (hn0 n hn).1

#print axioms finiteWidthFirstHitting

end

end MMNNTrain
