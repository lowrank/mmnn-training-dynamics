import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickDeterministicAnalyticCurveBridge
import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCurveGridBridge

/-!
# Covering the literal initialized post-kick curve

Full entry bounds every raw Taylor coefficient of the literal post-kick
analytic curve.  The constructive coefficient grid can therefore be applied
directly, producing a deterministic polynomial center uniformly close to the
sample-adaptive hidden curve on the physical source interval.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- A single scalar radius controlling every raw Taylor coefficient of the
literal post-kick analytic curve. -/
def initializationPostFirstKickAnalyticTaylorCoefficientRadius
    (n r : ℕ) (B A W H : ℝ) (target : RealTrigPolynomial)
    (expansion : ℝ) : ℝ :=
  let P := postFirstKickHiddenWeightCoordinateUpper
    n r B A W H target expansion
  max (((n : ℝ) + 1) * P)
    (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) * (r : ℝ) * P ^ 2))

/-- Every coordinate of every finite Taylor jet lies in the explicit
coefficient box on full entry. -/
theorem fullEntryEvent_initializationPostFirstKickAnalyticTaylorCoefficient_abs_le
    {n r : ℕ} (d : ℕ) (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    (k : Fin (d + 1)) (i : Fin r) :
    |iteratedDerivWithin k.1
        (analyticSineCurve
          (initializationPostFirstKickAnalyticCenter target expansion z)
          (initializationPostFirstKickAnalyticColumn target expansion z)
          (initializationPostFirstKickAnalyticFrequency z)
          (initializationPostFirstKickAnalyticPhase z))
        (Icc (-1 : ℝ) 1) (-1) i| ≤
      initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion := by
  let c := initializationPostFirstKickAnalyticCenter target expansion z
  let a := initializationPostFirstKickAnalyticColumn target expansion z
  let omega := initializationPostFirstKickAnalyticFrequency z
  let beta := initializationPostFirstKickAnalyticPhase z
  let P := postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  let R := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  have homega : ∀ j, |omega j| ≤ 1 :=
    fullEntryEvent_initializationPostFirstKickAnalyticFrequency_abs_le_one
      B A W H z hz
  have hfrob : analyticSineColumnFrobeniusNorm a ≤
      Real.sqrt ((n : ℝ) * (r : ℝ) * P ^ 2) :=
    fullEntryEvent_initializationPostFirstKickAnalyticColumn_frobenius_le
      B A W H hB hA hW hH z hz target expansion
  by_cases hk : k.1 = 0
  · simp only [hk, iteratedDerivWithin_zero]
    have hcurve := fullEntryEvent_initializationPostFirstKickHiddenCurve_apply_abs_le
      B A W H hB hA hW hH z hz target expansion (-1) i
    rw [initializationPostFirstKickHiddenCurveContinuousMap_eq_analyticSineCurve]
      at hcurve
    exact hcurve.trans (le_max_left _ _)
  · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk
    have hcont : ContDiff ℝ k.1 (analyticSineCurve c a omega beta) :=
      contDiff_analyticSineCurve k.1 c a omega beta
    rw [iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by norm_num)) hcont.contDiffAt (by norm_num)]
    calc
      |iteratedDeriv k.1 (analyticSineCurve c a omega beta) (-1) i| =
          ‖iteratedDeriv k.1 (analyticSineCurve c a omega beta) (-1) i‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ‖iteratedDeriv k.1 (analyticSineCurve c a omega beta) (-1)‖ :=
        PiLp.norm_apply_le _ i
      _ ≤ Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a :=
        norm_iteratedDeriv_analyticSineCurve_le_sqrt_card_mul_frobenius
          k.1 hkpos c a omega beta homega (-1)
      _ ≤ Real.sqrt (n : ℝ) *
          Real.sqrt ((n : ℝ) * (r : ℝ) * P ^ 2) := by
        gcongr
      _ ≤ R := le_max_right _ _

/-- The literal adaptive post-kick curve is uniformly covered by one member
of the deterministic raw-Taylor coefficient grid. -/
theorem fullEntryEvent_exists_analyticTaylorCoefficientGridCurve_close
    {n r : ℕ} (d L : ℕ) (B A W H : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {step : ℝ} (hstep : 0 < step)
    (hreach : 2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L) :
    ∃ u : analyticCoefficientGridIndex (r * (d + 1)) L,
      ∀ x ∈ Icc (-1 : ℝ) 1,
        ∀ i : Fin r,
        |initializationPostFirstKickHiddenCurveContinuousMap
            target expansion z x i -
          analyticTaylorCoefficientGridCurve r d L
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B A W H target expansion) step u x i| ≤
        (Real.sqrt (n : ℝ) *
            analyticSineColumnFrobeniusNorm
              (initializationPostFirstKickAnalyticColumn target expansion z)) *
              2 ^ (d + 1) / d.factorial +
          (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
            (Real.sqrt r * (Real.sqrt (r * (d + 1) : ℕ) * step)) := by
  let c := initializationPostFirstKickAnalyticCenter target expansion z
  let a := initializationPostFirstKickAnalyticColumn target expansion z
  let omega := initializationPostFirstKickAnalyticFrequency z
  let beta := initializationPostFirstKickAnalyticPhase z
  obtain ⟨u, hu⟩ := exists_analyticTaylorCoefficientGridCurve_uniform_approximation
    d L c a omega beta
      (fullEntryEvent_initializationPostFirstKickAnalyticFrequency_abs_le_one
        B A W H z hz)
      hstep hreach
      (fullEntryEvent_initializationPostFirstKickAnalyticTaylorCoefficient_abs_le
        d B A W H hB hA hW hH z hz target expansion)
  refine ⟨u, ?_⟩
  intro x hx i
  rw [initializationPostFirstKickHiddenCurveContinuousMap_eq_analyticSineCurve]
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le
    (analyticSineCurve c a omega beta x -
      analyticTaylorCoefficientGridCurve r d L
        (initializationPostFirstKickAnalyticTaylorCoefficientRadius
          n r B A W H target expansion) step u x) i).trans (hu x hx)

end

end MMNNTrain
