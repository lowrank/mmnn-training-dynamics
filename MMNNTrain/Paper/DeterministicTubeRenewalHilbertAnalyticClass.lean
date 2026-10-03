import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCurveGridBridge
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertGrid
import MMNNTrain.Dynamics.Schedules.ManuscriptExponentSchedule
import MMNNTrain.Dynamics.Schedules.LogarithmicHiddenRank
import MMNNTrain.Paper.RegularityBall
import MMNNTrain.Dynamics.StoppedPath.StoppedCandidateRegion
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickPointScoreSeparation
import MMNNTrain.Initialization.Fields.Score.InitializationInitialDeterministicAnalyticCurveGridCover
import MMNNTrain.Initialization.Trajectory.InitializationPostEntryCandidateBallAnalyticGridEnvelope
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetSchedule
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowEnergyChiSquareTail
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetNonneg
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
## Mathematical correspondence

Role: Paper-specific renewal proof step.
Mathematical content: Extends finite-grid Hilbert renewal estimates to deterministic analytic sine
curves with explicit approximation error.
Lean entry: `eventually_selectedTubeRenewalTubePopulationMargins`.
Manuscript references (secondary): `lem: deterministic tube renewal`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Uniform Hilbert renewal control on the manuscript analytic class

The fixed coefficient grid of radius `n^5` covers every unit-frequency sine
curve whose center-plus-Frobenius budget is at most `n^4`.  The existing
finite-grid Hilbert event and row-energy cap then give one estimate uniform
over the entire deterministic class.  Taylor and coefficient-quantization
errors remain explicit; no shell membership is inferred here.
-/

namespace MMNNTrain

open Filter Set Topology MeasureTheory

noncomputable section

/-- Explicit uniform error for approximating an ambient analytic sine curve
by the fixed degree-`d` coefficient grid of mesh `step`. -/
def analyticSineAmbientGridApproximationError
    (n r d : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin r)) (step : ℝ) : ℝ :=
  (Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a) *
      2 ^ (d + 1) / d.factorial +
    (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
      (Real.sqrt r * (Real.sqrt (r * (d + 1) : ℕ) * step))

theorem continuous_analyticSineCurveCoordinateFunction
    {n r : ℕ} (c : EuclideanSpace ℝ (Fin r))
    (a : Fin n → EuclideanSpace ℝ (Fin r)) (omega beta : Fin n → ℝ) :
    Continuous (fun t i ↦ analyticSineCurve c a omega beta t i) := by
  have hcurve : Continuous (analyticSineCurve c a omega beta) :=
    (contDiff_analyticSineCurve 0 c a omega beta).continuous
  apply continuous_pi
  intro i
  exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin r ↦ ℝ) i).comp hcurve

/-- The manuscript `C_an(4)` budget bounds every coordinate of every raw
Taylor coefficient by the fixed coefficient-box radius `n^5`.  The order-zero
case uses the pointwise sine envelope; positive orders use the existing
all-order derivative estimate. -/
private theorem abs_iteratedDerivWithin_analyticSineCurve_apply_le_of_ambientBudget
    {n r d : ℕ} (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin r))
    (a : Fin n → EuclideanSpace ℝ (Fin r))
    (omega beta : Fin n → ℝ) (homega : ∀ j, |omega j| ≤ 1)
    (hbudget : ‖c‖ + analyticSineColumnFrobeniusNorm a ≤ (n : ℝ) ^ 4)
    (k : Fin (d + 1)) (i : Fin r) :
    |iteratedDerivWithin k.1 (analyticSineCurve c a omega beta)
        (Icc (-1 : ℝ) 1) (-1) i| ≤ (n : ℝ) ^ 5 := by
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hnreal)
  have hFnonneg : 0 ≤ analyticSineColumnFrobeniusNorm a := by
    unfold analyticSineColumnFrobeniusNorm
    positivity
  have hFbudget : analyticSineColumnFrobeniusNorm a ≤ (n : ℝ) ^ 4 := by
    linarith [hbudget, norm_nonneg c]
  by_cases hk : k.1 = 0
  · simp only [hk, iteratedDerivWithin_zero]
    have hcoordinate :
        |analyticSineCurve c a omega beta (-1) i| ≤
          ‖analyticSineCurve c a omega beta (-1)‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ i
    calc
      |analyticSineCurve c a omega beta (-1) i| ≤
          ‖analyticSineCurve c a omega beta (-1)‖ := hcoordinate
      _ ≤ ‖c‖ + Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a :=
        norm_analyticSineCurve_le_center_add_sqrt_card_mul_frobenius
          c a omega beta (-1)
      _ ≤ ‖c‖ + (n : ℝ) * analyticSineColumnFrobeniusNorm a := by
        gcongr
      _ ≤ (n : ℝ) *
          (‖c‖ + analyticSineColumnFrobeniusNorm a) := by
        nlinarith [mul_nonneg ((show 0 ≤ (n : ℝ) - 1 by linarith))
          (norm_nonneg c)]
      _ ≤ (n : ℝ) * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = (n : ℝ) ^ 5 := by ring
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
      _ ≤ (n : ℝ) * analyticSineColumnFrobeniusNorm a :=
        mul_le_mul_of_nonneg_right hsqrt hFnonneg
      _ ≤ (n : ℝ) * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hFbudget (by positivity)
      _ = (n : ℝ) ^ 5 := by ring

/-- A single fixed radius-`n^5` Taylor grid controls every pair in the
manuscript ambient analytic class.  The event and row cap are independent of
the chosen curves, so this is the uniform-over-class bridge used before any
adaptive substitution.  The displayed error is exactly the Taylor remainder
plus the finite coefficient-grid quantization error. -/
theorem norm_sum_hilbertRenewal_le_of_analyticSineAmbientClass
    {n r d L : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (step x : ℝ) (hstep : 0 < step)
    (hreach : 2 * (n : ℝ) ^ 5 ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hrowGood : z ∈ initializationOuterRowFourthConcreteGoodEvent n r)
    (hgridGood : z ∉ initializationPostKickAnalyticTaylorGridHilbertBadEvent
      n r d L ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) step x)
    (cNew cOld : EuclideanSpace ℝ (Fin r))
    (aNew aOld : Fin n → EuclideanSpace ℝ (Fin r))
    (omegaNew omegaOld betaNew betaOld : Fin n → ℝ)
    (hfreqNew : ∀ j, |omegaNew j| ≤ 1)
    (hfreqOld : ∀ j, |omegaOld j| ≤ 1)
    (hbudgetNew : ‖cNew‖ + analyticSineColumnFrobeniusNorm aNew ≤ (n : ℝ) ^ 4)
    (hbudgetOld : ‖cOld‖ + analyticSineColumnFrobeniusNorm aOld ≤ (n : ℝ) ^ 4) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i)
        (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i)
        (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
        (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)
        (initializationOuterFeatureMatrix n r z k)‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) *
          (analyticSineAmbientGridApproximationError n r d aNew step +
            analyticSineAmbientGridApproximationError n r d aOld step) := by
  let R : ℝ := (n : ℝ) ^ 5
  let Theta : ℝ → Fin r → ℝ := fun t i ↦
    analyticSineCurve cNew aNew omegaNew betaNew t i
  let Psi : ℝ → Fin r → ℝ := fun t i ↦
    analyticSineCurve cOld aOld omegaOld betaOld t i
  let rows : Fin n → ℝ × (Fin r → ℝ) := initializationOuterFeatureMatrix n r z
  have hnewCoefficients : ∀ k : Fin (d + 1), ∀ i : Fin r,
      |iteratedDerivWithin k.1 (analyticSineCurve cNew aNew omegaNew betaNew)
        (Icc (-1 : ℝ) 1) (-1) i| ≤ R := by
    intro k i
    exact abs_iteratedDerivWithin_analyticSineCurve_apply_le_of_ambientBudget
      hn cNew aNew omegaNew betaNew hfreqNew hbudgetNew k i
  have holdCoefficients : ∀ k : Fin (d + 1), ∀ i : Fin r,
      |iteratedDerivWithin k.1 (analyticSineCurve cOld aOld omegaOld betaOld)
        (Icc (-1 : ℝ) 1) (-1) i| ≤ R := by
    intro k i
    exact abs_iteratedDerivWithin_analyticSineCurve_apply_le_of_ambientBudget
      hn cOld aOld omegaOld betaOld hfreqOld hbudgetOld k i
  obtain ⟨u, hu⟩ := exists_analyticTaylorCoefficientGridCurve_uniform_approximation
    (n := n) (r := r) d L cNew aNew omegaNew betaNew hfreqNew hstep
    (by simpa [R] using hreach) hnewCoefficients
  obtain ⟨v, hv⟩ := exists_analyticTaylorCoefficientGridCurve_uniform_approximation
    (n := n) (r := r) d L cOld aOld omegaOld betaOld hfreqOld hstep
    (by simpa [R] using hreach) holdCoefficients
  let deltaNew := analyticSineAmbientGridApproximationError n r d aNew step
  let deltaOld := analyticSineAmbientGridApproximationError n r d aOld step
  have hFNew : 0 ≤ analyticSineColumnFrobeniusNorm aNew := by
    unfold analyticSineColumnFrobeniusNorm
    positivity
  have hFOld : 0 ≤ analyticSineColumnFrobeniusNorm aOld := by
    unfold analyticSineColumnFrobeniusNorm
    positivity
  have hdeltaNew : 0 ≤ deltaNew := by
    dsimp [deltaNew, analyticSineAmbientGridApproximationError]
    positivity
  have hdeltaOld : 0 ≤ deltaOld := by
    dsimp [deltaOld, analyticSineAmbientGridApproximationError]
    positivity
  have hThetaClose : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ i,
      |Theta t i - postKickAnalyticTaylorCoefficientGrid r d L R step u t i| ≤
        deltaNew := by
    intro t ht i
    have hnorm := hu t ht
    change |analyticSineCurve cNew aNew omegaNew betaNew t i -
      analyticTaylorCoefficientGridCurve r d L R step u t i| ≤ deltaNew
    calc
      _ = ‖(analyticSineCurve cNew aNew omegaNew betaNew t -
          analyticTaylorCoefficientGridCurve r d L R step u t) i‖ := by
        rw [Real.norm_eq_abs]
        congr 1
      _ ≤ ‖analyticSineCurve cNew aNew omegaNew betaNew t -
          analyticTaylorCoefficientGridCurve r d L R step u t‖ :=
        PiLp.norm_apply_le _ i
      _ ≤ deltaNew := by
        simpa [deltaNew, analyticSineAmbientGridApproximationError] using hnorm
  have hPsiClose : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ i,
      |Psi t i - postKickAnalyticTaylorCoefficientGrid r d L R step v t i| ≤
        deltaOld := by
    intro t ht i
    have hnorm := hv t ht
    change |analyticSineCurve cOld aOld omegaOld betaOld t i -
      analyticTaylorCoefficientGridCurve r d L R step v t i| ≤ deltaOld
    calc
      _ = ‖(analyticSineCurve cOld aOld omegaOld betaOld t -
          analyticTaylorCoefficientGridCurve r d L R step v t) i‖ := by
        rw [Real.norm_eq_abs]
        congr 1
      _ ≤ ‖analyticSineCurve cOld aOld omegaOld betaOld t -
          analyticTaylorCoefficientGridCurve r d L R step v t‖ :=
        PiLp.norm_apply_le _ i
      _ ≤ deltaOld := by
        simpa [deltaOld, analyticSineAmbientGridApproximationError] using hnorm
  have hTheta : Continuous Theta := by
    simpa [Theta] using
      continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew
  have hPsi : Continuous Psi := by
    simpa [Psi] using
      continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld
  have hnotbad : rows ∉ postKickAnalyticTaylorGridHilbertBadEvent
      n r d L R R step x := by
    simpa [rows, R, initializationPostKickAnalyticTaylorGridHilbertBadEvent] using
      hgridGood
  have hweight : ∀ k : Fin n,
      ‖(WithLp.toLp 2 (rows k).2 : EuclideanSpace ℝ (Fin r))‖ ≤ 1 := by
    intro k
    have hnormSq :
        ‖(WithLp.toLp 2 (rows k).2 : EuclideanSpace ℝ (Fin r))‖ ^ 2 =
          ∑ i : Fin r, z (.outerWeight k i) ^ 2 := by
      simpa [rows, initializationOuterFeatureMatrix, initializationOuterFeatureRowPair,
        initializationOuterWeightRowVector] using
        EuclideanSpace.real_norm_sq_eq
          (WithLp.toLp 2 (rows k).2 : EuclideanSpace ℝ (Fin r))
    have hsq :
        ‖(WithLp.toLp 2 (rows k).2 : EuclideanSpace ℝ (Fin r))‖ ^ 2 ≤ 1 := by
      rw [hnormSq]
      exact hrowGood.1 k
    nlinarith [hsq,
      norm_nonneg (WithLp.toLp 2 (rows k).2 : EuclideanSpace ℝ (Fin r))]
  have htransfer :=
    norm_sum_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_le_of_grid_event_not_bad
      (n := n) (r := r) (d := d) (Lgrid := L) hr R R step x Theta Psi hTheta hPsi
      rows hnotbad u v hdeltaNew hdeltaOld
      (by simpa [Theta, R] using hThetaClose)
      (by simpa [Psi, R] using hPsiClose) hweight
  simpa [Theta, Psi, rows, R, deltaNew, deltaOld,
    analyticSineAmbientGridApproximationError] using htransfer

/-- Uniform uncentered renewal on the whole analytic class: one measurable
row/grid event controls every analytic curve pair whose old--new chords lie
in the shell interval and satisfy the two scalar margin checks. -/
theorem norm_sum_hilbertRenewal_le_of_analyticSineAmbientClass_of_chordBounds
    {n r d L : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (B A W H step x c U : ℝ) (hstep : 0 < step)
    (hreach : 2 * (n : ℝ) ^ 5 ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d L B A W H ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) step x)
    (hc : 0 < c)
    (hprefactor : U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * c ^ 2)
    (cNew cOld : EuclideanSpace ℝ (Fin r))
    (aNew aOld : Fin n → EuclideanSpace ℝ (Fin r))
    (omegaNew omegaOld betaNew betaOld : Fin n → ℝ)
    (hfreqNew : ∀ j, |omegaNew j| ≤ 1)
    (hfreqOld : ∀ j, |omegaOld j| ≤ 1)
    (hbudgetNew : ‖cNew‖ + analyticSineColumnFrobeniusNorm aNew ≤ (n : ℝ) ^ 4)
    (hbudgetOld : ‖cOld‖ + analyticSineColumnFrobeniusNorm aOld ≤ (n : ℝ) ^ 4)
    (hlower : ∀ xy : deterministicTubeRenewalSourceSquare,
      c ≤ Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ))
    (hupper : ∀ xy : deterministicTubeRenewalSourceSquare,
      Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) ≤ U) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i)
        (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i)
        (initializationOuterFeatureMatrix n r z k)
        (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
        (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) *
          (analyticSineAmbientGridApproximationError n r d aNew step +
            analyticSineAmbientGridApproximationError n r d aOld step) +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  let Theta : ℝ → Fin r → ℝ := fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i
  let Psi : ℝ → Fin r → ℝ := fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i
  let rows : Fin n → ℝ × (Fin r → ℝ) := initializationOuterFeatureMatrix n r z
  have hTheta : Continuous Theta := by
    simpa [Theta] using
      continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew
  have hPsi : Continuous Psi := by
    simpa [Psi] using
      continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld
  let row : Fin n → deterministicTubeRenewalHilbertSchmidtSpace r := fun k ↦
    deterministicTubeRenewalThreeBlockRowL2 Theta Psi (rows k) hTheta hPsi
  let mean : Fin n → deterministicTubeRenewalHilbertSchmidtSpace r := fun k ↦
    deterministicTubeRenewalThreeBlockRowL2PairMean k Theta Psi hTheta hPsi
  let centered : Fin n → deterministicTubeRenewalHilbertSchmidtSpace r := fun k ↦
    deterministicTubeRenewalThreeBlockRowL2PairMeanCentered k Theta Psi hTheta hPsi
      (rows k)
  have hcentered := norm_sum_hilbertRenewal_le_of_analyticSineAmbientClass
    hn hr step x hstep hreach hgood.2.1 hgood.2.2
    cNew cOld aNew aOld omegaNew omegaOld betaNew betaOld
    hfreqNew hfreqOld hbudgetNew hbudgetOld
  have hpopulation (xy : deterministicTubeRenewalSourceSquare) :=
    deterministicTubeRenewal_chord_bounds_to_populationMargins hr
      (Theta xy.1.1) (Psi xy.2.1) hc
      (by simpa [Theta, Psi] using hlower xy)
      (by simpa [Theta, Psi] using hupper xy) hprefactor hmargin
  have hmeanEach (k : Fin n) :
      ‖mean k‖ ≤ 3 * Real.exp (-21 * Real.log n) := by
    exact norm_deterministicTubeRenewalThreeBlockRowL2PairMean_le_renewal_envelope
      hn hr k Theta Psi hTheta hPsi
      (fun xy ↦ (hpopulation xy).1)
      (fun xy ↦ (hpopulation xy).2.1)
      (fun xy ↦ (hpopulation xy).2.2)
  have hsumMean :
      ‖∑ k, mean k‖ ≤ (n : ℝ) * (3 * Real.exp (-21 * Real.log n)) := by
    calc
      ‖∑ k, mean k‖ ≤ ∑ k, ‖mean k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, 3 * Real.exp (-21 * Real.log n) := by
        apply Finset.sum_le_sum
        intro k _
        exact hmeanEach k
      _ = (n : ℝ) * (3 * Real.exp (-21 * Real.log n)) := by simp
  have hdecomp : ∑ k, row k = ∑ k, centered k + ∑ k, mean k := by
    simp only [row, centered, mean, rows,
      deterministicTubeRenewalThreeBlockRowL2PairMeanCentered]
    rw [Finset.sum_sub_distrib]
    abel
  have hcentered' :
      ‖∑ k, centered k‖ ≤
        hilbertBernsteinRadius
            ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
          16 * (n : ℝ) * (r : ℝ) *
            (analyticSineAmbientGridApproximationError n r d aNew step +
              analyticSineAmbientGridApproximationError n r d aOld step) := by
    simpa [centered, Theta, Psi, rows, hTheta, hPsi] using hcentered
  calc
    ‖∑ k, row k‖ = ‖∑ k, centered k + ∑ k, mean k‖ := by rw [hdecomp]
    _ ≤ ‖∑ k, centered k‖ + ‖∑ k, mean k‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hcentered' hsumMean
    _ = _ := by ring

/-- Uniform uncentered renewal for analytic sine curves using only the
environment-dependent row and grid events.  Unlike the initialization
wrapper, the chosen curve's sample need not itself lie in full entry; this
version applies after conditioning on a projected amplitude. -/
theorem norm_sum_hilbertRenewal_le_of_analyticClass_and_chordBounds
    {n r d L : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (step x : ℝ) (hstep : 0 < step)
    (hreach : 2 * (n : ℝ) ^ 5 ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hrowGood : z ∈ initializationOuterRowFourthConcreteGoodEvent n r)
    (hgridGood : z ∉ initializationPostKickAnalyticTaylorGridHilbertBadEvent
      n r d L ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) step x)
    (cNew cOld : EuclideanSpace ℝ (Fin r))
    (aNew aOld : Fin n → EuclideanSpace ℝ (Fin r))
    (omegaNew omegaOld betaNew betaOld : Fin n → ℝ)
    (hfreqNew : ∀ j, |omegaNew j| ≤ 1)
    (hfreqOld : ∀ j, |omegaOld j| ≤ 1)
    (hbudgetNew : ‖cNew‖ + analyticSineColumnFrobeniusNorm aNew ≤ (n : ℝ) ^ 4)
    (hbudgetOld : ‖cOld‖ + analyticSineColumnFrobeniusNorm aOld ≤ (n : ℝ) ^ 4)
    {c U : ℝ} (hc : 0 < c)
    (hprefactor : U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * c ^ 2)
    (hlower : ∀ xy : deterministicTubeRenewalSourceSquare,
      c ≤ Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ))
    (hupper : ∀ xy : deterministicTubeRenewalSourceSquare,
      Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) ≤ U) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i)
        (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i)
        (initializationOuterFeatureMatrix n r z k)
        (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
        (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) *
          (analyticSineAmbientGridApproximationError n r d aNew step +
            analyticSineAmbientGridApproximationError n r d aOld step) +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  let Theta : ℝ → Fin r → ℝ :=
    fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i
  let Psi : ℝ → Fin r → ℝ :=
    fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i
  let rows : Fin n → ℝ × (Fin r → ℝ) := initializationOuterFeatureMatrix n r z
  let row : Fin n → deterministicTubeRenewalHilbertSchmidtSpace r := fun k ↦
    deterministicTubeRenewalThreeBlockRowL2 Theta Psi (rows k)
      (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
      (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)
  let mean : Fin n → deterministicTubeRenewalHilbertSchmidtSpace r := fun k ↦
    deterministicTubeRenewalThreeBlockRowL2PairMean k Theta Psi
      (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
      (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)
  let centered : Fin n → deterministicTubeRenewalHilbertSchmidtSpace r := fun k ↦
    deterministicTubeRenewalThreeBlockRowL2PairMeanCentered k Theta Psi
      (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
      (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)
      (rows k)
  have hcentered := norm_sum_hilbertRenewal_le_of_analyticSineAmbientClass
    hn hr step x hstep hreach hrowGood hgridGood cNew cOld aNew aOld
    omegaNew omegaOld betaNew betaOld hfreqNew hfreqOld hbudgetNew hbudgetOld
  have hpopulation (xy : deterministicTubeRenewalSourceSquare) :=
    deterministicTubeRenewal_chord_bounds_to_populationMargins hr
      (Theta xy.1.1) (Psi xy.2.1) hc
      (by simpa [Theta, Psi] using hlower xy)
      (by simpa [Theta, Psi] using hupper xy) hprefactor hmargin
  have hmeanEach (k : Fin n) :
      ‖mean k‖ ≤ 3 * Real.exp (-21 * Real.log n) := by
    exact norm_deterministicTubeRenewalThreeBlockRowL2PairMean_le_renewal_envelope
      hn hr k Theta Psi
      (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
      (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)
      (fun xy ↦ (hpopulation xy).1)
      (fun xy ↦ (hpopulation xy).2.1)
      (fun xy ↦ (hpopulation xy).2.2)
  have hsumMean :
      ‖∑ k, mean k‖ ≤ (n : ℝ) * (3 * Real.exp (-21 * Real.log n)) := by
    calc
      ‖∑ k, mean k‖ ≤ ∑ k, ‖mean k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, 3 * Real.exp (-21 * Real.log n) := by
        apply Finset.sum_le_sum
        intro k _
        exact hmeanEach k
      _ = (n : ℝ) * (3 * Real.exp (-21 * Real.log n)) := by simp
  have hdecomp : ∑ k, row k = ∑ k, centered k + ∑ k, mean k := by
    simp only [row, centered, mean, rows,
      deterministicTubeRenewalThreeBlockRowL2PairMeanCentered]
    rw [Finset.sum_sub_distrib]
    abel
  have hcentered' :
      ‖∑ k, centered k‖ ≤
        hilbertBernsteinRadius
            ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
          16 * (n : ℝ) * (r : ℝ) *
            (analyticSineAmbientGridApproximationError n r d aNew step +
              analyticSineAmbientGridApproximationError n r d aOld step) := by
    simpa [centered, Theta, Psi, rows] using hcentered
  change ‖∑ k, row k‖ ≤ _
  calc
    ‖∑ k, row k‖ = ‖∑ k, centered k + ∑ k, mean k‖ := by rw [hdecomp]
    _ ≤ ‖∑ k, centered k‖ + ‖∑ k, mean k‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hcentered' hsumMean
    _ = _ := by ring

theorem normalizedEuclideanChord_le_of_norm_bounds
    {r : ℕ} (hr : r ≠ 0) (u v : EuclideanSpace ℝ (Fin r)) (A B : ℝ)
    (hu : ‖u‖ / Real.sqrt (r : ℝ) ≤ A)
    (hv : ‖v‖ / Real.sqrt (r : ℝ) ≤ B) :
    Real.sqrt (∑ i : Fin r, (u i - v i) ^ 2) / Real.sqrt (r : ℝ) ≤ A + B := by
  have hsqrt : 0 < Real.sqrt (r : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hr)
  have hnorm : ‖u - v‖ = Real.sqrt (∑ i : Fin r, (u i - v i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [← hnorm]
  calc
    ‖u - v‖ / Real.sqrt (r : ℝ) ≤
        (‖u‖ + ‖v‖) / Real.sqrt (r : ℝ) :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) hsqrt.le
    _ = ‖u‖ / Real.sqrt (r : ℝ) + ‖v‖ / Real.sqrt (r : ℝ) := by rw [add_div]
    _ ≤ A + B := add_le_add hu hv

/-- A uniform curve-norm tube around a cross-separated center preserves the
normalized old--new chord margin.  The constants `1/2`, `1/3`, and `1/6`
match the center, tube-radius, and deterministic-shell margins. -/
theorem normalizedEuclideanChord_ge_of_centerMargin_tube
    {r : ℕ} (hr : r ≠ 0) (Lambda s : ℝ) (hs : 0 < s)
    (center new old : ℝ → EuclideanSpace ℝ (Fin r))
    (hcenter : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      Lambda / (2 * s ^ 2) ≤
        ‖center x - old y‖ / Real.sqrt (r : ℝ))
    (htube : ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖new x - center x‖ / Real.sqrt (r : ℝ) ≤ Lambda / (3 * s ^ 2)) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      Lambda / (6 * s ^ 2) ≤
        Real.sqrt (∑ i, (new x i - old y i) ^ 2) / Real.sqrt (r : ℝ) := by
  have hrroot : 0 < Real.sqrt (r : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hr)
  have hnormEq (u v : EuclideanSpace ℝ (Fin r)) :
      ‖u - v‖ = Real.sqrt (∑ i, (u i - v i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  intro x hx y hy
  have hcenterNorm : Lambda / (2 * s ^ 2) ≤
      ‖center x - old y‖ / Real.sqrt (r : ℝ) := hcenter x hx y hy
  have htriangle : ‖center x - old y‖ ≤
      ‖center x - new x‖ + ‖new x - old y‖ := by
    calc
      ‖center x - old y‖ = ‖(center x - new x) + (new x - old y)‖ := by
        congr 1
        module
      _ ≤ ‖center x - new x‖ + ‖new x - old y‖ := norm_add_le _ _
  have htriangleNorm : Lambda / (2 * s ^ 2) ≤
      ‖center x - new x‖ / Real.sqrt (r : ℝ) +
        ‖new x - old y‖ / Real.sqrt (r : ℝ) := by
    calc
      Lambda / (2 * s ^ 2) ≤ ‖center x - old y‖ / Real.sqrt (r : ℝ) := hcenterNorm
      _ ≤ (‖center x - new x‖ + ‖new x - old y‖) / Real.sqrt (r : ℝ) :=
        div_le_div_of_nonneg_right htriangle hrroot.le
      _ = _ := by rw [add_div]
  have hclose : ‖center x - new x‖ / Real.sqrt (r : ℝ) ≤
      Lambda / (3 * s ^ 2) := by
    calc
      ‖center x - new x‖ / Real.sqrt (r : ℝ) =
          ‖new x - center x‖ / Real.sqrt (r : ℝ) := by rw [norm_sub_rev]
      _ ≤ Lambda / (3 * s ^ 2) := htube x hx
  have hmargin : Lambda / (6 * s ^ 2) =
      Lambda / (2 * s ^ 2) - Lambda / (3 * s ^ 2) := by
    field_simp [ne_of_gt (sq_pos_of_pos hs)]
    ring
  have hnew : Lambda / (6 * s ^ 2) ≤
      ‖new x - old y‖ / Real.sqrt (r : ℝ) := by
    rw [hmargin]
    linarith
  rw [← hnormEq (new x) (old y)]
  exact hnew

/-- A trainable-parameter ball of radius `rho` induces a normalized hidden
curve tube of radius `sqrt (2 (n + 1)) * rho / sqrt r`.  Consequently, a
center margin `Lambda / (2 s^2)` survives on the entire parameter ball when
that tube radius is at most `Lambda / (3 s^2)`.  This is the direct bridge
from stopped-parameter containment to the shell's old--new separation. -/
theorem normalizedEuclideanChord_ge_of_trainableBall_and_centerMargin
    {n r : ℕ} (hr : r ≠ 0) (fixed : FixedParameters n r)
    (center : TrainableParameters n r) (old : ℝ → EuclideanSpace ℝ (Fin r))
    (rho Lambda s : ℝ) (hrho : 0 ≤ rho) (hs : 0 < s)
    (hfit : Real.sqrt (2 * ((n : ℝ) + 1)) * rho / Real.sqrt (r : ℝ) ≤
      Lambda / (3 * s ^ 2))
    (hcenter : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      Lambda / (2 * s ^ 2) ≤
        ‖(WithLp.toLp 2 (hiddenCurve fixed center x) : EuclideanSpace ℝ (Fin r)) - old y‖ /
          Real.sqrt (r : ℝ)) :
    ∀ parameters' : TrainableParameters n r,
      trainableEuclideanDistance center parameters' ≤ rho →
      ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
        Lambda / (6 * s ^ 2) ≤
          ‖(WithLp.toLp 2 (hiddenCurve fixed parameters' x) :
              EuclideanSpace ℝ (Fin r)) - old y‖ / Real.sqrt (r : ℝ) := by
  let centerCurve : ℝ → EuclideanSpace ℝ (Fin r) :=
    fun x ↦ WithLp.toLp 2 (hiddenCurve fixed center x)
  have hrroot : 0 < Real.sqrt (r : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hr)
  intro parameters' hball' x hx y hy
  let newCurve : ℝ → EuclideanSpace ℝ (Fin r) :=
    fun u ↦ WithLp.toLp 2 (hiddenCurve fixed parameters' u)
  have htube : ∀ u ∈ Icc (-1 : ℝ) 1,
      ‖newCurve u - centerCurve u‖ / Real.sqrt (r : ℝ) ≤ Lambda / (3 * s ^ 2) := by
    intro u hu
    have hmovementSq :=
      hiddenCurve_trainableBall_increment_sq_le fixed center parameters' rho u hrho hball'
    have hmovementNorm :
        ‖newCurve u - centerCurve u‖ =
          Real.sqrt (∑ i, (hiddenCurve fixed parameters' u i -
            hiddenCurve fixed center u i) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [newCurve, centerCurve, Real.norm_eq_abs, sq_abs]
    have hmovementRoot :
        Real.sqrt (∑ i, (hiddenCurve fixed parameters' u i -
          hiddenCurve fixed center u i) ^ 2) ≤
            Real.sqrt (2 * ((n : ℝ) + 1)) * rho := by
      calc
        _ ≤ Real.sqrt (2 * ((n : ℝ) + 1) * rho ^ 2) := Real.sqrt_le_sqrt hmovementSq
        _ = _ := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * ((n : ℝ) + 1)),
            Real.sqrt_sq_eq_abs, abs_of_nonneg hrho]
    calc
      _ = Real.sqrt (∑ i, (hiddenCurve fixed parameters' u i -
          hiddenCurve fixed center u i) ^ 2) / Real.sqrt (r : ℝ) := by
        rw [hmovementNorm]
      _ ≤ Real.sqrt (2 * ((n : ℝ) + 1)) * rho / Real.sqrt (r : ℝ) :=
        div_le_div_of_nonneg_right hmovementRoot hrroot.le
      _ ≤ Lambda / (3 * s ^ 2) := hfit
  have hseparated := normalizedEuclideanChord_ge_of_centerMargin_tube
    hr Lambda s hs centerCurve newCurve old
      (by simpa only [centerCurve] using hcenter) htube
  rw [EuclideanSpace.norm_eq]
  simpa [newCurve, Real.norm_eq_abs, sq_abs] using hseparated x hx y hy

/-- The literal first-kick point-score floor and full-entry envelope provide
the center margin needed to propagate old--new separation across a stopped
parameter ball.  This closes the deterministic point-score-to-tube bridge:
the only tube-fit input is the selected scalar bound, while all geometric
separation comes from the exact sampled first update. -/
theorem initializedPointScore_oldNewSeparation_on_trainableBall
    {n r : ℕ} (target : RealTrigPolynomial)
    (B A W H etaInfinity expansion q rho Lambda s : ℝ)
    (sample : InitializationCoordinate n r → ℝ)
    (hentry : sample ∈ fullEntryEvent n r B A W H)
    (hn : n ≠ 0) (hr : r ≠ 0) (hq : 0 ≤ q) (hrho : 0 ≤ rho)
    (hscore : ∀ x ∈ Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r sample) target.eval
        (initializationOutputAmplitudeVector n r sample)
        (decodeInitialization sample).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s)
    (hfit : Real.sqrt (2 * ((n : ℝ) + 1)) * rho / Real.sqrt (r : ℝ) ≤
      Lambda / (3 * s ^ 2)) :
    ∀ parameters' : TrainableParameters n r,
      trainableEuclideanDistance
        ((initializedPopulationGradientRun target (etaKick n r expansion)
          etaInfinity sample).postEntryTrajectory 0) parameters' ≤ rho →
      ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
        Lambda / (6 * s ^ 2) ≤
          ‖(WithLp.toLp 2 (hiddenCurve (decodeInitialization sample).1
            parameters' x) : EuclideanSpace ℝ (Fin r)) -
            (WithLp.toLp 2 (hiddenCurve (decodeInitialization sample).1
              (decodeInitialization sample).2 y) : EuclideanSpace ℝ (Fin r))‖ /
              Real.sqrt (r : ℝ) := by
  let fixed := (decodeInitialization sample).1
  let initial := (decodeInitialization sample).2
  let run := initializedPopulationGradientRun target (etaKick n r expansion)
    etaInfinity sample
  let old : ℝ → EuclideanSpace ℝ (Fin r) :=
    fun y ↦ WithLp.toLp 2 (hiddenCurve fixed initial y)
  have hcenterEq : run.postEntryTrajectory 0 =
      simultaneousStep initial (populationGradient fixed initial target.eval)
        (etaKick n r expansion) := by
    change (exactPopulationGradientRun fixed target (etaKick n r expansion)
      etaInfinity initial).trajectory 1 = _
    exact exactPopulationGradientRun_first_update fixed target
      (etaKick n r expansion) etaInfinity initial
  have hcenter : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      Lambda / (2 * s ^ 2) ≤
        ‖(WithLp.toLp 2 (hiddenCurve fixed (run.postEntryTrajectory 0) x) :
          EuclideanSpace ℝ (Fin r)) - old y‖ / Real.sqrt (r : ℝ) := by
    intro x hx y hy
    have hsep := fullEntryEvent_uniformPointScoreEnergy_lower_oldNewSeparation_shellScale
      B A W H sample hentry target.continuous_eval hn hr expansion q Lambda s hq hscore
      hs hLambda hkick hold x hx y hy
    rw [hcenterEq]
    change Lambda / (2 * s ^ 2) ≤
      ‖hiddenCurvePointEuclideanVector fixed
          (simultaneousStep initial (populationGradient fixed initial target.eval)
            (etaKick n r expansion)) x -
        hiddenCurvePointEuclideanVector fixed initial y‖ / Real.sqrt (r : ℝ)
    exact hsep
  exact normalizedEuclideanChord_ge_of_trainableBall_and_centerMargin
    (hr := hr) (fixed := fixed) (center := run.postEntryTrajectory 0)
    (old := old) (rho := rho) (Lambda := Lambda) (s := s)
    hrho (lt_of_lt_of_le (by norm_num) hs) hfit hcenter

/-- Uniform analytic-class renewal for every post-entry candidate in the
stopped ball, with the separation premise discharged by the literal
first-kick point-score event.  The candidate coefficient budget is obtained
from the existing full-entry ball estimate; only the old-curve budget and
the stated shell envelopes remain as inputs to the analytic-class estimate. -/
theorem norm_sum_hilbertRenewal_le_of_initializedPointScore_candidateBall
    {n r d L : ℕ} (target : RealTrigPolynomial)
    (hn : 40 ≤ n) (hr : r ≠ 0) (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    (B A W H step x Lambda s ell etaInfinity expansion q rho : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hreach : 2 * (n : ℝ) ^ 5 ≤ step * L)
    (hLambda : 0 < Lambda) (hshell : 2 ≤ s) (hq : 0 ≤ q) (hrho : 0 ≤ rho)
    (hprefactor : Lambda * ell / Real.sqrt (r : ℝ) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ Lambda ^ 2 / s ^ 4)
    (hLambdaCap : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s)
    (hfit : Real.sqrt (2 * ((n : ℝ) + 1)) * rho / Real.sqrt (r : ℝ) ≤
      Lambda / (3 * s ^ 2))
    (z : InitializationCoordinate n r → ℝ)
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d L B A W H ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) step x)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    (hscore : ∀ u ∈ Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 u q)
    (hcap : postFirstKickHiddenWeightCoordinateUpper
      n r B A W H target expansion ≤ (n : ℝ) ^ 2)
    (hrhoCap : rho ≤ (n : ℝ))
    (hbudgetOld :
      ‖initializationInitialAnalyticCenter z‖ +
        analyticSineColumnFrobeniusNorm (initializationInitialAnalyticColumn z) ≤
          (n : ℝ) ^ 4)
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance
      ((initializedPopulationGradientRun target (etaKick n r expansion)
        etaInfinity z).postEntryTrajectory 0) parameters ≤ rho)
    (hnewEnvelope : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖analyticSineCurve
          (WithLp.toLp 2 parameters.hiddenBias)
          (fun j ↦ WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j))
          (decodeInitialization z).1.innerFrequency
          (decodeInitialization z).1.innerPhase t‖ / Real.sqrt (r : ℝ) ≤
        3 * Lambda * ell)
    (holdEnvelope : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖analyticSineCurve (initializationInitialAnalyticCenter z)
          (initializationInitialAnalyticColumn z)
          (initializationInitialAnalyticFrequency z)
          (initializationInitialAnalyticPhase z) t‖ / Real.sqrt (r : ℝ) ≤
        3 * Lambda * ell) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (fun t i ↦ analyticSineCurve
          (WithLp.toLp 2 parameters.hiddenBias)
          (fun j ↦ WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j))
          (decodeInitialization z).1.innerFrequency
          (decodeInitialization z).1.innerPhase t i)
        (fun t i ↦ analyticSineCurve
          (initializationInitialAnalyticCenter z)
          (initializationInitialAnalyticColumn z)
          (initializationInitialAnalyticFrequency z)
          (initializationInitialAnalyticPhase z) t i)
        (initializationOuterFeatureMatrix n r z k)
        (continuous_analyticSineCurveCoordinateFunction
          (WithLp.toLp 2 parameters.hiddenBias)
          (fun j ↦ WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j))
          (decodeInitialization z).1.innerFrequency
          (decodeInitialization z).1.innerPhase)
        (continuous_analyticSineCurveCoordinateFunction
          (initializationInitialAnalyticCenter z)
          (initializationInitialAnalyticColumn z)
          (initializationInitialAnalyticFrequency z)
          (initializationInitialAnalyticPhase z))‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) *
          (analyticSineAmbientGridApproximationError n r d
              (fun j ↦ WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j)) step +
            analyticSineAmbientGridApproximationError n r d
              (initializationInitialAnalyticColumn z) step) +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  let fixed := (decodeInitialization z).1
  let initial := (decodeInitialization z).2
  let run := initializedPopulationGradientRun target (etaKick n r expansion)
    etaInfinity z
  let cNew : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 parameters.hiddenBias
  let aNew : Fin n → EuclideanSpace ℝ (Fin r) :=
    fun j ↦ WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j)
  let cOld := initializationInitialAnalyticCenter z
  let aOld := initializationInitialAnalyticColumn z
  let omega := fixed.innerFrequency
  let beta := fixed.innerPhase
  have hs : 0 < s := by linarith
  have hn' : 1 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hcenterEq : run.postEntryTrajectory 0 =
      simultaneousStep initial (populationGradient fixed initial target.eval)
        (etaKick n r expansion) := by
    change (exactPopulationGradientRun fixed target (etaKick n r expansion)
      etaInfinity initial).trajectory 1 = _
    exact exactPopulationGradientRun_first_update fixed target
      (etaKick n r expansion) etaInfinity initial
  have hball' : trainableEuclideanDistance
      (simultaneousStep initial (populationGradient fixed initial target.eval)
        (etaKick n r expansion)) parameters ≤ rho := by
    rw [← hcenterEq]
    exact hball
  have hbudgetNew : ‖cNew‖ + analyticSineColumnFrobeniusNorm aNew ≤ (n : ℝ) ^ 4 := by
    exact initializedPostEntryCandidate_analyticSineCoefficientBudget_of_ball
      target B A W H expansion rho hB hA hW hH hn hrank hrho hrhoCap hcap z hentry
      parameters hball'
  have hfreq : ∀ j, |omega j| ≤ 1 := by
    intro j
    simpa [omega, fixed, initializationInitialAnalyticFrequency] using
      fullEntryEvent_initializationInitialAnalyticFrequency_abs_le_one
        B A W H z hentry j
  have hscoreTube := initializedPointScore_oldNewSeparation_on_trainableBall
    target B A W H etaInfinity expansion q rho Lambda s z hentry hn0 hr hq hrho
    hscore hshell hLambdaCap hkick hold hfit
  have hnewCoord (t : ℝ) (i : Fin r) :
      analyticSineCurve cNew aNew omega beta t i = hiddenCurve fixed parameters t i := by
    simp [cNew, aNew, omega, beta, fixed, analyticSineCurve, affineSine,
      hiddenCurve, hiddenCoordinate, innerFeature, mul_comm]
  have holdCoord (t : ℝ) (i : Fin r) :
      analyticSineCurve cOld aOld omega beta t i = hiddenCurve fixed initial t i := by
    have h := congrFun
      (initializationInitialHiddenCurveContinuousMap_eq_analyticSineCurve z t) i
    simpa [cOld, aOld, omega, beta, fixed, initial,
      initializationInitialAnalyticFrequency, initializationInitialAnalyticPhase,
      initializationInitialHiddenCurveContinuousMap] using h.symm
  have hnorm (u v : ℝ → Fin r → ℝ) (t w : ℝ) :
      ‖(WithLp.toLp 2 (u t) : EuclideanSpace ℝ (Fin r)) -
        (WithLp.toLp 2 (v w) : EuclideanSpace ℝ (Fin r))‖ =
        Real.sqrt (∑ i, (u t i - v w i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hseparation : ∀ xy : deterministicTubeRenewalSourceSquare,
      Lambda / (6 * s ^ 2) ≤ Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omega beta xy.1.1 i -
          analyticSineCurve cOld aOld omega beta xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) := by
    intro xy
    have h := hscoreTube parameters hball xy.1.1 xy.1.2 xy.2.1 xy.2.2
    rw [hnorm (hiddenCurve fixed parameters) (hiddenCurve fixed initial)
      xy.1.1 xy.2.1] at h
    simpa only [hnewCoord, holdCoord] using h
  let c := Lambda / (6 * s ^ 2)
  let U := 6 * Lambda * ell
  have hc : 0 < c := by dsimp [c]; positivity
  have hU : U = 3 * Lambda * ell + 3 * Lambda * ell := by
    dsimp [U]
    ring
  have hroot : 0 < Real.sqrt (r : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hr)
  have hprefactor' : U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2 := by
    rw [hU]
    have hnormalize :
        (3 * Lambda * ell + 3 * Lambda * ell) / (6 * Real.sqrt (r : ℝ)) =
          Lambda * ell / Real.sqrt (r : ℝ) := by
      field_simp [ne_of_gt hroot]
      ring
    rw [hnormalize]
    exact hprefactor
  have hmargin' : 5000 * Real.log n ≤ 36 * c ^ 2 := by
    dsimp [c]
    have hsPos : 0 < s := lt_of_lt_of_le (by norm_num) hshell
    have hidentity : 36 * (Lambda / (6 * s ^ 2)) ^ 2 = Lambda ^ 2 / s ^ 4 := by
      field_simp [ne_of_gt hsPos]
      ring
    rw [hidentity]
    exact hmargin
  have hlower : ∀ xy : deterministicTubeRenewalSourceSquare,
      c ≤ Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omega beta xy.1.1 i -
          analyticSineCurve cOld aOld omega beta xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) := by
    intro xy
    simpa [c] using hseparation xy
  have hupper : ∀ xy : deterministicTubeRenewalSourceSquare,
      Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omega beta xy.1.1 i -
          analyticSineCurve cOld aOld omega beta xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) ≤ U := by
    intro xy
    have h := normalizedEuclideanChord_le_of_norm_bounds hr
      (analyticSineCurve cNew aNew omega beta xy.1.1)
      (analyticSineCurve cOld aOld omega beta xy.2.1)
      (3 * Lambda * ell) (3 * Lambda * ell)
      (hnewEnvelope xy.1.1 xy.1.2) (holdEnvelope xy.2.1 xy.2.2)
    calc
      _ ≤ 3 * Lambda * ell + 3 * Lambda * ell := h
      _ = U := hU.symm
  have hbound := norm_sum_hilbertRenewal_le_of_analyticSineAmbientClass_of_chordBounds
      hn' hr B A W H step x c U hstep hreach hgood hc hprefactor' hmargin'
      cNew cOld aNew aOld omega omega beta beta hfreq hfreq hbudgetNew hbudgetOld
      hlower hupper
  simpa [cNew, aNew, cOld, aOld, omega, beta, fixed,
    initializationInitialAnalyticFrequency, initializationInitialAnalyticPhase] using hbound

/-- The local candidate-Taylor bootstrap puts every point of every actual
post-entry GD segment in the selected hidden-curve tube.  Hence a center
old--new margin transfers uniformly to all those candidate points. -/
theorem normalizedEuclideanChord_ge_of_localStoppedCandidateTaylor_and_centerMargin
    {n r : ℕ} (run : ScheduledMMNNRun n r) (N : ℕ) (E rho H Lambda scale : ℝ)
    (hr : r ≠ 0) (hrho : 0 ≤ rho) (hH : 0 ≤ H) (hscale : 0 < scale)
    (hfit : Real.sqrt (2 * ((n : ℝ) + 1)) * rho / Real.sqrt (r : ℝ) ≤
      Lambda / (3 * scale ^ 2))
    (hInfinity : 0 < run.etaInfinity) (hKick : run.etaInfinity < run.etaKick)
    (hstable : 2 * run.etaInfinity * H ≤ 1)
    (hentry : run.postEntryLossTrace 0 ≤ E)
    (hbudget : 4 * E * run.etaInfinity * N ≤ (3 * rho / 4) ^ 2)
    (hstep : ∀ t < N,
      trainableEuclideanDistance (run.postEntryTrajectory 0) (run.postEntryTrajectory t) ≤
        3 * rho / 4 →
      run.postEntryLossTrace t ≤ E →
      trainableEuclideanDistance (run.postEntryTrajectory t)
        (run.postEntryTrajectory (t + 1)) ≤ rho / 10)
    (hTaylor : ∀ t < N,
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        trainableEuclideanDistance (run.postEntryTrajectory 0)
          (run.postEntryCandidateSegment t u) ≤ rho) →
      populationLoss run.fixed (run.postEntryCandidateSegment t 1) run.target.eval ≤
        populationLoss run.fixed (run.postEntryTrajectory t) run.target.eval -
          learningRate run.etaKick run.etaInfinity (t + 1) *
            (1 - H * learningRate run.etaKick run.etaInfinity (t + 1) / 2) *
              trainableNormSq (run.parameterGradient (run.postEntryTrajectory t)))
    (old : ℝ → EuclideanSpace ℝ (Fin r))
    (hcenter : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      Lambda / (2 * scale ^ 2) ≤
        ‖(WithLp.toLp 2 (hiddenCurve run.fixed (run.postEntryTrajectory 0) x) :
            EuclideanSpace ℝ (Fin r)) - old y‖ / Real.sqrt (r : ℝ)) :
    ∀ t < N, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
        Lambda / (6 * scale ^ 2) ≤
          ‖(WithLp.toLp 2
            (hiddenCurve run.fixed (run.postEntryCandidateSegment t u) x) :
              EuclideanSpace ℝ (Fin r)) - old y‖ / Real.sqrt (r : ℝ) := by
  have hregion := run.postEntry_stoppedCandidateRegion_of_localTaylor
    N E rho H hrho hH hInfinity hKick hstable hentry hbudget hstep hTaylor
  intro t ht u hu huone x hx y hy
  apply normalizedEuclideanChord_ge_of_trainableBall_and_centerMargin
    (hr := hr) (fixed := run.fixed) (center := run.postEntryTrajectory 0)
    (old := old) (rho := rho) (Lambda := Lambda) (s := scale)
    hrho hscale hfit hcenter (run.postEntryCandidateSegment t u)
    (hregion.2 t ht u hu huone) x hx y hy

/-- The upper chord condition in the deterministic tube follows directly
from its pointwise curve envelopes.  This leaves only the tube's cross
separation and the two scalar schedule margins as population-kernel inputs. -/
theorem norm_sum_hilbertRenewal_le_of_analyticSineAmbientClass_of_curveEnvelopes
    {n r d L : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (B A W H step x c Anew Aold : ℝ) (hstep : 0 < step)
    (hreach : 2 * (n : ℝ) ^ 5 ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d L B A W H ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) step x)
    (hc : 0 < c)
    (hprefactor : (Anew + Aold) / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * c ^ 2)
    (cNew cOld : EuclideanSpace ℝ (Fin r))
    (aNew aOld : Fin n → EuclideanSpace ℝ (Fin r))
    (omegaNew omegaOld betaNew betaOld : Fin n → ℝ)
    (hfreqNew : ∀ j, |omegaNew j| ≤ 1)
    (hfreqOld : ∀ j, |omegaOld j| ≤ 1)
    (hbudgetNew : ‖cNew‖ + analyticSineColumnFrobeniusNorm aNew ≤ (n : ℝ) ^ 4)
    (hbudgetOld : ‖cOld‖ + analyticSineColumnFrobeniusNorm aOld ≤ (n : ℝ) ^ 4)
    (hnewEnvelope : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖analyticSineCurve cNew aNew omegaNew betaNew t‖ /
        Real.sqrt (r : ℝ) ≤ Anew)
    (holdEnvelope : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖analyticSineCurve cOld aOld omegaOld betaOld t‖ /
        Real.sqrt (r : ℝ) ≤ Aold)
    (hlower : ∀ xy : deterministicTubeRenewalSourceSquare,
      c ≤ Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ)) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i)
        (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i)
        (initializationOuterFeatureMatrix n r z k)
        (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
        (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) *
          (analyticSineAmbientGridApproximationError n r d aNew step +
            analyticSineAmbientGridApproximationError n r d aOld step) +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  have hupper : ∀ xy : deterministicTubeRenewalSourceSquare,
      Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) ≤ Anew + Aold := by
    intro xy
    exact normalizedEuclideanChord_le_of_norm_bounds hr
      (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1)
      (analyticSineCurve cOld aOld omegaOld betaOld xy.2.1) Anew Aold
      (hnewEnvelope xy.1.1 xy.1.2) (holdEnvelope xy.2.1 xy.2.2)
  exact norm_sum_hilbertRenewal_le_of_analyticSineAmbientClass_of_chordBounds
    hn hr B A W H step x c (Anew + Aold) hstep hreach hgood hc hprefactor hmargin
    cNew cOld aNew aOld omegaNew omegaOld betaNew betaOld
    hfreqNew hfreqOld hbudgetNew hbudgetOld hlower hupper

/-- Paper-facing deterministic-tube renewal estimate.  The two pointwise
shell envelopes give the chord upper bound, while the shell's old--new
separation and scalar margins supply the Gaussian population estimate.  The
uniform grid event then controls every such analytic pair at once. -/
theorem norm_sum_hilbertRenewal_le_of_shellSeparatedAnalyticPair
    {n r d L : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (B A W H step x Lambda s : ℝ) (ell : ℝ) (hstep : 0 < step)
    (hreach : 2 * (n : ℝ) ^ 5 ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d L B A W H ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) step x)
    (hLambda : 0 < Lambda) (hs : 0 < s)
    (hprefactor : Lambda * ell / Real.sqrt (r : ℝ) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ Lambda ^ 2 / s ^ 4)
    (cNew cOld : EuclideanSpace ℝ (Fin r))
    (aNew aOld : Fin n → EuclideanSpace ℝ (Fin r))
    (omegaNew omegaOld betaNew betaOld : Fin n → ℝ)
    (hfreqNew : ∀ j, |omegaNew j| ≤ 1)
    (hfreqOld : ∀ j, |omegaOld j| ≤ 1)
    (hbudgetNew : ‖cNew‖ + analyticSineColumnFrobeniusNorm aNew ≤ (n : ℝ) ^ 4)
    (hbudgetOld : ‖cOld‖ + analyticSineColumnFrobeniusNorm aOld ≤ (n : ℝ) ^ 4)
    (hnewEnvelope : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖analyticSineCurve cNew aNew omegaNew betaNew t‖ /
        Real.sqrt (r : ℝ) ≤ 3 * Lambda * ell)
    (holdEnvelope : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖analyticSineCurve cOld aOld omegaOld betaOld t‖ /
        Real.sqrt (r : ℝ) ≤ 3 * Lambda * ell)
    (hseparation : ∀ xy : deterministicTubeRenewalSourceSquare,
      Lambda / (6 * s ^ 2) ≤ Real.sqrt (∑ i,
        (analyticSineCurve cNew aNew omegaNew betaNew xy.1.1 i -
          analyticSineCurve cOld aOld omegaOld betaOld xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ)) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i)
        (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i)
        (initializationOuterFeatureMatrix n r z k)
        (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
        (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) *
          (analyticSineAmbientGridApproximationError n r d aNew step +
            analyticSineAmbientGridApproximationError n r d aOld step) +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  have hrpos : 0 < Real.sqrt (r : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hr)
  have hsne : s ≠ 0 := ne_of_gt hs
  have hc : 0 < Lambda / (6 * s ^ 2) := by positivity
  have hprefactor' : (3 * Lambda * ell + 3 * Lambda * ell) /
      (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2 := by
    have hidentity : (3 * Lambda * ell + 3 * Lambda * ell) /
        (6 * Real.sqrt (r : ℝ)) = Lambda * ell / Real.sqrt (r : ℝ) := by
      field_simp [ne_of_gt hrpos]
      ring
    rw [hidentity]
    exact hprefactor
  have hmargin' : 5000 * Real.log n ≤ 36 * (Lambda / (6 * s ^ 2)) ^ 2 := by
    have hidentity : 36 * (Lambda / (6 * s ^ 2)) ^ 2 = Lambda ^ 2 / s ^ 4 := by
      field_simp [hsne]
      ring
    rw [hidentity]
    exact hmargin
  exact norm_sum_hilbertRenewal_le_of_analyticSineAmbientClass_of_curveEnvelopes
    hn hr B A W H step x (Lambda / (6 * s ^ 2)) (3 * Lambda * ell)
    (3 * Lambda * ell) hstep hreach hgood hc hprefactor' hmargin'
    cNew cOld aNew aOld omegaNew omegaOld betaNew betaOld
    hfreqNew hfreqOld hbudgetNew hbudgetOld hnewEnvelope holdEnvelope
    (by simpa using hseparation)

/-- The shell-renewal estimate applies uniformly throughout a curve-norm
tube around a center whose cross-separation margin is `Lambda / (2 s^2)`.
The `Lambda / (3 s^2)` tube radius leaves exactly the paper's
`Lambda / (6 s^2)` separation required by the population-kernel estimate. -/
theorem norm_sum_hilbertRenewal_le_of_centerSeparatedCurveTube
    {n r d L : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (B A W H step x Lambda s : ℝ) (ell : ℝ) (hstep : 0 < step)
    (hreach : 2 * (n : ℝ) ^ 5 ≤ step * L)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d L B A W H ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) step x)
    (hLambda : 0 < Lambda) (hs : 0 < s)
    (hprefactor : Lambda * ell / Real.sqrt (r : ℝ) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ Lambda ^ 2 / s ^ 4)
    (center : ℝ → EuclideanSpace ℝ (Fin r))
    (cNew cOld : EuclideanSpace ℝ (Fin r))
    (aNew aOld : Fin n → EuclideanSpace ℝ (Fin r))
    (omegaNew omegaOld betaNew betaOld : Fin n → ℝ)
    (hfreqNew : ∀ j, |omegaNew j| ≤ 1)
    (hfreqOld : ∀ j, |omegaOld j| ≤ 1)
    (hbudgetNew : ‖cNew‖ + analyticSineColumnFrobeniusNorm aNew ≤ (n : ℝ) ^ 4)
    (hbudgetOld : ‖cOld‖ + analyticSineColumnFrobeniusNorm aOld ≤ (n : ℝ) ^ 4)
    (hcenter : ∀ xy : deterministicTubeRenewalSourceSquare,
      Lambda / (2 * s ^ 2) ≤
        ‖center xy.1.1 - analyticSineCurve cOld aOld omegaOld betaOld xy.2.1‖ /
          Real.sqrt (r : ℝ))
    (hnewEnvelope : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖analyticSineCurve cNew aNew omegaNew betaNew t‖ /
        Real.sqrt (r : ℝ) ≤ 3 * Lambda * ell)
    (holdEnvelope : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖analyticSineCurve cOld aOld omegaOld betaOld t‖ /
        Real.sqrt (r : ℝ) ≤ 3 * Lambda * ell)
    (htube : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖analyticSineCurve cNew aNew omegaNew betaNew t - center t‖ /
        Real.sqrt (r : ℝ) ≤ Lambda / (3 * s ^ 2)) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (fun t i ↦ analyticSineCurve cNew aNew omegaNew betaNew t i)
        (fun t i ↦ analyticSineCurve cOld aOld omegaOld betaOld t i)
        (initializationOuterFeatureMatrix n r z k)
        (continuous_analyticSineCurveCoordinateFunction cNew aNew omegaNew betaNew)
        (continuous_analyticSineCurveCoordinateFunction cOld aOld omegaOld betaOld)‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) *
          (analyticSineAmbientGridApproximationError n r d aNew step +
            analyticSineAmbientGridApproximationError n r d aOld step) +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  apply norm_sum_hilbertRenewal_le_of_shellSeparatedAnalyticPair
    hn hr B A W H step x Lambda s ell hstep hreach hgood hLambda hs hprefactor hmargin
    cNew cOld aNew aOld omegaNew omegaOld betaNew betaOld
    hfreqNew hfreqOld hbudgetNew hbudgetOld hnewEnvelope holdEnvelope
  have hcenter' : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      Lambda / (2 * s ^ 2) ≤
        ‖center t - analyticSineCurve cOld aOld omegaOld betaOld u‖ /
          Real.sqrt (r : ℝ) := by
    intro t ht u hu
    let xy : deterministicTubeRenewalSourceSquare := (⟨t, ht⟩, ⟨u, hu⟩)
    simpa only [xy] using hcenter xy
  have hseparation := normalizedEuclideanChord_ge_of_centerMargin_tube hr Lambda s hs center
    (analyticSineCurve cNew aNew omegaNew betaNew)
    (fun y ↦ analyticSineCurve cOld aOld omegaOld betaOld y)
    hcenter' htube
  intro xy
  exact hseparation xy.1.1 xy.1.2 xy.2.1 xy.2.2

/-- The manuscript degree and mesh schedule make the ambient analytic-grid
approximation error at most `n⁻²⁵`, uniformly over the `n^4` coefficient ball. -/
theorem analyticSineAmbientGridApproximationError_le_n25_of_schedule
    (Dnet : ℕ) {n r : ℕ} (hn : 2 ≤ n) (hr : (r : ℝ) ≤ 2 * (n : ℝ))
    (hready : AnalyticCurveNetCalibrationReady (41 + Dnet) 1 n)
    (htwo : (2 : ℝ) ^
      (analyticCurveNetTaylorDegree (41 + Dnet) n + 1) ≤ (n : ℝ))
    (hexptwo : Real.exp 2 ≤ (n : ℝ))
    (hlarge : 280 ≤ (n : ℝ) ^ 4)
    {step : ℝ} (hstep0 : 0 ≤ step)
    (hstep : step ≤ 66 / (n : ℝ) ^ 32)
    (c : EuclideanSpace ℝ (Fin r))
    (a : Fin n → EuclideanSpace ℝ (Fin r))
    (hbudget : ‖c‖ + analyticSineColumnFrobeniusNorm a ≤ (n : ℝ) ^ 4) :
    analyticSineAmbientGridApproximationError n r
      (analyticCurveNetTaylorDegree (41 + Dnet) n) a step ≤ 1 / (n : ℝ) ^ 25 := by
  let d := analyticCurveNetTaylorDegree (41 + Dnet) n
  have hnpos : 0 < (n : ℝ) := by positivity
  have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hnreal)
  have hFnonneg : 0 ≤ analyticSineColumnFrobeniusNorm a := by
    unfold analyticSineColumnFrobeniusNorm
    positivity
  have hFbudget : analyticSineColumnFrobeniusNorm a ≤ (n : ℝ) ^ 4 := by
    linarith [hbudget, norm_nonneg c]
  have hambient : Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a ≤
      16 * (n : ℝ) ^ 8 := by
    calc
      _ ≤ (n : ℝ) * analyticSineColumnFrobeniusNorm a :=
        mul_le_mul_of_nonneg_right hsqrt hFnonneg
      _ ≤ (n : ℝ) * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hFbudget (by positivity)
      _ = (n : ℝ) ^ 5 := by ring
      _ ≤ (n : ℝ) ^ 8 := by
        exact pow_le_pow_right₀ hnreal (by omega)
      _ ≤ 16 * (n : ℝ) ^ 8 := by
        nlinarith [pow_nonneg (show 0 ≤ (n : ℝ) from by positivity) 8]
  have hready' : AnalyticCurveNetCalibrationReady
      (8 + 30 + 1 + Dnet + 2) 1 n := by
    simpa only [show 8 + 30 + 1 + Dnet + 2 = 41 + Dnet by omega] using hready
  have hfacRem := analyticCurveNetTaylorDegree_remainder_le 8 30 1 Dnet n hn hready'
  have hd1 : 1 ≤ d := by
    have hrdy : 2 * ((1 + 1 : ℕ) : ℝ) ≤
        10 * ((41 + Dnet : ℕ) : ℝ) * Real.log n /
          Real.log (Real.log n) := by
      simpa only [AnalyticCurveNetCalibrationReady, Nat.cast_add, Nat.cast_one] using
        hready.1
    have hceil := Nat.le_ceil
      (10 * ((41 + Dnet : ℕ) : ℝ) * Real.log n / Real.log (Real.log n))
    have hdreal : (1 : ℝ) ≤ (d : ℝ) := by
      calc
        (1 : ℝ) ≤ 10 * ((41 + Dnet : ℕ) : ℝ) * Real.log n /
            Real.log (Real.log n) := by linarith
        _ ≤ (d : ℝ) := by
          simpa only [d, analyticCurveNetTaylorDegree] using hceil
    exact_mod_cast hdreal
  have hfacRem' : (2 * (n : ℝ) ^ 9) / (d.factorial : ℝ) ≤
      1 / (n : ℝ) ^ 32 := by
    simpa only [show 8 + 30 + 1 + Dnet + 2 = 41 + Dnet by omega,
      show 8 + 1 = 9 by omega, show 30 + 2 = 32 by omega,
      Nat.sub_add_cancel hd1, d] using hfacRem
  have hTaylorRatio : (2 : ℝ) ^ (d + 1) / (d.factorial : ℝ) ≤
      1 / (2 * (n : ℝ) ^ 40) := by
    have hfacpos : 0 < (d.factorial : ℝ) := by positivity
    calc
      (2 : ℝ) ^ (d + 1) / (d.factorial : ℝ) ≤
          (n : ℝ) / (d.factorial : ℝ) :=
        div_le_div_of_nonneg_right htwo hfacpos.le
      _ = ((n : ℝ) / (2 * (n : ℝ) ^ 9)) *
          ((2 * (n : ℝ) ^ 9) / (d.factorial : ℝ)) := by
            field_simp [hnpos.ne', hfacpos.ne']
      _ ≤ ((n : ℝ) / (2 * (n : ℝ) ^ 9)) * (1 / (n : ℝ) ^ 32) := by gcongr
      _ = 1 / (2 * (n : ℝ) ^ 40) := by field_simp
  have hsqrtr : Real.sqrt (r : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg ((n : ℝ) - 2)]
  have hnat : ∀ m : ℕ, m ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        calc
          m + 1 ≤ 2 ^ m + 1 := Nat.add_le_add_right ih 1
          _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add_left Nat.one_le_two_pow _
          _ = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
  have hdcast : ((d + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hdpow : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
      exact_mod_cast hnat (d + 1)
    exact hdpow.trans htwo
  have hsqrtrd : Real.sqrt ((r * (d + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · push_cast
      calc
        (r : ℝ) * ((d : ℝ) + 1) ≤ (2 * (n : ℝ)) * (n : ℝ) := by
          exact mul_le_mul hr (by simpa using hdcast) (by positivity) (by positivity)
        _ ≤ (2 * (n : ℝ)) ^ 2 := by nlinarith
  have hsum : (∑ k ∈ Finset.range (d + 1),
      (2 : ℝ) ^ k / k.factorial) ≤ (n : ℝ) :=
    (analyticTaylorValueSeries_le_exp_two d).trans hexptwo
  have herror : analyticSineAmbientGridApproximationError n r d a step ≤
      8 / (n : ℝ) ^ 32 + 132 / (n : ℝ) ^ 29 := by
    unfold analyticSineAmbientGridApproximationError
    calc
      _ = (Real.sqrt (n : ℝ) * analyticSineColumnFrobeniusNorm a) *
          ((2 : ℝ) ^ (d + 1) / (d.factorial : ℝ)) +
          (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
            (Real.sqrt r * (Real.sqrt (r * (d + 1) : ℕ) * step)) := by ring
      _ ≤ (16 * (n : ℝ) ^ 8) * (1 / (2 * (n : ℝ) ^ 40)) +
          (n : ℝ) * ((n : ℝ) * ((2 * (n : ℝ)) * step)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hambient (by positivity) |>.trans
            (mul_le_mul_of_nonneg_left hTaylorRatio (by positivity))
        · gcongr
      _ ≤ (16 * (n : ℝ) ^ 8) * (1 / (2 * (n : ℝ) ^ 40)) +
          (n : ℝ) * ((n : ℝ) * ((2 * (n : ℝ)) *
            (66 / (n : ℝ) ^ 32))) := by gcongr
      _ = 8 / (n : ℝ) ^ 32 + 132 / (n : ℝ) ^ 29 := by
        field_simp [hnpos.ne']
        ring
  calc
    analyticSineAmbientGridApproximationError n r d a step ≤
        8 / (n : ℝ) ^ 32 + 132 / (n : ℝ) ^ 29 := herror
    _ ≤ 1 / (n : ℝ) ^ 25 := by
      have hden : 0 < (n : ℝ) ^ 32 := pow_pos hnpos 32
      apply le_of_mul_le_mul_right _ hden
      calc
        _ = 8 + 132 * (n : ℝ) ^ 3 := by
          field_simp [hnpos.ne']
        _ ≤ (n : ℝ) ^ 7 := by
          nlinarith [hlarge, one_le_pow₀ hnreal (n := 3)]
        _ = (1 / (n : ℝ) ^ 25) * (n : ℝ) ^ 32 := by
          field_simp [hnpos.ne']

/-! Fixed degree and mesh choices for the ambient radius-n^5 renewal grid. -/

def deterministicTubeRenewalTaylorDegree (Dnet n : ℕ) : ℕ :=
  analyticCurveNetTaylorDegree (41 + Dnet) n

def deterministicTubeRenewalGridParameter (n : ℕ) : ℕ :=
  analyticCurveNetPolynomialGridParameter 40 n

def deterministicTubeRenewalGridStep (n : ℕ) : ℝ :=
  (2 * (n : ℝ) ^ 5 + 1) / (deterministicTubeRenewalGridParameter n : ℝ)

/-- The ambient coefficient box is reached with a mesh small enough for the
n^-25 analytic approximation error. -/
theorem deterministicTubeRenewalGridStep_schedule_bounds
    {n : ℕ} (hn : 2 ≤ n) :
    0 < deterministicTubeRenewalGridStep n ∧
      2 * (n : ℝ) ^ 5 ≤
        deterministicTubeRenewalGridStep n *
          (deterministicTubeRenewalGridParameter n : ℝ) ∧
      deterministicTubeRenewalGridStep n ≤ 66 / (n : ℝ) ^ 32 := by
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : 0 < (n : ℝ) := by positivity
  have hL : 0 < deterministicTubeRenewalGridParameter n := by
    unfold deterministicTubeRenewalGridParameter
    exact analyticCurveNetPolynomialGridParameter_pos (by norm_num) hn
  have hLreal : 0 < (deterministicTubeRenewalGridParameter n : ℝ) := by
    exact_mod_cast hL
  have hLcast : (deterministicTubeRenewalGridParameter n : ℝ) =
      (n : ℝ) ^ 40 - 1 := by
    unfold deterministicTubeRenewalGridParameter analyticCurveNetPolynomialGridParameter
    have hone : 1 ≤ n ^ 40 := one_le_pow₀ (by omega)
    rw [Nat.cast_sub hone]
    norm_num
  have hLlower : (n : ℝ) ^ 40 / 2 ≤
      (deterministicTubeRenewalGridParameter n : ℝ) := by
    rw [hLcast]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpowtwo : (2 : ℝ) ≤ (n : ℝ) ^ 40 :=
      hn2.trans (le_self_pow₀ hnreal (by omega))
    linarith
  have hstepPos : 0 < deterministicTubeRenewalGridStep n := by
    unfold deterministicTubeRenewalGridStep
    exact div_pos (by positivity) hLreal
  have hstepEq : deterministicTubeRenewalGridStep n *
      (deterministicTubeRenewalGridParameter n : ℝ) =
        2 * (n : ℝ) ^ 5 + 1 := by
    unfold deterministicTubeRenewalGridStep
    field_simp [hLreal.ne']
  have hnum : 2 * (n : ℝ) ^ 5 + 1 ≤ 3 * (n : ℝ) ^ 5 := by
    have hone : 1 ≤ (n : ℝ) ^ 5 := one_le_pow₀ hnreal
    linarith
  have hstepSmall : deterministicTubeRenewalGridStep n ≤ 6 / (n : ℝ) ^ 35 := by
    unfold deterministicTubeRenewalGridStep
    apply (div_le_iff₀ hLreal).2
    calc
      2 * (n : ℝ) ^ 5 + 1 ≤ 3 * (n : ℝ) ^ 5 := hnum
      _ = (6 / (n : ℝ) ^ 35) * ((n : ℝ) ^ 40 / 2) := by
        field_simp [hnpos.ne']
        ring
      _ ≤ (6 / (n : ℝ) ^ 35) *
          (deterministicTubeRenewalGridParameter n : ℝ) :=
        mul_le_mul_of_nonneg_left hLlower (by positivity)
  have hstepBound : deterministicTubeRenewalGridStep n ≤ 66 / (n : ℝ) ^ 32 := by
    calc
      deterministicTubeRenewalGridStep n ≤ 6 / (n : ℝ) ^ 35 := hstepSmall
      _ ≤ 66 / (n : ℝ) ^ 32 := by
        field_simp [hnpos.ne']
        nlinarith [one_le_pow₀ hnreal (n := 3)]
  exact ⟨hstepPos, by rw [hstepEq]; linarith, hstepBound⟩

/-- The fixed ambient grid has uniformly negligible approximation error on
the full `n^4` analytic coefficient ball at logarithmic hidden rank. -/
theorem eventually_analyticSineAmbientGridApproximationError_le_n25
    (Dnet : ℕ) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (c : EuclideanSpace ℝ (Fin (logarithmicHiddenRank R n)))
        (a : Fin n → EuclideanSpace ℝ (Fin (logarithmicHiddenRank R n))),
      ‖c‖ + analyticSineColumnFrobeniusNorm a ≤ (n : ℝ) ^ 4 →
      analyticSineAmbientGridApproximationError n (logarithmicHiddenRank R n)
        (deterministicTubeRenewalTaylorDegree Dnet n) a
        (deterministicTubeRenewalGridStep n) ≤ 1 / (n : ℝ) ^ 25 := by
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have hready := eventually_analyticCurveNetCalibrationReady (41 + Dnet) 1 (by omega)
  have htwo := eventually_analyticCurveNetTaylorDegree_two_pow_le (41 + Dnet) (by omega)
  have hexp : ∀ᶠ n : ℕ in atTop, Real.exp 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 2))
  have hlarge : ∀ᶠ n : ℕ in atTop, (280 : ℝ) ≤ (n : ℝ) ^ 4 :=
    ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 280)
  filter_upwards [eventually_ge_atTop 2, hrank, hready, htwo, hexp, hlarge] with
    n hn hrank hready htwo hexp hlarge
  intro c a hbudget
  have hstep := deterministicTubeRenewalGridStep_schedule_bounds hn
  exact analyticSineAmbientGridApproximationError_le_n25_of_schedule
    Dnet hn hrank hready htwo hexp hlarge hstep.1.le hstep.2.2 c a hbudget

#print axioms eventually_analyticSineAmbientGridApproximationError_le_n25

theorem measureReal_initializationPostKickAnalyticTaylorGridHilbertBadEvent_fixedAmbientRenewalSchedule_le
    {Dnet r n : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0)
    (hell : 0 < Real.log (Real.log n))
    (hready : MixedAnalyticCurveNetRenewalHoeffdingReadyAtRank 38 0 1 Dnet r n) :
    let d := deterministicTubeRenewalTaylorDegree Dnet n
    let L := deterministicTubeRenewalGridParameter n
    let step := deterministicTubeRenewalGridStep n
    let T := (n : ℝ) ^ ((1 : ℝ) / 5)
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickAnalyticTaylorGridHilbertBadEvent
        n r d L ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) step (T / 2)) ≤
      Real.exp (-(T / 4)) := by
  dsimp
  simpa only [deterministicTubeRenewalTaylorDegree,
    deterministicTubeRenewalGridParameter, deterministicTubeRenewalGridStep,
    show 38 + 0 + 1 + Dnet + 2 = 41 + Dnet by omega,
    show 38 + 0 + 2 = 40 by omega] using
    (measureReal_initializationPostKickAnalyticTaylorGridHilbertBadEvent_renewalSchedule_le
      (K := 38) (M := 0) (N₀ := 1) (D := Dnet) hn hr hell hready
      ((n : ℝ) ^ 5) ((n : ℝ) ^ 5)
      ((2 * (n : ℝ) ^ 5 + 1) /
        (analyticCurveNetPolynomialGridParameter 40 n : ℝ)))

/-- The fixed ambient-grid renewal event has an unconditional three-charge
failure budget at the logarithmic-rank schedule. No curve or score hypothesis
is needed to construct this event. -/
theorem eventually_measureReal_fixedAmbientRenewalGoodEvent_compl_le
    (Dnet : ℕ) {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickHilbertRenewalGoodEvent n r
          (deterministicTubeRenewalTaylorDegree Dnet n)
          (deterministicTubeRenewalGridParameter n) B B W B
          ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) (deterministicTubeRenewalGridStep n)
          ((n : ℝ) ^ ((1 : ℝ) / 5) / 2))ᶜ ≤
        q + ((n : ℝ) ^ (20 : ℝ))⁻¹ +
          Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
  have hfull := eventually_fullEntryGaussianFailureBudget_sharedQuantile_logarithmicRank_le
    (R := R) (D := D + 5) (by linarith) (by linarith)
  have hrows := eventually_outerRowFourthConcreteGoodEvent_failure_measureReal_le_inverseWidthPow
    R 20 hR (by norm_num)
  have hready := eventually_mixedAnalyticCurveNetRenewalHoeffdingReady_logarithmicRank
    38 0 1 Dnet (by linarith : 0 ≤ R)
  have hrank : ∀ᶠ n : ℕ in atTop, 0 < logarithmicHiddenRank R n :=
    (tendsto_logarithmicHiddenRank_atTop (by linarith : 0 < R)).eventually
      (eventually_gt_atTop 0)
  have hloglog : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (n : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_gt_atTop 0)
  filter_upwards [eventually_ge_atTop 2, hfull, hrows, hready, hrank, hloglog] with
    n hn hfull hrows hready hrank hloglog
  dsimp only at hfull hrows ⊢
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hfullENN := measure_fullEntryEvent_compl_le_gaussianBudget n r B B W B
    hB hB hW hB
  have hfullReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfullENN
  rw [ENNReal.toReal_ofReal (fullEntryGaussianFailureBudget_nonneg n r B B W B)]
    at hfullReal
  have hgrid :=
    measureReal_initializationPostKickAnalyticTaylorGridHilbertBadEvent_fixedAmbientRenewalSchedule_le
      (Dnet := Dnet) hn (by omega : r ≠ 0) hloglog hready
  exact measureReal_initializationPostKickHilbertRenewalGoodEvent_compl_le n r
    (deterministicTubeRenewalTaylorDegree Dnet n) (deterministicTubeRenewalGridParameter n)
    B B W B ((n : ℝ) ^ 5) ((n : ℝ) ^ 5) (deterministicTubeRenewalGridStep n)
    ((n : ℝ) ^ ((1 : ℝ) / 5) / 2) q (((n : ℝ) ^ (20 : ℝ))⁻¹)
    (Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)))
    (hfullReal.trans hfull) hrows hgrid

#print axioms eventually_measureReal_fixedAmbientRenewalGoodEvent_compl_le

/-- The selected shell and renewal exponents discharge both scalar population
margins in the analytic-class Hilbert estimate.  The rank premise is exactly
the manuscript condition `r ≥ (log n)^2`; the eventual rank-schedule wrapper
below supplies it from any exponent `R ≥ 2`. -/
theorem eventually_analyticTubeRenewalPopulationMargins
    {Ksh deltaExp lambda : ℝ}
    (hKsh : 0 ≤ Ksh) (hdelta : 0 < deltaExp)
    (hlambda : 2 * Ksh + (1 / 2) + deltaExp ≤ lambda) :
    ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, (Real.log (n : ℝ)) ^ 2 ≤ (r : ℝ) →
        5000 * Real.log (n : ℝ) ≤
            36 * (((Real.log (n : ℝ)) ^ lambda / 2) *
              (Real.log (n : ℝ)) ^ (-2 * Ksh)) ^ 2 ∧
          ((3 * (Real.log (n : ℝ)) ^ lambda *
                (Real.log (n : ℝ)) ^ (2 * Ksh) +
              (Real.log (n : ℝ)) ^ Ksh) /
              (6 * Real.sqrt (r : ℝ))) ≤ (n : ℝ) ^ 2 := by
  let E : ℝ := lambda + 2 * Ksh
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpoly : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ E) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2 : ℝ) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop E (by norm_num : (0 : ℝ) < 2)).comp_tendsto
        tendsto_natCast_atTop_atTop
  have hslack : Tendsto
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (2 * deltaExp)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * deltaExp)).comp hlog
  have hslackLarge : ∀ᶠ n : ℕ in atTop,
      5000 ≤ (Real.log (n : ℝ)) ^ (2 * deltaExp) :=
    hslack.eventually (eventually_ge_atTop (5000 : ℝ))
  have hlogLarge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hpoly.eventuallyLE, hslackLarge, hlogLarge]
    with n hpoly hslack hlog
  let s : ℝ := Real.log (n : ℝ)
  let Lambda : ℝ := s ^ lambda
  have hspos : 0 < s := by dsimp [s]; linarith
  have hsone : 1 ≤ s := by dsimp [s]; exact hlog
  have hslack' : 5000 ≤ s ^ (2 * deltaExp) := by
    simpa only [s] using hslack
  have hpoly' : s ^ E ≤ (n : ℝ) ^ (2 : ℝ) := by
    have habs : |s ^ E| ≤ |(n : ℝ) ^ (2 : ℝ)| := by
      simpa only [s, Function.comp_apply, Real.norm_eq_abs] using hpoly
    rw [abs_of_nonneg (Real.rpow_nonneg hspos.le _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at habs
    exact habs
  have hpolyNat : s ^ E ≤ (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact hpoly'
  have hexponent : 1 + 2 * deltaExp ≤ 2 * lambda - 4 * Ksh := by
    nlinarith
  have hpower : s ^ (1 + 2 * deltaExp) ≤ s ^ (2 * lambda - 4 * Ksh) :=
    Real.rpow_le_rpow_of_exponent_le hsone hexponent
  have hmarginBase : 5000 * s ≤ s ^ (1 + 2 * deltaExp) := by
    calc
      5000 * s ≤ s * (s ^ (2 * deltaExp)) := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hslack' hspos.le
      _ = s ^ (1 + 2 * deltaExp) := by
        rw [Real.rpow_add hspos, Real.rpow_one]
  have hratio : Lambda * s ^ (-2 * Ksh) = s ^ (lambda - 2 * Ksh) := by
    dsimp [Lambda]
    rw [← Real.rpow_add hspos]
    congr 1; ring
  have hratioSq : (s ^ (lambda - 2 * Ksh)) ^ 2 =
      s ^ ((lambda - 2 * Ksh) * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hspos.le]
    congr 1
  have hmarginEq :
      36 * ((Lambda / 2) * s ^ (-2 * Ksh)) ^ 2 =
        9 * s ^ (2 * lambda - 4 * Ksh) := by
    calc
      36 * ((Lambda / 2) * s ^ (-2 * Ksh)) ^ 2 =
          9 * (s ^ (lambda - 2 * Ksh)) ^ 2 := by rw [← hratio]; ring
      _ = 9 * s ^ ((lambda - 2 * Ksh) * 2) := by rw [hratioSq]
      _ = 9 * s ^ (2 * lambda - 4 * Ksh) := by
        rw [show (lambda - 2 * Ksh) * 2 = 2 * lambda - 4 * Ksh by ring]
  have hmargin :
      5000 * s ≤ 36 * ((Lambda / 2) * s ^ (-2 * Ksh)) ^ 2 := by
    calc
      5000 * s ≤ s ^ (1 + 2 * deltaExp) := hmarginBase
      _ ≤ s ^ (2 * lambda - 4 * Ksh) := hpower
      _ ≤ 9 * s ^ (2 * lambda - 4 * Ksh) := by
        have : 0 ≤ s ^ (2 * lambda - 4 * Ksh) := Real.rpow_nonneg hspos.le _
        nlinarith
      _ = 36 * ((Lambda / 2) * s ^ (-2 * Ksh)) ^ 2 := hmarginEq.symm
  have hLambda : 1 ≤ Lambda := by
    dsimp [Lambda]
    apply Real.one_le_rpow hsone
    linarith
  have hKpow : s ^ Ksh ≤ s ^ (2 * Ksh) :=
    Real.rpow_le_rpow_of_exponent_le hsone (by linarith)
  have hterm : s ^ Ksh ≤ Lambda * s ^ (2 * Ksh) := by
    calc
      s ^ Ksh ≤ s ^ (2 * Ksh) := hKpow
      _ ≤ Lambda * s ^ (2 * Ksh) :=
        by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hLambda (Real.rpow_nonneg hspos.le _)
  have hupper :
      3 * Lambda * s ^ (2 * Ksh) + s ^ Ksh ≤
        4 * Lambda * s ^ (2 * Ksh) := by
    nlinarith [hterm]
  have hproduct : Lambda * s ^ (2 * Ksh) = s ^ E := by
    dsimp [Lambda, E]
    rw [← Real.rpow_add hspos]
  have hupper' :
      3 * Lambda * s ^ (2 * Ksh) + s ^ Ksh ≤ 4 * (n : ℝ) ^ 2 := by
    calc
      3 * Lambda * s ^ (2 * Ksh) + s ^ Ksh ≤
          4 * Lambda * s ^ (2 * Ksh) := hupper
      _ = 4 * (Lambda * s ^ (2 * Ksh)) := by ring
      _ = 4 * s ^ E := by rw [hproduct]
      _ ≤ 4 * (n : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hpolyNat (by norm_num)
  intro r hrank
  have hrnonneg : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hroot : s ≤ Real.sqrt (r : ℝ) := by
    apply (sq_le_sq₀ hspos.le (Real.sqrt_nonneg _)).mp
    calc
      s ^ 2 ≤ (r : ℝ) := hrank
      _ = (Real.sqrt (r : ℝ)) ^ 2 := (Real.sq_sqrt hrnonneg).symm
  have hrootone : 1 ≤ Real.sqrt (r : ℝ) := hsone.trans hroot
  have hden : 0 < 6 * Real.sqrt (r : ℝ) := by positivity
  have hratioUpper :
      3 * Lambda * s ^ (2 * Ksh) + s ^ Ksh ≤
        6 * Real.sqrt (r : ℝ) * (n : ℝ) ^ 2 := by
    calc
      3 * Lambda * s ^ (2 * Ksh) + s ^ Ksh ≤ 4 * (n : ℝ) ^ 2 := hupper'
      _ ≤ 6 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
      _ ≤ 6 * Real.sqrt (r : ℝ) * (n : ℝ) ^ 2 := by
        calc
          6 * (n : ℝ) ^ 2 = 1 * (6 * (n : ℝ) ^ 2) := by ring
          _ ≤ Real.sqrt (r : ℝ) * (6 * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hrootone (by positivity)
          _ = 6 * Real.sqrt (r : ℝ) * (n : ℝ) ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · simpa [s, Lambda, mul_assoc] using hmargin
  · exact (div_le_iff₀ hden).2
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using hratioUpper)

/-- The paper's selected `K_sh` and `lambda` schedule, with
`r = ceil((log n)^R)`, satisfies both analytic-class population margins for
all sufficiently large widths whenever `R ≥ 2`. -/
theorem eventually_selectedTubeRenewalPopulationMargins
    {D : ℕ} {zeta Ktgt deltaExp R : ℝ}
    (hdelta : 0 < deltaExp) (hR : 2 ≤ R) :
    ∀ᶠ n : ℕ in atTop,
      5000 * Real.log (n : ℝ) ≤
          36 * (((Real.log (n : ℝ)) ^
              (selectedLambdaExponent zeta Ktgt
                (selectedShellExponent (D : ℝ) deltaExp) deltaExp) / 2) *
            (Real.log (n : ℝ)) ^
              (-2 * selectedShellExponent (D : ℝ) deltaExp)) ^ 2 ∧
        ((3 * (Real.log (n : ℝ)) ^
              (selectedLambdaExponent zeta Ktgt
                (selectedShellExponent (D : ℝ) deltaExp) deltaExp) *
              (Real.log (n : ℝ)) ^
                (2 * selectedShellExponent (D : ℝ) deltaExp) +
            (Real.log (n : ℝ)) ^ selectedShellExponent (D : ℝ) deltaExp) /
            (6 * Real.sqrt (logarithmicHiddenRank R n : ℝ))) ≤ (n : ℝ) ^ 2 := by
  have hKsh : 0 ≤ selectedShellExponent (D : ℝ) deltaExp := by
    unfold selectedShellExponent
    positivity
  have hlambda :
      2 * selectedShellExponent (D : ℝ) deltaExp + (1 / 2) + deltaExp ≤
        selectedLambdaExponent zeta Ktgt
          (selectedShellExponent (D : ℝ) deltaExp) deltaExp := by
    unfold selectedLambdaExponent
    exact le_max_right _ _
  have hmargins := eventually_analyticTubeRenewalPopulationMargins
    hKsh hdelta hlambda
  have hrank := eventually_logarithmicHiddenRank_cast_ge_log_sq hR
  filter_upwards [hmargins, hrank] with n hmargins hrank
  exact hmargins (logarithmicHiddenRank R n) hrank

/-- The same selected schedule supplies the actual deterministic-tube lower
cross-separation constant `Lambda / 6`; the weaker `Lambda / 2` margin above
is only the literal first-kick separation. -/
theorem eventually_selectedTubeRenewalTubePopulationMargins
    {D : ℕ} {zeta Ktgt deltaExp R : ℝ}
    (hdelta : 0 < deltaExp) (hR : 2 ≤ R) :
    ∀ᶠ n : ℕ in atTop,
      5000 * Real.log (n : ℝ) ≤
          36 * (((Real.log (n : ℝ)) ^
              (selectedLambdaExponent zeta Ktgt
                (selectedShellExponent (D : ℝ) deltaExp) deltaExp) / 6) *
            (Real.log (n : ℝ)) ^
              (-2 * selectedShellExponent (D : ℝ) deltaExp)) ^ 2 ∧
        ((3 * (Real.log (n : ℝ)) ^
              (selectedLambdaExponent zeta Ktgt
                (selectedShellExponent (D : ℝ) deltaExp) deltaExp) *
              (Real.log (n : ℝ)) ^
                (2 * selectedShellExponent (D : ℝ) deltaExp) +
            (Real.log (n : ℝ)) ^ selectedShellExponent (D : ℝ) deltaExp) /
            (6 * Real.sqrt (logarithmicHiddenRank R n : ℝ))) ≤ (n : ℝ) ^ 2 := by
  let Ksh := selectedShellExponent (D : ℝ) deltaExp
  let lambda := selectedLambdaExponent zeta Ktgt Ksh deltaExp
  have hlambda : 2 * Ksh + (1 / 2) + deltaExp ≤ lambda := by
    dsimp [lambda]
    exact le_max_right _ _
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexponent : 0 < 2 * lambda - 4 * Ksh - 1 := by linarith
  have hlarge : ∀ᶠ n : ℕ in atTop,
      5000 ≤ (Real.log (n : ℝ)) ^ (2 * lambda - 4 * Ksh - 1) :=
    ((tendsto_rpow_atTop hexponent).comp hlog).eventually
      (eventually_ge_atTop (5000 : ℝ))
  have hlogLarge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop (1 : ℝ))
  have hmargins := eventually_selectedTubeRenewalPopulationMargins
    (D := D) (zeta := zeta) (Ktgt := Ktgt) (R := R) hdelta hR
  filter_upwards [hlarge, hlogLarge, hmargins] with n hlarge hlogLarge hmargins
  refine ⟨?_, hmargins.2⟩
  let s := Real.log (n : ℝ)
  have hspos : 0 < s := by dsimp [s]; linarith
  have hratio : s ^ lambda * s ^ (-2 * Ksh) = s ^ (lambda - 2 * Ksh) := by
    rw [← Real.rpow_add hspos]
    congr 1
    ring
  have hratioSq : (s ^ (lambda - 2 * Ksh)) ^ 2 =
      s ^ ((lambda - 2 * Ksh) * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hspos.le]
    norm_num
  have hexact : 36 * ((s ^ lambda / 6) * s ^ (-2 * Ksh)) ^ 2 =
      s ^ (2 * lambda - 4 * Ksh) := by
    calc
      _ = (s ^ lambda * s ^ (-2 * Ksh)) ^ 2 := by ring
      _ = (s ^ (lambda - 2 * Ksh)) ^ 2 := by rw [hratio]
      _ = s ^ ((lambda - 2 * Ksh) * 2) := hratioSq
      _ = s ^ (2 * lambda - 4 * Ksh) := by congr 1; ring
  have hmarginBase : 5000 * s ≤ s ^ (2 * lambda - 4 * Ksh) := by
    calc
      5000 * s ≤ s ^ (2 * lambda - 4 * Ksh - 1) * s :=
        mul_le_mul_of_nonneg_right (by simpa [s] using hlarge) hspos.le
      _ = s ^ (2 * lambda - 4 * Ksh) := by
        calc
          s ^ (2 * lambda - 4 * Ksh - 1) * s =
              s ^ (2 * lambda - 4 * Ksh - 1) * s ^ (1 : ℝ) := by
                rw [Real.rpow_one]
          _ = s ^ (2 * lambda - 4 * Ksh - 1 + 1) := by
            rw [← Real.rpow_add hspos]
          _ = s ^ (2 * lambda - 4 * Ksh) := by congr 1; ring
  have hmargin : 5000 * Real.log (n : ℝ) ≤
      36 * ((s ^ lambda / 6) * s ^ (-2 * Ksh)) ^ 2 := by
    calc
      5000 * Real.log (n : ℝ) = 5000 * s := by rfl
      _ ≤ s ^ (2 * lambda - 4 * Ksh) := hmarginBase
      _ = 36 * ((s ^ lambda / 6) * s ^ (-2 * Ksh)) ^ 2 := hexact.symm
  simpa [Ksh, lambda, s] using hmargin

#print axioms initializedPointScore_oldNewSeparation_on_trainableBall
#print axioms norm_sum_hilbertRenewal_le_of_initializedPointScore_candidateBall

end

end MMNNTrain
