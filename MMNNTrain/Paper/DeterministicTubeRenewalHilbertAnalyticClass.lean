import MMNNTrain.InitializationDeterministicAnalyticCurveGridBridge
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertGrid

/-!
# Uniform Hilbert renewal control on the manuscript analytic class

The fixed coefficient grid of radius `n^5` covers every unit-frequency sine
curve whose center-plus-Frobenius budget is at most `n^4`.  The existing
finite-grid Hilbert event and row-energy cap then give one estimate uniform
over the entire deterministic class.  Taylor and coefficient-quantization
errors remain explicit; no shell membership is inferred here.
-/

namespace MMNNTrain

open Set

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

end

end MMNNTrain
