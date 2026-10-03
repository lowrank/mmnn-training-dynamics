import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMixedKernelAmplitudeCorrection
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickDeterministicAnalyticCurveGridCover

/-!
# Deterministic analytic cover of the initial hidden curve

The initial hidden curve has the same finite analytic-sine form as the
post-kick curve.  On full entry its raw Taylor coefficients lie in an explicit
box, so the existing deterministic coefficient grid covers it without using
the sampled outer rows.
-/

namespace MMNNTrain

open Set

noncomputable section

def initializationInitialAnalyticCenter {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦ (decodeInitialization z).2.hiddenBias i)

def initializationInitialAnalyticColumn {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦ (decodeInitialization z).2.hiddenWeight i j)

def initializationInitialAnalyticFrequency {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) : Fin n → ℝ :=
  (decodeInitialization z).1.innerFrequency

def initializationInitialAnalyticPhase {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) : Fin n → ℝ :=
  (decodeInitialization z).1.innerPhase

theorem initializationInitialHiddenCurveContinuousMap_eq_analyticSineCurve
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (x : ℝ) :
    initializationInitialHiddenCurveContinuousMap z x =
      fun i ↦ analyticSineCurve
        (initializationInitialAnalyticCenter z)
        (initializationInitialAnalyticColumn z)
        (initializationInitialAnalyticFrequency z)
        (initializationInitialAnalyticPhase z) x i := by
  funext i
  simp [initializationInitialHiddenCurveContinuousMap_apply, hiddenCurve,
    hiddenCoordinate, innerFeature, analyticSineCurve, affineSine,
    initializationInitialAnalyticCenter, initializationInitialAnalyticColumn,
    initializationInitialAnalyticFrequency, initializationInitialAnalyticPhase, mul_comm]

theorem fullEntryEvent_initializationInitialAnalyticFrequency_abs_le_one
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    ∀ j, |initializationInitialAnalyticFrequency z j| ≤ 1 := by
  intro j
  apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
  exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
    (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz)

theorem fullEntryEvent_initializationInitialAnalyticCenter_apply_abs_le
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (i : Fin r) :
    |initializationInitialAnalyticCenter z i| ≤ H := by
  exact (fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz).2.1 i |>.le

theorem fullEntryEvent_initializationInitialAnalyticColumn_apply_abs_le
    {n r : ℕ} (B A W H : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (j : Fin n) (i : Fin r) :
    |initializationInitialAnalyticColumn z j i| ≤ H := by
  exact (fullEntryEvent_decoded_remainingTrainable_bounds B A W H z hz).2.2 i j |>.le

theorem fullEntryEvent_initializationInitialAnalyticColumn_frobenius_le
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) :
    analyticSineColumnFrobeniusNorm (initializationInitialAnalyticColumn z) ≤
      Real.sqrt ((n : ℝ) * (r : ℝ) * H ^ 2) := by
  have hcolumn (j : Fin n) :
      ‖initializationInitialAnalyticColumn z j‖ ^ 2 ≤ (r : ℝ) * H ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc
      ∑ i, ‖initializationInitialAnalyticColumn z j i‖ ^ 2 ≤
          ∑ _i : Fin r, H ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hH).2
          (fullEntryEvent_initializationInitialAnalyticColumn_apply_abs_le
            B A W H z hz j i)
      _ = (r : ℝ) * H ^ 2 := by simp
  unfold analyticSineColumnFrobeniusNorm
  apply Real.sqrt_le_sqrt
  calc
    ∑ j, ‖initializationInitialAnalyticColumn z j‖ ^ 2 ≤
        ∑ _j : Fin n, (r : ℝ) * H ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact hcolumn j
    _ = (n : ℝ) * (r : ℝ) * H ^ 2 := by simp [mul_assoc]

theorem fullEntryEvent_initializationInitialHiddenCurve_apply_abs_le
    {n r : ℕ} (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H) (x : ℝ) (i : Fin r) :
    |initializationInitialHiddenCurveContinuousMap z x i| ≤ ((n : ℝ) + 1) * H := by
  simp only [initializationInitialHiddenCurveContinuousMap_apply,
    hiddenCurve, hiddenCoordinate, innerFeature]
  calc
    |(decodeInitialization z).2.hiddenBias i +
        ∑ j, (decodeInitialization z).2.hiddenWeight i j *
          Real.sin ((decodeInitialization z).1.innerFrequency j * x +
            (decodeInitialization z).1.innerPhase j)| ≤
      |(decodeInitialization z).2.hiddenBias i| +
        ∑ j, |(decodeInitialization z).2.hiddenWeight i j *
          Real.sin ((decodeInitialization z).1.innerFrequency j * x +
            (decodeInitialization z).1.innerPhase j)| := by
      calc
        _ ≤ |(decodeInitialization z).2.hiddenBias i| +
            |∑ j, (decodeInitialization z).2.hiddenWeight i j *
              Real.sin ((decodeInitialization z).1.innerFrequency j * x +
                (decodeInitialization z).1.innerPhase j)| := abs_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ H + ∑ _j : Fin n, H := by
      apply add_le_add
      · exact fullEntryEvent_initializationInitialAnalyticCenter_apply_abs_le
          B A W H z hz i
      · apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact (mul_le_mul
          (fullEntryEvent_initializationInitialAnalyticColumn_apply_abs_le
            B A W H z hz j i)
          (Real.abs_sin_le_one _) (abs_nonneg _) hH).trans_eq (mul_one H)
    _ = ((n : ℝ) + 1) * H := by simp; ring

/-- Common scalar radius for every raw Taylor coefficient of the initial
hidden curve. -/
def initializationInitialAnalyticTaylorCoefficientRadius
    (n r : ℕ) (H : ℝ) : ℝ :=
  max (((n : ℝ) + 1) * H)
    (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) * (r : ℝ) * H ^ 2))

theorem fullEntryEvent_initializationInitialAnalyticTaylorCoefficient_abs_le
    {n r : ℕ} (d : ℕ) (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (k : Fin (d + 1)) (i : Fin r) :
    |iteratedDerivWithin k.1
        (analyticSineCurve
          (initializationInitialAnalyticCenter z)
          (initializationInitialAnalyticColumn z)
          (initializationInitialAnalyticFrequency z)
          (initializationInitialAnalyticPhase z))
        (Icc (-1 : ℝ) 1) (-1) i| ≤
      initializationInitialAnalyticTaylorCoefficientRadius n r H := by
  let c := initializationInitialAnalyticCenter z
  let a := initializationInitialAnalyticColumn z
  let omega := initializationInitialAnalyticFrequency z
  let beta := initializationInitialAnalyticPhase z
  by_cases hk : k.1 = 0
  · simp only [hk, iteratedDerivWithin_zero]
    have hcurve := fullEntryEvent_initializationInitialHiddenCurve_apply_abs_le
      B A W H hH z hz (-1) i
    rw [initializationInitialHiddenCurveContinuousMap_eq_analyticSineCurve] at hcurve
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
          k.1 hkpos c a omega beta
            (fullEntryEvent_initializationInitialAnalyticFrequency_abs_le_one
              B A W H z hz) (-1)
      _ ≤ Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) * (r : ℝ) * H ^ 2) := by
        gcongr
        exact fullEntryEvent_initializationInitialAnalyticColumn_frobenius_le
          B A W H hH z hz
      _ ≤ initializationInitialAnalyticTaylorCoefficientRadius n r H :=
        le_max_right _ _

/-- Full entry inserts the literal initial curve into a deterministic Taylor
coefficient net. -/
theorem fullEntryEvent_exists_initialAnalyticTaylorCoefficientGridCurve_close
    {n r : ℕ} (d L : ℕ) (B A W H : ℝ) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    {step : ℝ} (hstep : 0 < step)
    (hreach : 2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤
      step * L) :
    ∃ u : analyticCoefficientGridIndex (r * (d + 1)) L,
      ∀ x ∈ Icc (-1 : ℝ) 1, ∀ i : Fin r,
        |initializationInitialHiddenCurveContinuousMap z x i -
          analyticTaylorCoefficientGridCurve r d L
            (initializationInitialAnalyticTaylorCoefficientRadius n r H)
            step u x i| ≤
        (Real.sqrt (n : ℝ) *
            analyticSineColumnFrobeniusNorm
              (initializationInitialAnalyticColumn z)) *
              2 ^ (d + 1) / d.factorial +
          (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
            (Real.sqrt r * (Real.sqrt (r * (d + 1) : ℕ) * step)) := by
  obtain ⟨u, hu⟩ := exists_analyticTaylorCoefficientGridCurve_uniform_approximation
    d L (initializationInitialAnalyticCenter z)
      (initializationInitialAnalyticColumn z)
      (initializationInitialAnalyticFrequency z)
      (initializationInitialAnalyticPhase z)
      (fullEntryEvent_initializationInitialAnalyticFrequency_abs_le_one
        B A W H z hz) hstep hreach
      (fullEntryEvent_initializationInitialAnalyticTaylorCoefficient_abs_le
        d B A W H hH z hz)
  refine ⟨u, ?_⟩
  intro x hx i
  rw [initializationInitialHiddenCurveContinuousMap_eq_analyticSineCurve]
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le
    (analyticSineCurve
        (initializationInitialAnalyticCenter z)
        (initializationInitialAnalyticColumn z)
        (initializationInitialAnalyticFrequency z)
        (initializationInitialAnalyticPhase z) x -
      analyticTaylorCoefficientGridCurve r d L
        (initializationInitialAnalyticTaylorCoefficientRadius n r H)
        step u x) i).trans (hu x hx)

end

end MMNNTrain
