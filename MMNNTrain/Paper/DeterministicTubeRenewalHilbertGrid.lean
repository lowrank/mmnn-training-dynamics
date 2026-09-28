import MMNNTrain.InitializationPostKickAnalyticCurveNetGoodEvent
import MMNNTrain.InitializationPostKickMixedAnalyticCurveNetSchedule
import MMNNTrain.InitializationOuterFeatureMatrixConditionalLaw
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertRow

/-!
# Hilbert concentration on the existing analytic Taylor grid

This is the finite-grid concentration interface for `lem: deterministic tube
renewal`. It reuses the project's explicit Taylor coefficient grid and the
three-block actual-mean-centered Hilbert row; no second net construction is
introduced.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem continuous_postKickAnalyticTaylorCoefficientGrid
    (r d L : ℕ) (R step : ℝ)
    (u : analyticCoefficientGridIndex (r * (d + 1)) L) :
    Continuous (postKickAnalyticTaylorCoefficientGrid r d L R step u) := by
  unfold postKickAnalyticTaylorCoefficientGrid analyticTaylorCoefficientGridCurve
    analyticRawTaylorJetCurve
  fun_prop

private theorem renewal_accuracy_exponent_grid
    {n : ℕ} (hn : 0 < n) :
    postKickMixedRenewalHoeffdingAccuracy n ^ 2 * (n : ℝ) / 2 =
      (n : ℝ) ^ ((1 : ℝ) / 5) / 2 := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold postKickMixedRenewalHoeffdingAccuracy
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hnreal.le]
  rw [show (-(2 : ℝ) / 5) * ((2 : ℕ) : ℝ) = -(4 : ℝ) / 5 by norm_num]
  calc
    (n : ℝ) ^ (-(4 : ℝ) / 5) * (n : ℝ) / 2 =
        ((n : ℝ) ^ (-(4 : ℝ) / 5) * (n : ℝ) ^ (1 : ℝ)) / 2 := by
          rw [Real.rpow_one]
    _ = (n : ℝ) ^ (-(4 : ℝ) / 5 + 1) / 2 := by
      rw [Real.rpow_add hnreal]
    _ = (n : ℝ) ^ ((1 : ℝ) / 5) / 2 := by norm_num

/-- The event that some pair of Taylor-grid centers has a large centered
three-block Hilbert renewal row. -/
def postKickAnalyticTaylorGridHilbertBadEvent
    (n r d L : ℕ) (Rnew Rold step x : ℝ) :
    Set (Fin n → ℝ × (Fin r → ℝ)) :=
  ⋃ ij : analyticCoefficientGridIndex (r * (d + 1)) L ×
      analyticCoefficientGridIndex (r * (d + 1)) L,
    {rows | hilbertBernsteinRadius
        ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤
      ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k (postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
        (postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
        (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
        (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
        (rows k)‖}

/-- The finite Taylor-grid Hilbert tail is a Borel event in the row array. -/
theorem measurableSet_postKickAnalyticTaylorGridHilbertBadEvent
    {n r d L : ℕ} (Rnew Rold step x : ℝ) :
    MeasurableSet
      (postKickAnalyticTaylorGridHilbertBadEvent n r d L Rnew Rold step x) := by
  unfold postKickAnalyticTaylorGridHilbertBadEvent
  apply MeasurableSet.iUnion
  intro ij
  let Theta := postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1
  let Psi := postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2
  have hTheta : Continuous Theta :=
    continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1
  have hPsi : Continuous Psi :=
    continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2
  have hcenter (k : Fin n) : Continuous
      (fun p : ℝ × (Fin r → ℝ) ↦
        deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
          k Theta Psi hTheta hPsi p) := by
    exact (continuous_deterministicTubeRenewalThreeBlockRowL2
      Theta Psi hTheta hPsi).sub continuous_const
  have hsum : Continuous
      (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
        ∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
          k Theta Psi hTheta hPsi (rows k)) := by
    exact continuous_finsetSum Finset.univ fun k _ ↦
      (hcenter k).comp (continuous_apply k)
  have hnorm := continuous_norm.comp hsum
  apply measurableSet_le measurable_const hnorm.measurable

/-- Transfer one realized curve pair from its Taylor-grid center to the
actual-mean-centered empirical row sum. The only sample input is the existing
row-energy cap; the cost is the proved rowwise Lipschitz constant times `n`. -/
theorem norm_sum_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_le_of_grid_event_not_bad
    {n r d Lgrid : ℕ} (hr : r ≠ 0)
    (Rnew Rold step x : ℝ)
    (Theta Psi : ℝ → Fin r → ℝ)
    (hTheta : Continuous Theta) (hPsi : Continuous Psi)
    (rows : Fin n → ℝ × (Fin r → ℝ))
    (hnotbad : rows ∉ postKickAnalyticTaylorGridHilbertBadEvent
      n r d Lgrid Rnew Rold step x)
    (u v : analyticCoefficientGridIndex (r * (d + 1)) Lgrid)
    {deltaTheta deltaPsi : ℝ} (hdeltaTheta : 0 ≤ deltaTheta)
    (hdeltaPsi : 0 ≤ deltaPsi)
    (hThetaClose : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |Theta a i - postKickAnalyticTaylorCoefficientGrid r d Lgrid Rnew step u a i| ≤
        deltaTheta)
    (hPsiClose : ∀ b ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      |Psi b i - postKickAnalyticTaylorCoefficientGrid r d Lgrid Rold step v b i| ≤
        deltaPsi)
    (hweight : ∀ k : Fin n,
      ‖(WithLp.toLp 2 (rows k).2 : EuclideanSpace ℝ (Fin r))‖ ≤ 1) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k Theta Psi hTheta hPsi (rows k)‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) * (deltaTheta + deltaPsi) := by
  let ThetaGrid := postKickAnalyticTaylorCoefficientGrid r d Lgrid Rnew step u
  let PsiGrid := postKickAnalyticTaylorCoefficientGrid r d Lgrid Rold step v
  have hThetaGrid : Continuous ThetaGrid :=
    continuous_postKickAnalyticTaylorCoefficientGrid r d Lgrid Rnew step u
  have hPsiGrid : Continuous PsiGrid :=
    continuous_postKickAnalyticTaylorCoefficientGrid r d Lgrid Rold step v
  let radius := hilbertBernsteinRadius
    ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x
  let C := 16 * (r : ℝ) * (deltaTheta + deltaPsi)
  let actual : Fin n → deterministicTubeRenewalHilbertSchmidtSpace r :=
    fun k ↦ deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
      k Theta Psi hTheta hPsi (rows k)
  let center : Fin n → deterministicTubeRenewalHilbertSchmidtSpace r :=
    fun k ↦ deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
      k ThetaGrid PsiGrid hThetaGrid hPsiGrid (rows k)
  have hgridNot : ¬ radius ≤ ‖∑ k, center k‖ := by
    intro hlarge
    apply hnotbad
    unfold postKickAnalyticTaylorGridHilbertBadEvent
    exact Set.mem_iUnion.mpr ⟨(u, v), by simpa [center, ThetaGrid, PsiGrid, radius] using hlarge⟩
  have hgrid : ‖∑ k, center k‖ ≤ radius := le_of_not_ge hgridNot
  have hterm (k : Fin n) : ‖actual k - center k‖ ≤ C := by
    have h := norm_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_sub_le_of_weight_norm
      hr k Theta ThetaGrid Psi PsiGrid hTheta hThetaGrid hPsi hPsiGrid
      hdeltaTheta hdeltaPsi
      (by simpa [ThetaGrid] using hThetaClose)
      (by simpa [PsiGrid] using hPsiClose)
      (rows k) (hweight k)
    simpa [actual, center, C, ThetaGrid, PsiGrid] using h
  have hdecomp : ∑ k, actual k = ∑ k, center k + ∑ k, (actual k - center k) := by
    simp only [Finset.sum_sub_distrib]
    abel
  have hsumTerm : ∑ k : Fin n, ‖actual k - center k‖ ≤ ∑ k : Fin n, C := by
    apply Finset.sum_le_sum
    intro k _
    exact hterm k
  calc
    ‖∑ k, actual k‖ = ‖∑ k, center k + ∑ k, (actual k - center k)‖ := by
      rw [← hdecomp]
    _ ≤ ‖∑ k, center k‖ + ‖∑ k, (actual k - center k)‖ := norm_add_le _ _
    _ ≤ radius + ∑ k, ‖actual k - center k‖ :=
      add_le_add hgrid (norm_sum_le _ _)
    _ ≤ radius + ∑ k : Fin n, C := by
      simpa [add_comm] using add_le_add_right hsumTerm radius
    _ = radius + (n : ℝ) * C := by simp
    _ = radius + 16 * (n : ℝ) * (r : ℝ) * (deltaTheta + deltaPsi) := by
      simp [C, radius]
      ring

/-- Substitute the literal first-kick/initial curve pair after the analytic
Taylor-grid event has been controlled. Full entry supplies the two existing
curve covers; the row-energy event pays only the samplewise interpolation
error. -/
def initializationPostKickAnalyticTaylorGridHilbertBadEvent
    (n r d L : ℕ) (Rnew Rold step x : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationOuterFeatureMatrix n r ⁻¹'
    postKickAnalyticTaylorGridHilbertBadEvent n r d L Rnew Rold step x

theorem norm_sum_initializationPostFirstKickThreeBlockRowL2PairMeanCentered_le_of_grid_good
    (target : RealTrigPolynomial) {n r d Lgrid : ℕ} (hr : r ≠ 0)
    (B A W H expansion step x : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ)
    (hfull : z ∈ fullEntryEvent n r B A W H)
    (hrowGood : z ∈ initializationOuterRowFourthConcreteGoodEvent n r)
    (hstep : 0 < step)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * Lgrid)
    (holdReach : 2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤
      step * Lgrid)
    (hnotbad : z ∉ initializationPostKickAnalyticTaylorGridHilbertBadEvent
      n r d Lgrid
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion)
      (initializationInitialAnalyticTaylorCoefficientRadius n r H) step x) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap z).continuous_toFun
        (initializationOuterFeatureMatrix n r z k)‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        32 * (n : ℝ) * (r : ℝ) *
          postKickMixedAnalyticCurveCommonApproximationError
            target n r d B A W H step expansion := by
  let Rnew := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  let Rold := initializationInitialAnalyticTaylorCoefficientRadius n r H
  let D := postKickMixedAnalyticCurveCommonApproximationError
    target n r d B A W H step expansion
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap target expansion z
  let Psi := initializationInitialHiddenCurveContinuousMap z
  let rows := initializationOuterFeatureMatrix n r z
  have hD : 0 ≤ D := by
    dsimp [D, postKickMixedAnalyticCurveCommonApproximationError,
      postKickAnalyticCurveGridApproximationError]
    positivity
  have hnewCover : ∃ u : analyticCoefficientGridIndex (r * (d + 1)) Lgrid,
      ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
        |Theta a i - postKickAnalyticTaylorCoefficientGrid
          r d Lgrid Rnew step u a i| ≤ D := by
    obtain ⟨u, hu⟩ := fullEntryEvent_exists_analyticTaylorCoefficientGridCurve_close
      d Lgrid B A W H hB hA hW hH z hfull target expansion hstep hnewReach
    refine ⟨u, ?_⟩
    intro a ha i
    exact (hu a ha i).trans (by
      dsimp [D, Rnew, postKickMixedAnalyticCurveCommonApproximationError]
      apply le_max_of_le_left
      dsimp [postKickAnalyticCurveGridApproximationError]
      gcongr
      exact fullEntryEvent_initializationPostFirstKickAnalyticColumn_frobenius_le
        B A W H hB hA hW hH z hfull target expansion)
  have holdCover : ∃ v : analyticCoefficientGridIndex (r * (d + 1)) Lgrid,
      ∀ b ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
        |Psi b i - postKickAnalyticTaylorCoefficientGrid
          r d Lgrid Rold step v b i| ≤ D := by
    obtain ⟨v, hv⟩ := fullEntryEvent_exists_initialAnalyticTaylorCoefficientGridCurve_close
      d Lgrid B A W H hH z hfull hstep holdReach
    refine ⟨v, ?_⟩
    intro b hb i
    exact (hv b hb i).trans (by
      dsimp [D, Rold, postKickMixedAnalyticCurveCommonApproximationError]
      apply le_max_of_le_right
      dsimp [postKickAnalyticCurveGridApproximationError]
      gcongr
      exact fullEntryEvent_initializationInitialAnalyticColumn_frobenius_le
        B A W H hH z hfull)
  obtain ⟨u, hu⟩ := hnewCover
  obtain ⟨v, hv⟩ := holdCover
  have hrowsNotBad : rows ∉ postKickAnalyticTaylorGridHilbertBadEvent
      n r d Lgrid Rnew Rold step x := by
    simpa [rows, initializationPostKickAnalyticTaylorGridHilbertBadEvent] using hnotbad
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
  have htransfer := norm_sum_deterministicTubeRenewalThreeBlockRowL2PairMeanCentered_le_of_grid_event_not_bad
    (n := n) (r := r) (d := d) (Lgrid := Lgrid) hr Rnew Rold step x Theta Psi
    (by dsimp [Theta]; exact Theta.continuous_toFun)
    (by dsimp [Psi]; exact Psi.continuous_toFun)
    rows hrowsNotBad u v hD hD
    (by simpa [Theta, Rnew] using hu)
    (by simpa [Psi, Rold] using hv) hweight
  calc
    _ ≤ hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        16 * (n : ℝ) * (r : ℝ) * (D + D) := by
      simpa [Theta, Psi, rows, D, Rnew, Rold] using htransfer
    _ = hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        32 * (n : ℝ) * (r : ℝ) * D := by ring

/-- The existing deterministic Taylor coefficient grid supports the
three-block Hilbert--Bernstein route. Every new/old polynomial-center pair is
union-bounded under the complete product row law, centered by its exact row
mean, without requiring separation at the net centers. -/
theorem measureReal_postKickAnalyticTaylorGrid_deterministicTubeRenewalMeanCentered_le
    {n r d L : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (Rnew Rold step x : ℝ) (hx : 0 < x) :
    let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    (Measure.pi μ).real
      (⋃ ij : analyticCoefficientGridIndex (r * (d + 1)) L ×
          analyticCoefficientGridIndex (r * (d + 1)) L,
        {rows | hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x ≤
            ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
              k (postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
              (postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
              (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
              (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
              (rows k)‖}) ≤
      Fintype.card
        (analyticCoefficientGridIndex (r * (d + 1)) L ×
          analyticCoefficientGridIndex (r * (d + 1)) L) *
        (2 * Real.exp (-x)) := by
  dsimp
  let I := analyticCoefficientGridIndex (r * (d + 1)) L
  let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)
  let Theta : I × I → ℝ → Fin r → ℝ := fun ij ↦
    postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1
  let Psi : I × I → ℝ → Fin r → ℝ := fun ij ↦
    postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2
  have hTheta : ∀ ij, Continuous (Theta ij) := by
    intro ij
    exact continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1
  have hPsi : ∀ ij, Continuous (Psi ij) := by
    intro ij
    exact continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2
  simpa [Theta, Psi, μ, I, card_analyticCoefficientGridIndex,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
    (measureReal_iUnion_norm_ge_le_deterministicTubeRenewalRowPairMeanCentered_pi
      (n := n) (r := r) (ι := I × I) hn hr Theta Psi hTheta hPsi x hx)

/-- The actual-row Hilbert tail on the manuscript Taylor grid is negligible
at the existing renewal schedule. We reuse its entropy calculation and keep
the source-endpoint mesh factor from the older budget as slack. -/
theorem measureReal_postKickAnalyticTaylorGrid_renewalSchedule_le
    {K M N₀ D r n : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0)
    (hell : 0 < Real.log (Real.log n))
    (hready : MixedAnalyticCurveNetRenewalHoeffdingReadyAtRank
      K M N₀ D r n)
    (Rnew Rold step : ℝ) :
    let d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n
    let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
    let T := (n : ℝ) ^ ((1 : ℝ) / 5)
    let μ : Fin n → Measure (ℝ × (Fin r → ℝ)) := fun k ↦
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)
    (Measure.pi μ).real
      (⋃ ij : analyticCoefficientGridIndex (r * (d + 1)) L ×
          analyticCoefficientGridIndex (r * (d + 1)) L,
        {rows | hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 (T / 2) ≤
            ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
              k (postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
              (postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
              (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
              (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
              (rows k)‖}) ≤
      Real.exp (-(T / 4)) := by
  dsimp
  let A : ℕ := K + M + N₀ + D + 2
  let P : ℕ := K + M + 2
  let d : ℕ := analyticCurveNetTaylorDegree A n
  let L : ℕ := analyticCurveNetPolynomialGridParameter P n
  let T : ℝ := (n : ℝ) ^ ((1 : ℝ) / 5)
  let eps : ℝ := postKickMixedRenewalHoeffdingAccuracy n
  have hn0 : n ≠ 0 := by omega
  have hT : 0 < T := by dsimp [T]; positivity
  have hgrid := measureReal_postKickAnalyticTaylorGrid_deterministicTubeRenewalMeanCentered_le
    (n := n) (r := r) (d := d) (L := L) hn0 hr Rnew Rold step (T / 2)
    (by positivity)
  let gridCard : ℝ :=
    (((L + 1) ^ (r * (d + 1)) : ℕ) : ℝ)
  have hgrid' :
      (Measure.pi (fun k : Fin n ↦
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).map
              (initializationOuterFeatureRowPair n r k))).real
        (⋃ ij : analyticCoefficientGridIndex (r * (d + 1)) L ×
            analyticCoefficientGridIndex (r * (d + 1)) L,
          {rows | hilbertBernsteinRadius
            ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 (T / 2) ≤
              ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
                k (postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
                  (postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
                  (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rnew step ij.1)
                  (continuous_postKickAnalyticTaylorCoefficientGrid r d L Rold step ij.2)
                (rows k)‖}) ≤ gridCard ^ 2 * (2 * Real.exp (-(T / 2))) := by
    calc
      _ ≤ Fintype.card
          (analyticCoefficientGridIndex (r * (d + 1)) L ×
            analyticCoefficientGridIndex (r * (d + 1)) L) *
          (2 * Real.exp (-(T / 2))) := by
        simpa [T] using hgrid
      _ = gridCard ^ 2 * (2 * Real.exp (-(T / 2))) := by
        rw [Fintype.card_prod]
        simp [gridCard]
        ring
  have hacc : eps ^ 2 * (n : ℝ) / 2 = T / 2 := by
    dsimp [eps, T]
    exact renewal_accuracy_exponent_grid (by omega)
  have hbudget := postKickMixedAnalyticCurveNetFailureBudget_renewalSchedule_le_atRank
    K M N₀ D r n hn hell hready
  have hbudget' :
      postKickMixedAnalyticCurveNetFailureBudget n r d L (n ^ 25 - 1) eps ≤
        Real.exp (-(T / 4)) := by
    simpa only [d, L, A, P, eps, T] using hbudget
  have hN : 1 ≤ n ^ 25 - 1 + 1 := by
    have hn1 : 1 ≤ n := by omega
    have hpow : 1 ≤ n ^ 25 := one_le_pow₀ hn1
    omega
  have hmesh : 1 ≤ (((n ^ 25 - 1 + 1) ^ 2 : ℕ) : ℝ) := by
    have hpow : 1 ≤ (n ^ 25 - 1 + 1) ^ 2 := one_le_pow₀ hN
    exact_mod_cast hpow
  have hfactor :
      gridCard ^ 2 * (2 * Real.exp (-(T / 2))) ≤
        gridCard ^ 2 * (((n ^ 25 - 1 + 1) ^ 2 : ℕ) : ℝ) *
          (2 * Real.exp (-(T / 2))) := by
    have hnonneg : 0 ≤ gridCard ^ 2 * (2 * Real.exp (-(T / 2))) := by
      positivity
    calc
      gridCard ^ 2 * (2 * Real.exp (-(T / 2))) =
          (gridCard ^ 2 * (2 * Real.exp (-(T / 2)))) * 1 := by ring
      _ ≤ (gridCard ^ 2 * (2 * Real.exp (-(T / 2)))) *
          (((n ^ 25 - 1 + 1 : ℕ) ^ 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hmesh hnonneg
      _ = gridCard ^ 2 * (((n ^ 25 - 1 + 1 : ℕ) ^ 2 : ℕ) : ℝ) *
          (2 * Real.exp (-(T / 2))) := by ring
  calc
    _ ≤ gridCard ^ 2 * (2 * Real.exp (-(T / 2))) := hgrid'
    _ ≤ postKickMixedAnalyticCurveNetFailureBudget n r d L (n ^ 25 - 1) eps := by
      unfold postKickMixedAnalyticCurveNetFailureBudget gridCard
      rw [hacc]
      exact hfactor
    _ ≤ Real.exp (-(T / 4)) := hbudget'

/-- The product row-law tail transports exactly to the full initialized
experiment through the existing law of the complete outer-row array. -/
theorem measureReal_initializationPostKickAnalyticTaylorGridHilbertBadEvent_renewalSchedule_le
    {K M N₀ D r n : ℕ} (hn : 2 ≤ n) (hr : r ≠ 0)
    (hell : 0 < Real.log (Real.log n))
    (hready : MixedAnalyticCurveNetRenewalHoeffdingReadyAtRank
      K M N₀ D r n)
    (Rnew Rold step : ℝ) :
    let d := analyticCurveNetTaylorDegree (K + M + N₀ + D + 2) n
    let L := analyticCurveNetPolynomialGridParameter (K + M + 2) n
    let T := (n : ℝ) ^ ((1 : ℝ) / 5)
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickAnalyticTaylorGridHilbertBadEvent
        n r d L Rnew Rold step (T / 2)) ≤
      Real.exp (-(T / 4)) := by
  dsimp
  let A : ℕ := K + M + N₀ + D + 2
  let P : ℕ := K + M + 2
  let d : ℕ := analyticCurveNetTaylorDegree A n
  let L : ℕ := analyticCurveNetPolynomialGridParameter P n
  let T : ℝ := (n : ℝ) ^ ((1 : ℝ) / 5)
  have hgrid := measureReal_postKickAnalyticTaylorGrid_renewalSchedule_le
    (n := n) (r := r) hn hr hell hready Rnew Rold step
  unfold initializationPostKickAnalyticTaylorGridHilbertBadEvent
  rw [← map_measureReal_apply]
  · rw [initialization_outerFeatureMatrix_map_eq_pi_rowPair n r]
    simpa [postKickAnalyticTaylorGridHilbertBadEvent, d, L, T] using hgrid
  · exact measurable_initializationOuterFeatureMatrix n r
  · exact measurableSet_postKickAnalyticTaylorGridHilbertBadEvent
      (n := n) (r := r) (d := d) (L := L) Rnew Rold step (T / 2)

/-- The initialization event on which full entry, the row-moment bounds, and
the simultaneous Hilbert-grid estimate all hold. -/
def initializationPostKickHilbertRenewalGoodEvent
    (n r d L : ℕ) (B A W H Rnew Rold step x : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  fullEntryEvent n r B A W H ∩
    (initializationOuterRowFourthConcreteGoodEvent n r ∩
      (initializationPostKickAnalyticTaylorGridHilbertBadEvent
        n r d L Rnew Rold step x)ᶜ)

/-- This event is measurable in the literal initialization coordinates. -/
theorem measurableSet_initializationPostKickHilbertRenewalGoodEvent
    (n r d L : ℕ) (B A W H Rnew Rold step x : ℝ) :
    MeasurableSet
      (initializationPostKickHilbertRenewalGoodEvent
        n r d L B A W H Rnew Rold step x) := by
  have hrow : MeasurableSet (initializationOuterRowFourthConcreteGoodEvent n r) := by
    rw [← outerRowFourthEnvironmentGoodEvent_preimage_eq n r]
    exact (measurableSet_outerRowFourthEnvironmentGoodEvent n r).preimage
      (continuous_nonAmplitudeEnvironmentTuple n r).measurable
  have hgrid : MeasurableSet
      (initializationPostKickAnalyticTaylorGridHilbertBadEvent
        n r d L Rnew Rold step x) := by
    unfold initializationPostKickAnalyticTaylorGridHilbertBadEvent
    exact (measurableSet_postKickAnalyticTaylorGridHilbertBadEvent
      (n := n) (r := r) (d := d) (L := L) Rnew Rold step x).preimage
        (measurable_initializationOuterFeatureMatrix n r)
  exact (measurableSet_fullEntryEvent n r B A W H).inter
    (hrow.inter hgrid.compl)

/-- The three failure sources for the Hilbert renewal event add without any
independence assumption. -/
theorem measureReal_initializationPostKickHilbertRenewalGoodEvent_compl_le
    (n r d L : ℕ) (B A W H Rnew Rold step x failureFull failureRows failureGrid : ℝ)
    (hfull :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H)ᶜ ≤ failureFull)
    (hrows :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ ≤ failureRows)
    (hgrid :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickAnalyticTaylorGridHilbertBadEvent
          n r d L Rnew Rold step x) ≤ failureGrid) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickHilbertRenewalGoodEvent
        n r d L B A W H Rnew Rold step x)ᶜ ≤
      failureFull + failureRows + failureGrid := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let entry := fullEntryEvent n r B A W H
  let rows := initializationOuterRowFourthConcreteGoodEvent n r
  let grid := initializationPostKickAnalyticTaylorGridHilbertBadEvent
    n r d L Rnew Rold step x
  have hsubset :
      (initializationPostKickHilbertRenewalGoodEvent
        n r d L B A W H Rnew Rold step x)ᶜ ⊆ entryᶜ ∪ (rowsᶜ ∪ grid) := by
    intro z hz
    change ¬ (z ∈ entry ∧ z ∈ rows ∧ z ∉ grid) at hz
    change z ∈ entryᶜ ∪ (rowsᶜ ∪ grid)
    simp only [Set.mem_union, Set.mem_compl_iff]
    tauto
  calc
    μ.real (initializationPostKickHilbertRenewalGoodEvent
        n r d L B A W H Rnew Rold step x)ᶜ ≤
      μ.real (entryᶜ ∪ (rowsᶜ ∪ grid)) :=
        measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real entryᶜ + μ.real (rowsᶜ ∪ grid) := measureReal_union_le _ _
    _ ≤ μ.real entryᶜ + (μ.real rowsᶜ + μ.real grid) :=
      add_le_add le_rfl (measureReal_union_le _ _)
    _ = μ.real entryᶜ + μ.real rowsᶜ + μ.real grid := by ring
    _ ≤ failureFull + failureRows + failureGrid := by
      linarith

/-- Consequently the measurable joint renewal event has the corresponding
explicit success-probability lower bound. -/
theorem measureReal_initializationPostKickHilbertRenewalGoodEvent_lower
    (n r d L : ℕ) (B A W H Rnew Rold step x failureFull failureRows failureGrid : ℝ)
    (hfull :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H)ᶜ ≤ failureFull)
    (hrows :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ ≤ failureRows)
    (hgrid :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickAnalyticTaylorGridHilbertBadEvent
          n r d L Rnew Rold step x) ≤ failureGrid) :
    1 - (failureFull + failureRows + failureGrid) ≤
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickHilbertRenewalGoodEvent
          n r d L B A W H Rnew Rold step x) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  let good := initializationPostKickHilbertRenewalGoodEvent
    n r d L B A W H Rnew Rold step x
  have hmeas : MeasurableSet good := by
    exact measurableSet_initializationPostKickHilbertRenewalGoodEvent
      n r d L B A W H Rnew Rold step x
  have hsum : μ.real good + μ.real goodᶜ = 1 := by
    exact probReal_add_probReal_compl hmeas
  have hbad := measureReal_initializationPostKickHilbertRenewalGoodEvent_compl_le
    n r d L B A W H Rnew Rold step x failureFull failureRows failureGrid
    hfull hrows hgrid
  linarith

/-- On the joint event, the literal first-kick/initial pair obeys the
Hilbert-renewal interpolation estimate with its exact scheduled mesh error. -/
theorem norm_sum_initializationPostFirstKickThreeBlockRowL2PairMeanCentered_le_of_hilbertRenewalGoodEvent
    (target : RealTrigPolynomial) {n r d Lgrid : ℕ} (hr : r ≠ 0)
    (B A W H expansion step x : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * Lgrid)
    (holdReach :
      2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤ step * Lgrid)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d Lgrid B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion)
      (initializationInitialAnalyticTaylorCoefficientRadius n r H) step x) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2PairMeanCentered
        k (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap z).continuous_toFun
        (initializationOuterFeatureMatrix n r z k)‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        32 * (n : ℝ) * (r : ℝ) *
          postKickMixedAnalyticCurveCommonApproximationError
            target n r d B A W H step expansion := by
  exact norm_sum_initializationPostFirstKickThreeBlockRowL2PairMeanCentered_le_of_grid_good
    target hr B A W H expansion step x hB hA hW hH z hgood.1 hgood.2.1 hstep
    hnewReach holdReach hgood.2.2

end

end MMNNTrain
