import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickAnalyticCurveNetGoodEvent
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetSchedule
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickPointScoreSeparation
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixConditionalLaw
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertRow

/-!
## Mathematical correspondence

Role: Paper-specific renewal proof step.
Mathematical content: Applies Hilbert-row concentration on the existing analytic Taylor grid and
transfers the grid event to first-kick curves.
Lean entry:
`norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_score_and_initialCurveEnvelope`.
Manuscript references (secondary): `lem: deterministic tube renewal`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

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

/-- On the joint event and under the manuscript chord margin, the uncentered
three-block empirical row is controlled by concentration, interpolation, and
the exact `n⁻²¹` population bias. -/
theorem norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent
    (target : RealTrigPolynomial) {n r d Lgrid : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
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
      (initializationInitialAnalyticTaylorCoefficientRadius n r H) step x)
    (hsep : ∀ xy : deterministicTubeRenewalSourceSquare,
      0 < ∑ i,
        ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
            xy.1.1 i -
          (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2)
    (hprefactor : ∀ xy : deterministicTubeRenewalSourceSquare,
      (outerWeightVariance r : ℝ) * Real.sqrt (∑ i,
        ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
            xy.1.1 i -
          (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2) / 2 ≤
        (n : ℝ) ^ 2)
    (hmargin : ∀ xy : deterministicTubeRenewalSourceSquare,
      5000 * Real.log n ≤ 216 * ((outerWeightVariance r : ℝ) *
        ∑ i,
          ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
              xy.1.1 i -
            (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2 / 2)) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationOuterFeatureMatrix n r z k)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap z).continuous_toFun‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        32 * (n : ℝ) * (r : ℝ) *
          postKickMixedAnalyticCurveCommonApproximationError
            target n r d B A W H step expansion +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap target expansion z
  let Psi := initializationInitialHiddenCurveContinuousMap z
  have hTheta : Continuous Theta := by
    dsimp [Theta]
    exact (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
  have hPsi : Continuous Psi := by
    dsimp [Psi]
    exact (initializationInitialHiddenCurveContinuousMap z).continuous_toFun
  let row : Fin n → deterministicTubeRenewalHilbertSchmidtSpace r := fun k ↦
    deterministicTubeRenewalThreeBlockRowL2 Theta Psi
      (initializationOuterFeatureMatrix n r z k) hTheta hPsi
  let mean : Fin n → deterministicTubeRenewalHilbertSchmidtSpace r := fun k ↦
    deterministicTubeRenewalThreeBlockRowL2PairMean k Theta Psi hTheta hPsi
  let centered : Fin n → deterministicTubeRenewalHilbertSchmidtSpace r := fun k ↦
    deterministicTubeRenewalThreeBlockRowL2PairMeanCentered k Theta Psi hTheta hPsi
      (initializationOuterFeatureMatrix n r z k)
  have hcentered :=
    norm_sum_initializationPostFirstKickThreeBlockRowL2PairMeanCentered_le_of_hilbertRenewalGoodEvent
      target hr B A W H expansion step x hB hA hW hH hstep hnewReach holdReach hgood
  have hmeanEach (k : Fin n) :
      ‖mean k‖ ≤ 3 * Real.exp (-21 * Real.log n) := by
    exact norm_deterministicTubeRenewalThreeBlockRowL2PairMean_le_renewal_envelope
      (n := n) (r := r) hn hr k Theta Psi hTheta hPsi
      (by simpa [Theta, Psi] using hsep)
      (by simpa [Theta, Psi] using hprefactor)
      (by simpa [Theta, Psi] using hmargin)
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
    simp only [row, centered, mean,
      deterministicTubeRenewalThreeBlockRowL2PairMeanCentered]
    rw [Finset.sum_sub_distrib]
    abel
  have hcentered' :
      ‖∑ k, centered k‖ ≤
        hilbertBernsteinRadius
            ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
          32 * (n : ℝ) * (r : ℝ) *
            postKickMixedAnalyticCurveCommonApproximationError
              target n r d B A W H step expansion := by
    simpa [centered, Theta, Psi, hTheta, hPsi] using hcentered
  calc
    ‖∑ k, row k‖ = ‖∑ k, centered k + ∑ k, mean k‖ := by rw [hdecomp]
    _ ≤ ‖∑ k, centered k‖ + ‖∑ k, mean k‖ := norm_add_le _ _
    _ ≤ _ := by
      calc
        ‖∑ k, centered k‖ + ‖∑ k, mean k‖ ≤
            (hilbertBernsteinRadius
                ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
              32 * (n : ℝ) * (r : ℝ) *
                postKickMixedAnalyticCurveCommonApproximationError
                  target n r d B A W H step expansion) +
              (n : ℝ) * (3 * Real.exp (-21 * Real.log n)) :=
          add_le_add hcentered' hsumMean
        _ = hilbertBernsteinRadius
              ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
            32 * (n : ℝ) * (r : ℝ) *
              postKickMixedAnalyticCurveCommonApproximationError
                target n r d B A W H step expansion +
            3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by ring

/-- Convert a normalized old--new chord interval and the two scalar renewal
checks into the Gaussian population-kernel margins used by the Hilbert bound. -/
theorem deterministicTubeRenewal_chord_bounds_to_populationMargins
    {n r : ℕ} (hr : r ≠ 0) (a b : Fin r → ℝ) {c U : ℝ}
    (hc : 0 < c)
    (hlower : c ≤ Real.sqrt (∑ i, (a i - b i) ^ 2) / Real.sqrt (r : ℝ))
    (hupper : Real.sqrt (∑ i, (a i - b i) ^ 2) / Real.sqrt (r : ℝ) ≤ U)
    (hprefactor : U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * c ^ 2) :
    0 < ∑ i, (a i - b i) ^ 2 ∧
      (outerWeightVariance r : ℝ) *
          Real.sqrt (∑ i, (a i - b i) ^ 2) / 2 ≤ (n : ℝ) ^ 2 ∧
        5000 * Real.log n ≤ 216 * ((outerWeightVariance r : ℝ) *
          ∑ i, (a i - b i) ^ 2 / 2) := by
  let q : ℝ := ∑ i, (a i - b i) ^ 2
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hrootRpos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrpos
  have hrootRsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := by
    nlinarith [Real.sq_sqrt hrpos.le]
  have hqnonneg : 0 ≤ q := by
    dsimp [q]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i - b i)
  have hrootLower : c * Real.sqrt (r : ℝ) ≤ Real.sqrt q := by
    exact (le_div_iff₀ hrootRpos).mp (by simpa [q] using hlower)
  have hrootPos : 0 < Real.sqrt q :=
    (mul_pos hc hrootRpos).trans_le hrootLower
  have hqpos : 0 < q := Real.sqrt_pos.mp hrootPos
  have hrootSqLower : (c * Real.sqrt (r : ℝ)) ^ 2 ≤ (Real.sqrt q) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hc.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).2
      hrootLower
  have hratioLower : c ^ 2 ≤ q / (r : ℝ) := by
    have hmul : c ^ 2 * (r : ℝ) ≤ q := by
      rw [Real.sq_sqrt hqnonneg] at hrootSqLower
      nlinarith [hrootRsq, hrootSqLower]
    exact (le_div_iff₀ hrpos).2 hmul
  have hprefactorFormula :
      (outerWeightVariance r : ℝ) * Real.sqrt q / 2 =
        (Real.sqrt q / Real.sqrt (r : ℝ)) / (6 * Real.sqrt (r : ℝ)) := by
    rw [outerWeightVariance_coe r]
    calc
      (1 / (3 * (r : ℝ))) * Real.sqrt q / 2 = Real.sqrt q / (6 * (r : ℝ)) := by
        field_simp [ne_of_gt hrpos]
        <;> ring
      _ = Real.sqrt q / (6 *
          (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ))) := by rw [hrootRsq]
      _ = (Real.sqrt q / Real.sqrt (r : ℝ)) /
          (6 * Real.sqrt (r : ℝ)) := by
        field_simp [ne_of_gt hrootRpos]
        <;> ring
  have hmarginFormula :
      216 * ((outerWeightVariance r : ℝ) * q / 2) = 36 * (q / (r : ℝ)) := by
    rw [outerWeightVariance_coe r]
    field_simp [ne_of_gt hrpos]
    <;> ring
  refine ⟨?_, ?_, ?_⟩
  · exact hqpos
  · rw [hprefactorFormula]
    exact (div_le_div_of_nonneg_right hupper (by positivity)).trans hprefactor
  · calc
      5000 * Real.log n ≤ 36 * c ^ 2 := hmargin
      _ ≤ 36 * (q / (r : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hratioLower (by norm_num)
      _ = 216 * ((outerWeightVariance r : ℝ) * q / 2) := hmarginFormula.symm
      _ = 216 * ((outerWeightVariance r : ℝ) *
          ∑ i, (a i - b i) ^ 2 / 2) := by
        dsimp [q]
        rw [← Finset.sum_div]
        ring

/-- If every source-pair chord has normalized size in `[c,U]`, the single
scalar conditions `36*c^2 ≥ 5000 log n` and `U/(6√r) ≤ n²` discharge the
separation, Gaussian-prefactor, and renewal-exponent premises of the
three-block population estimate. -/
theorem norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_chordBounds
    (target : RealTrigPolynomial) {n r d Lgrid : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (B A W H expansion step x c U : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * Lgrid)
    (holdReach : 2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤
      step * Lgrid)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d Lgrid B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion)
      (initializationInitialAnalyticTaylorCoefficientRadius n r H) step x)
    (hc : 0 < c)
    (hprefactor : U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * c ^ 2)
    (hlower : ∀ xy : deterministicTubeRenewalSourceSquare,
      c ≤ Real.sqrt (∑ i,
        ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
            xy.1.1 i -
          (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ))
    (hupper : ∀ xy : deterministicTubeRenewalSourceSquare,
      Real.sqrt (∑ i,
        ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
            xy.1.1 i -
          (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) ≤ U) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationOuterFeatureMatrix n r z k)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap z).continuous_toFun‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        32 * (n : ℝ) * (r : ℝ) *
          postKickMixedAnalyticCurveCommonApproximationError
            target n r d B A W H step expansion +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  apply norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent
    target hn hr B A W H expansion step x hB hA hW hH hstep hnewReach holdReach hgood
  · intro xy
    exact (deterministicTubeRenewal_chord_bounds_to_populationMargins hr _ _ hc
      (hlower xy) (hupper xy) hprefactor hmargin).1
  · intro xy
    exact (deterministicTubeRenewal_chord_bounds_to_populationMargins hr _ _ hc
      (hlower xy) (hupper xy) hprefactor hmargin).2.1
  · intro xy
    exact (deterministicTubeRenewal_chord_bounds_to_populationMargins hr _ _ hc
      (hlower xy) (hupper xy) hprefactor hmargin).2.2

private theorem initializationPostFirstKick_normalizedChord_lower_of_score
    (target : RealTrigPolynomial) {n r : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (B A W H expansion q Lambda s : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hentry : z ∈ fullEntryEvent n r B A W H) (hq : 0 ≤ q)
    (hscore : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s) :
    ∀ xy : deterministicTubeRenewalSourceSquare,
      Lambda / (2 * s ^ 2) ≤
        Real.sqrt (∑ i,
          ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
              xy.1.1 i -
            (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2) /
          Real.sqrt (r : ℝ) := by
  have hseparation := fullEntryEvent_uniformPointScoreEnergy_lower_oldNewSeparation_shellScale
    B A W H z hentry target.continuous_eval (Nat.one_le_iff_ne_zero.mp hn) hr
    expansion q Lambda s hq hscore hs hLambda hkick hold
  intro xy
  have hpoint := hseparation xy.1.1 xy.1.2 xy.2.1 xy.2.2
  have hnorm :
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) xy.1.1 -
        hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 xy.2.1‖ =
        Real.sqrt (∑ i,
          ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
              xy.1.1 i -
            (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [hiddenCurvePointEuclideanVector,
      initializationPostFirstKickHiddenCurveContinuousMap_apply,
      initializationInitialHiddenCurveContinuousMap_apply,
      hiddenCurve,
      Real.norm_eq_abs, sq_abs]
  change Lambda / (2 * s ^ 2) ≤
    ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) xy.1.1 -
      hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 xy.2.1‖ / Real.sqrt (r : ℝ) at hpoint
  rw [← hnorm]
  exact hpoint

private theorem initializationPostFirstKick_normalizedChord_lower_of_envelope
    (target : RealTrigPolynomial) {n r N : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    {nodeBound energyBound anchorBound : ℝ}
    (hN : 0 < N) (hτ : 0 ≤ energyBound)
    (hanchor : 0 ≤ anchorBound) (hnode : 0 ≤ nodeBound)
    (z : InitializationCoordinate n r → ℝ)
    (henvelope : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    (expansion q Lambda s : ℝ) (hq : 0 ≤ q)
    (hscore : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hEnvelopeScale : anchorBound + nodeBound +
      (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) ≤ s) :
    ∀ xy : deterministicTubeRenewalSourceSquare,
      Lambda / (2 * s ^ 2) ≤
        Real.sqrt (∑ i,
          ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
              xy.1.1 i -
            (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2) /
          Real.sqrt (r : ℝ) := by
  have hseparation :=
    initializationInitialCurveEnvelopeGoodEvent_uniformPointScoreEnergy_lower_oldNewSeparation_shellScale
      hN hr hτ hanchor hnode henvelope target.continuous_eval
      (Nat.one_le_iff_ne_zero.mp hn) expansion q Lambda s hq hscore hs hLambda hkick
      hEnvelopeScale
  intro xy
  have hpoint := hseparation xy.1.1 xy.1.2 xy.2.1 xy.2.2
  have hnorm :
      ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1
              (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) xy.1.1 -
        hiddenCurvePointEuclideanVector (decodeInitialization z).1
          (decodeInitialization z).2 xy.2.1‖ =
        Real.sqrt (∑ i,
          ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
              xy.1.1 i -
            (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [hiddenCurvePointEuclideanVector,
      initializationPostFirstKickHiddenCurveContinuousMap_apply,
      initializationInitialHiddenCurveContinuousMap_apply,
      hiddenCurve, Real.norm_eq_abs, sq_abs]
  change Lambda / (2 * s ^ 2) ≤
    ‖hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1
            (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) xy.1.1 -
      hiddenCurvePointEuclideanVector (decodeInitialization z).1
        (decodeInitialization z).2 xy.2.1‖ / Real.sqrt (r : ℝ) at hpoint
  rw [← hnorm]
  exact hpoint

/-- The exact point-score shell lower bound supplies the lower half of the
normalized chord interval needed by the Hilbert renewal population estimate.
Only its upper chord envelope and scalar schedule remain as caller inputs. -/
theorem norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_score_and_chordUpper
    (target : RealTrigPolynomial) {n r d Lgrid : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (B A W H expansion step x q Lambda s U : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * Lgrid)
    (holdReach : 2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤
      step * Lgrid)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d Lgrid B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion)
      (initializationInitialAnalyticTaylorCoefficientRadius n r H) step x)
    (hq : 0 ≤ q)
    (hscore : ∀ a ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 a q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s)
    (hprefactor : U / (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * (Lambda / (2 * s ^ 2)) ^ 2)
    (hupper : ∀ xy : deterministicTubeRenewalSourceSquare,
      Real.sqrt (∑ i,
        ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
            xy.1.1 i -
          (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) ≤ U) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationOuterFeatureMatrix n r z k)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap z).continuous_toFun‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        32 * (n : ℝ) * (r : ℝ) *
          postKickMixedAnalyticCurveCommonApproximationError
            target n r d B A W H step expansion +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  have hspos : 0 < s := by linarith
  have hLambdapos : 0 < Lambda := by
    have : 0 < 8 * s ^ 2 := by positivity
    exact this.trans_le hLambda
  have hc : 0 < Lambda / (2 * s ^ 2) := by positivity
  have hlower := initializationPostFirstKick_normalizedChord_lower_of_score
    target hn hr B A W H expansion q Lambda s z hgood.1 hq hscore hs hLambda hkick hold
  exact norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_chordBounds
    target hn hr B A W H expansion step x (Lambda / (2 * s ^ 2)) U
    hB hA hW hH hstep hnewReach holdReach hgood hc hprefactor hmargin hlower hupper

private theorem initializationPostFirstKick_normalizedChord_upper_of_fullEntry
    (target : RealTrigPolynomial) {n r : ℕ} (hr : r ≠ 0)
    (B A W H expansion : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (z : InitializationCoordinate n r → ℝ)
    (hentry : z ∈ fullEntryEvent n r B A W H) :
    ∀ xy : deterministicTubeRenewalSourceSquare,
      Real.sqrt (∑ i,
        ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
            xy.1.1 i -
          (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2) /
        Real.sqrt (r : ℝ) ≤
          ((n : ℝ) + 1) *
            (postFirstKickHiddenWeightCoordinateUpper
              n r B A W H target expansion + H) := by
  let P := postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  let U := ((n : ℝ) + 1) * (P + H)
  have hP : 0 ≤ P :=
    postFirstKickHiddenWeightCoordinateUpper_nonneg n r B A W H target expansion
      hB hA hW hH
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hrootRpos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hrpos
  intro xy
  have hcoordinate (i : Fin r) :
      |initializationPostFirstKickHiddenCurveContinuousMap target expansion z
          xy.1.1 i - initializationInitialHiddenCurveContinuousMap z xy.2.1 i| ≤ U := by
    calc
      _ ≤
          |initializationPostFirstKickHiddenCurveContinuousMap target expansion z
              xy.1.1 i| +
            |initializationInitialHiddenCurveContinuousMap z xy.2.1 i| := abs_sub _ _
      _ ≤ ((n : ℝ) + 1) * P + ((n : ℝ) + 1) * H :=
        add_le_add
          (fullEntryEvent_initializationPostFirstKickHiddenCurve_apply_abs_le
            B A W H hB hA hW hH z hentry target expansion xy.1.1 i)
          (fullEntryEvent_initializationInitialHiddenCurve_apply_abs_le
            B A W H hH z hentry xy.2.1 i)
      _ = U := by dsimp [U, P]; ring
  have henergy :
      ∑ i,
        ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
            xy.1.1 i -
          (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2 ≤
        (r : ℝ) * U ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin r, U ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hsq := (sq_le_sq₀ (abs_nonneg _) hU).2 (hcoordinate i)
        simpa only [sq_abs] using hsq
      _ = (r : ℝ) * U ^ 2 := by simp
  have hroot :
      Real.sqrt (∑ i,
          ((initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
              xy.1.1 i -
            (initializationInitialHiddenCurveContinuousMap z) xy.2.1 i) ^ 2) ≤
        Real.sqrt (r : ℝ) * U := by
    calc
      _ ≤ Real.sqrt ((r : ℝ) * U ^ 2) := Real.sqrt_le_sqrt henergy
      _ = Real.sqrt (r : ℝ) * U := by
        rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
          abs_of_nonneg hU]
  exact (div_le_iff₀ hrootRpos).2
    (by simpa [U, P, mul_assoc, mul_comm, mul_left_comm] using hroot)

/-- The full-entry coordinate caps give the upper chord endpoint explicitly,
so the actual first-kick renewal estimate needs only the score-shell lower
separation and two scalar schedule inequalities. -/
theorem norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_score_and_fullEntry
    (target : RealTrigPolynomial) {n r d Lgrid : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (B A W H expansion step x q Lambda s : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * Lgrid)
    (holdReach : 2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤
      step * Lgrid)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d Lgrid B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion)
      (initializationInitialAnalyticTaylorCoefficientRadius n r H) step x)
    (hq : 0 ≤ q)
    (hscore : ∀ a ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 a q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hold : Real.sqrt ((r : ℝ) * (((n : ℝ) + 1) * H) ^ 2) /
      Real.sqrt (r : ℝ) ≤ s)
    (hprefactor :
      (((n : ℝ) + 1) *
        (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion + H)) /
        (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * (Lambda / (2 * s ^ 2)) ^ 2) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationOuterFeatureMatrix n r z k)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap z).continuous_toFun‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        32 * (n : ℝ) * (r : ℝ) *
          postKickMixedAnalyticCurveCommonApproximationError
            target n r d B A W H step expansion +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  let U := ((n : ℝ) + 1) *
    (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion + H)
  have hupper := initializationPostFirstKick_normalizedChord_upper_of_fullEntry
    target hr B A W H expansion hB hA hW hH z hgood.1
  exact norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_score_and_chordUpper
    target hn hr B A W H expansion step x q Lambda s U
    hB hA hW hH hstep hnewReach holdReach hgood hq hscore hs hLambda hkick hold
    (by simpa [U] using hprefactor) hmargin (by simpa [U] using hupper)

/-- The row renewal estimate can use the independent initialized-curve
envelope event for old/new separation. Its order-zero bound is derived from
that event; only the explicit envelope-to-shell scalar comparison is supplied.
The full-entry part of `hgood` remains useful for the upper chord endpoint. -/
theorem norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_score_and_initialCurveEnvelope
    (target : RealTrigPolynomial) {n r d Lgrid N : ℕ} (hn : 1 ≤ n) (hr : r ≠ 0)
    (B A W H expansion step x q Lambda s : ℝ)
    {nodeBound energyBound anchorBound : ℝ}
    (hN : 0 < N) (hτ : 0 ≤ energyBound)
    (hanchor : 0 ≤ anchorBound) (hnode : 0 ≤ nodeBound)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step)
    (hnewReach :
      2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * Lgrid)
    (holdReach : 2 * initializationInitialAnalyticTaylorCoefficientRadius n r H ≤
      step * Lgrid)
    {z : InitializationCoordinate n r → ℝ}
    (hgood : z ∈ initializationPostKickHilbertRenewalGoodEvent
      n r d Lgrid B A W H
      (initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion)
      (initializationInitialAnalyticTaylorCoefficientRadius n r H) step x)
    (henvelope : z ∈ initializationInitialCurveEnvelopeGoodEvent
      n r N nodeBound energyBound anchorBound)
    (hq : 0 ≤ q)
    (hscore : ∀ a ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 a q)
    (hs : 2 ≤ s) (hLambda : 8 * s ^ 2 ≤ Lambda)
    (hkick : Lambda / s ≤
      Real.sqrt ((r : ℝ) * expansion ^ 2 * q) / Real.sqrt (r : ℝ))
    (hEnvelopeScale : anchorBound + nodeBound +
      (Real.sqrt energyBound * Real.sqrt ((n : ℝ) * (4 : ℝ) ^ 11)) * (1 / N) ≤ s)
    (hprefactor :
      (((n : ℝ) + 1) *
        (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion + H)) /
        (6 * Real.sqrt (r : ℝ)) ≤ (n : ℝ) ^ 2)
    (hmargin : 5000 * Real.log n ≤ 36 * (Lambda / (2 * s ^ 2)) ^ 2) :
    ‖∑ k, deterministicTubeRenewalThreeBlockRowL2
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z)
        (initializationOuterFeatureMatrix n r z k)
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z).continuous_toFun
        (initializationInitialHiddenCurveContinuousMap z).continuous_toFun‖ ≤
      hilbertBernsteinRadius
          ((n : ℝ) * (128 * (2 * Real.exp (7 / 4)))) 8 x +
        32 * (n : ℝ) * (r : ℝ) *
          postKickMixedAnalyticCurveCommonApproximationError
            target n r d B A W H step expansion +
        3 * (n : ℝ) * Real.exp (-21 * Real.log n) := by
  let U := ((n : ℝ) + 1) *
    (postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion + H)
  have hupper := initializationPostFirstKick_normalizedChord_upper_of_fullEntry
    target hr B A W H expansion hB hA hW hH z hgood.1
  have hlower := initializationPostFirstKick_normalizedChord_lower_of_envelope
    target hn hr hN hτ hanchor hnode z henvelope expansion q Lambda s hq hscore hs
    hLambda hkick hEnvelopeScale
  have hspos : 0 < s := by linarith
  have hLambdapos : 0 < Lambda := by
    have : 0 < 8 * s ^ 2 := by positivity
    exact this.trans_le hLambda
  have hc : 0 < Lambda / (2 * s ^ 2) := by positivity
  exact norm_sum_initializationPostFirstKickThreeBlockRowL2_le_of_hilbertRenewalGoodEvent_of_chordBounds
    target hn hr B A W H expansion step x (Lambda / (2 * s ^ 2)) U
    hB hA hW hH hstep hnewReach holdReach hgood hc
    (by simpa [U] using hprefactor) hmargin hlower (by simpa [U] using hupper)

end

end MMNNTrain
