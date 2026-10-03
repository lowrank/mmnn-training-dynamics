import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMixedCurveGaussianKernel
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMixedKernelAmplitudeCorrection
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianFixedCurveKernelInterpolation

/-!
# Uniform mixed old--new kernel concentration

The post-kick renewal kernel contains two different hidden curves.  We cover
them by two deterministic finite nets and union bound over the product net and
the compactified source grid.  Thus neither curve may be selected from the
outer rows after applying the fixed-test Hoeffding estimate.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

/-- On the row `ℓ¹` event, the empirical mixed kernel is Lipschitz in the two
curve values. -/
theorem abs_postKickMixedCurveEmpiricalCovarianceKernel_sub_le
    {n r : ℕ} (hn : n ≠ 0)
    (Theta Psi Theta' Psi' : ℝ → Fin r → ℝ)
    (rows : Fin n → ℝ × (Fin r → ℝ)) {R Dx Dy : ℝ}
    (hrows : postKickFixedCurveRowL1Bound rows R)
    (hDx : 0 ≤ Dx) (hDy : 0 ≤ Dy)
    {x y x' y' : ℝ}
    (hx : ∀ i, |Theta x i - Theta' x' i| ≤ Dx)
    (hy : ∀ i, |Psi y i - Psi' y' i| ≤ Dy) :
    |postKickMixedCurveEmpiricalCovarianceKernel Theta Psi rows x y -
        postKickMixedCurveEmpiricalCovarianceKernel Theta' Psi' rows x' y'| ≤
      R * (Dx + Dy) := by
  let A := postKickMixedCurvePairEmbedding Theta Psi x y
  let B := postKickMixedCurvePairEmbedding Theta' Psi' x' y'
  have h := abs_postKickFixedCurveEmpiricalCovarianceKernel_sub_le
    hn A B rows hrows hDx hDy (x := 0) (y := 1) (x' := 0) (y' := 1)
      (by simpa [A, B] using hx) (by simpa [A, B] using hy)
  simpa only [A, B, postKickFixedCurveEmpiricalCovarianceKernel_pairEmbedding] using h

/-- Uniform coordinate bounds give the same explicit population modulus for
the mixed old--new kernel. -/
theorem abs_postKickMixedCurvePopulationGaussianKernel_sub_le
    {r : ℕ} (hr : r ≠ 0)
    (Theta Psi Theta' Psi' : ℝ → Fin r → ℝ)
    {H Dx Dy : ℝ} (hH : 0 ≤ H) (hDx : 0 ≤ Dx) (hDy : 0 ≤ Dy)
    {x y x' y' : ℝ}
    (hTheta : ∀ i, |Theta x i| ≤ H) (hPsi : ∀ i, |Psi y i| ≤ H)
    (hTheta' : ∀ i, |Theta' x' i| ≤ H) (hPsi' : ∀ i, |Psi' y' i| ≤ H)
    (hx : ∀ i, |Theta x i - Theta' x' i| ≤ Dx)
    (hy : ∀ i, |Psi y i - Psi' y' i| ≤ Dy) :
    |postKickMixedCurvePopulationGaussianKernel r Theta Psi x y -
        postKickMixedCurvePopulationGaussianKernel r Theta' Psi' x' y'| ≤
      (H / 3) * (Dx + Dy) := by
  let A := postKickMixedCurvePairEmbedding Theta Psi x y
  let B := postKickMixedCurvePairEmbedding Theta' Psi' x' y'
  have h := abs_postKickPopulationGaussianCovarianceKernel_sub_le
    hr A B hH hDx hDy (x := 0) (y := 1) (x' := 0) (y' := 1)
      (by simpa [A] using hTheta) (by simpa [A] using hPsi)
      (by simpa [B] using hTheta') (by simpa [B] using hPsi')
      (by simpa [A, B] using hx) (by simpa [A, B] using hy)
  simpa only [A, B, postKickPopulationGaussianCovarianceKernel_pairEmbedding] using h

/-- Two deterministic curve nets and the source grid upgrade finite mixed
kernel tests to uniform control over both admissible curve classes. -/
theorem abs_postKickMixedCurveCovarianceKernelDeviation_le_of_productNet_grid
    {n r N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {I J : Type*} [Fintype I] [Fintype J]
    (ThetaNet : I → ℝ → Fin r → ℝ) (PsiNet : J → ℝ → Fin r → ℝ)
    (newAdmissible oldAdmissible : Set (ℝ → Fin r → ℝ))
    (rows : Fin n → ℝ × (Fin r → ℝ))
    {R H L delta epsilon : ℝ}
    (hrows : postKickFixedCurveRowL1Bound rows R)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hdelta : 0 ≤ delta)
    (hnewBound : ∀ Theta ∈ newAdmissible, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |Theta t k| ≤ H)
    (holdBound : ∀ Psi ∈ oldAdmissible, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |Psi t k| ≤ H)
    (hThetaNetBound : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |ThetaNet i t k| ≤ H)
    (hPsiNetBound : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |PsiNet j t k| ≤ H)
    (hThetaNetLip : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |ThetaNet i s k - ThetaNet i t k| ≤ L * |s - t|)
    (hPsiNetLip : ∀ j, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |PsiNet j s k - PsiNet j t k| ≤ L * |s - t|)
    (hThetaCover : ∀ Theta ∈ newAdmissible, ∃ i,
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, |Theta t k - ThetaNet i t k| ≤ delta)
    (hPsiCover : ∀ Psi ∈ oldAdmissible, ∃ j,
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, |Psi t k - PsiNet j t k| ≤ delta)
    (hgrid : ∀ i j, ∀ q ∈ compactifiedChordEndpointGrid N,
      |postKickMixedCurveCovarianceKernelDeviation
        (ThetaNet i) (PsiNet j) rows q.1 q.2| ≤ epsilon)
    {Theta Psi : ℝ → Fin r → ℝ}
    (hTheta : Theta ∈ newAdmissible) (hPsi : Psi ∈ oldAdmissible)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |postKickMixedCurveCovarianceKernelDeviation Theta Psi rows x y| ≤
      epsilon + (R + H / 3) * (2 * delta + L * (4 / N)) := by
  obtain ⟨i, hi⟩ := hThetaCover Theta hTheta
  obtain ⟨j, hj⟩ := hPsiCover Psi hPsi
  obtain ⟨q, hq, hqx, hqy, hqdist⟩ :=
    compactifiedChordEndpointGrid_covers hN x hx y hy
  let Dx := delta + L * |x - q.1|
  let Dy := delta + L * |y - q.2|
  have hDx : 0 ≤ Dx := add_nonneg hdelta (mul_nonneg hL (abs_nonneg _))
  have hDy : 0 ≤ Dy := add_nonneg hdelta (mul_nonneg hL (abs_nonneg _))
  have hxclose (k : Fin r) : |Theta x k - ThetaNet i q.1 k| ≤ Dx := by
    calc
      |Theta x k - ThetaNet i q.1 k| =
          |(Theta x k - ThetaNet i x k) +
            (ThetaNet i x k - ThetaNet i q.1 k)| := by ring_nf
      _ ≤ |Theta x k - ThetaNet i x k| +
          |ThetaNet i x k - ThetaNet i q.1 k| := abs_add_le _ _
      _ ≤ delta + L * |x - q.1| :=
        add_le_add (hi x hx k) (hThetaNetLip i x hx q.1 hqx k)
  have hyclose (k : Fin r) : |Psi y k - PsiNet j q.2 k| ≤ Dy := by
    calc
      |Psi y k - PsiNet j q.2 k| =
          |(Psi y k - PsiNet j y k) +
            (PsiNet j y k - PsiNet j q.2 k)| := by ring_nf
      _ ≤ |Psi y k - PsiNet j y k| +
          |PsiNet j y k - PsiNet j q.2 k| := abs_add_le _ _
      _ ≤ delta + L * |y - q.2| :=
        add_le_add (hj y hy k) (hPsiNetLip j y hy q.2 hqy k)
  have hemp := abs_postKickMixedCurveEmpiricalCovarianceKernel_sub_le
    hn Theta Psi (ThetaNet i) (PsiNet j) rows hrows hDx hDy hxclose hyclose
  have hpop := abs_postKickMixedCurvePopulationGaussianKernel_sub_le
    hr Theta Psi (ThetaNet i) (PsiNet j) hH hDx hDy
      (hnewBound Theta hTheta x hx) (holdBound Psi hPsi y hy)
      (hThetaNetBound i q.1 hqx) (hPsiNetBound j q.2 hqy) hxclose hyclose
  unfold postKickMixedCurveCovarianceKernelDeviation
  calc
    |postKickMixedCurveEmpiricalCovarianceKernel Theta Psi rows x y -
        postKickMixedCurvePopulationGaussianKernel r Theta Psi x y| ≤
      |postKickMixedCurveEmpiricalCovarianceKernel Theta Psi rows x y -
        postKickMixedCurveEmpiricalCovarianceKernel
          (ThetaNet i) (PsiNet j) rows q.1 q.2| +
      |postKickMixedCurveCovarianceKernelDeviation
        (ThetaNet i) (PsiNet j) rows q.1 q.2| +
      |postKickMixedCurvePopulationGaussianKernel r
          (ThetaNet i) (PsiNet j) q.1 q.2 -
        postKickMixedCurvePopulationGaussianKernel r Theta Psi x y| := by
          calc
            _ = |(postKickMixedCurveEmpiricalCovarianceKernel Theta Psi rows x y -
                  postKickMixedCurveEmpiricalCovarianceKernel
                    (ThetaNet i) (PsiNet j) rows q.1 q.2) +
                postKickMixedCurveCovarianceKernelDeviation
                  (ThetaNet i) (PsiNet j) rows q.1 q.2 +
                (postKickMixedCurvePopulationGaussianKernel r
                    (ThetaNet i) (PsiNet j) q.1 q.2 -
                  postKickMixedCurvePopulationGaussianKernel r Theta Psi x y)| := by
                    congr 1
                    unfold postKickMixedCurveCovarianceKernelDeviation
                    ring
            _ ≤ _ := (abs_add_le _ _).trans
              (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ R * (Dx + Dy) + epsilon + (H / 3) * (Dx + Dy) := by
      gcongr
      · exact hgrid i j q hq
      · simpa only [abs_sub_comm] using hpop
    _ = epsilon + (R + H / 3) * (Dx + Dy) := by ring
    _ ≤ epsilon + (R + H / 3) * (2 * delta + L * (4 / N)) := by
      have hR : 0 ≤ R := by
        let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hrows k0)
      have hdist : Dx + Dy ≤ 2 * delta + L * (4 / N) := by
        dsimp only [Dx, Dy]
        calc
          (delta + L * |x - q.1|) + (delta + L * |y - q.2|) =
              2 * delta + L * (|x - q.1| + |y - q.2|) := by ring
          _ ≤ 2 * delta + L * (4 / N) := by gcongr
      simpa only [add_comm] using add_le_add_left
        (mul_le_mul_of_nonneg_left hdist
          (add_nonneg hR (div_nonneg hH (show (0 : ℝ) ≤ 3 by norm_num)))) epsilon

/-- The uniform mixed-kernel event.  The row bound appears as an implication,
so its separate Gaussian tail charge is not hidden here. -/
def postKickMixedCurveUniformKernelGoodEvent {n r N : ℕ}
    (newAdmissible oldAdmissible : Set (ℝ → Fin r → ℝ))
    (R H L delta epsilon : ℝ) : Set (Fin n → ℝ × (Fin r → ℝ)) :=
  {rows | postKickFixedCurveRowL1Bound rows R →
    ∀ Theta ∈ newAdmissible, ∀ Psi ∈ oldAdmissible,
      ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
        |postKickMixedCurveCovarianceKernelDeviation Theta Psi rows x y| ≤
          epsilon + (R + H / 3) * (2 * delta + L * (4 / N))}

/-- The product-net event controls the literal amplitude correction on the
physical source interval.  This is the localized form needed by the renewal
argument; no global-in-source extension of the curves is required. -/
theorem norm_initializationPostFirstKickOutputAmplitudeCorrection_le_of_mixed_uniform_event
    {n r N : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (newAdmissible oldAdmissible : Set (ℝ → Fin r → ℝ))
    {R H L delta epsilon populationBound : ℝ}
    (hpopulationBound : 0 ≤ populationBound)
    (hepsilonTotal : 0 ≤ epsilon + (R + H / 3) *
      (2 * delta + L * (4 / N)))
    (hrow : postKickFixedCurveRowL1Bound
      (initializationOuterFeatureMatrix n r z) R)
    (hnew : (initializationPostFirstKickHiddenCurveContinuousMap
      target expansion z : ℝ → Fin r → ℝ) ∈ newAdmissible)
    (hold : (initializationInitialHiddenCurveContinuousMap z :
      ℝ → Fin r → ℝ) ∈ oldAdmissible)
    (hgood : initializationOuterFeatureMatrix n r z ∈
      postKickMixedCurveUniformKernelGoodEvent (N := N)
        newAdmissible oldAdmissible R H L delta epsilon)
    (hpopulation : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      postKickMixedCurvePopulationGaussianKernel r
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
        (initializationInitialHiddenCurveContinuousMap z) x y ≤ populationBound) :
    ‖initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z‖ ≤
      |etaKick n r expansion| * (n : ℝ) *
        (populationBound +
          (epsilon + (R + H / 3) * (2 * delta + L * (4 / N)))) *
        ‖residualL2 (decodeInitialization z).1 (decodeInitialization z).2
          target.continuous_eval‖ := by
  let Theta := initializationPostFirstKickHiddenCurveContinuousMap target expansion z
  let Psi := initializationInitialHiddenCurveContinuousMap z
  let rows := initializationOuterFeatureMatrix n r z
  let D := postKickMixedCurveEmpiricalCovarianceKernel Theta Psi rows
  let f := residualL2 (decodeInitialization z).1 (decodeInitialization z).2
    target.continuous_eval
  let kappa := populationBound +
    (epsilon + (R + H / 3) * (2 * delta + L * (4 / N)))
  have hkappa : 0 ≤ kappa := add_nonneg hpopulationBound hepsilonTotal
  have hdeviation : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickMixedCurveCovarianceKernelDeviation Theta Psi rows x y| ≤
        epsilon + (R + H / 3) * (2 * delta + L * (4 / N)) := by
    exact hgood hrow Theta hnew Psi hold
  have hkernel : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |D x y| ≤ kappa := by
    intro x hx y hy
    have hpopNonneg := postKickMixedCurvePopulationGaussianKernel_nonneg
      (r := r) Theta Psi x y
    have hsplit : D x y =
        postKickMixedCurveCovarianceKernelDeviation Theta Psi rows x y +
          postKickMixedCurvePopulationGaussianKernel r Theta Psi x y := by
      unfold D postKickMixedCurveCovarianceKernelDeviation
      ring
    rw [hsplit]
    calc
      |postKickMixedCurveCovarianceKernelDeviation Theta Psi rows x y +
          postKickMixedCurvePopulationGaussianKernel r Theta Psi x y| ≤
        |postKickMixedCurveCovarianceKernelDeviation Theta Psi rows x y| +
          |postKickMixedCurvePopulationGaussianKernel r Theta Psi x y| := abs_add_le _ _
      _ ≤ (epsilon + (R + H / 3) * (2 * delta + L * (4 / N))) +
          populationBound := by
        rw [abs_of_nonneg hpopNonneg]
        exact add_le_add (hdeviation x hx y hy) (hpopulation x hx y hy)
      _ = kappa := by simp only [kappa]; ring
  have hsource : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
      (1 / 2 : ENNReal)
  have hsection (x : ℝ) : AEStronglyMeasurable (D x) normalizedIntervalMeasure := by
    dsimp only [D, Theta, Psi, rows]
    unfold postKickMixedCurveEmpiricalCovarianceKernel
    fun_prop
  have hintegral (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      |∫ y, D x y * f y ∂normalizedIntervalMeasure| ≤ kappa * ‖f‖ := by
    apply abs_integral_kernel_mul_le_of_ae_uniform_bound D hkappa hsection x
    filter_upwards [hsource] with y hy
    exact hkernel x hx y hy
  have hpoint : ∀ᵐ x ∂normalizedIntervalMeasure,
      ‖(initializationPostFirstKickOutputAmplitudeCorrection target
        (etaKick n r expansion) z) x‖ ≤
        |etaKick n r expansion| * (n : ℝ) * kappa * ‖f‖ := by
    filter_upwards
      [initializationPostFirstKickOutputAmplitudeCorrection_coeFn_ae_mixedKernel
        hn target expansion z, hsource] with x hx hxsource
    rw [hx, Real.norm_eq_abs]
    change |(etaKick n r expansion * (n : ℝ)) *
      (∫ y, D x y * f y ∂normalizedIntervalMeasure)| ≤ _
    rw [abs_mul]
    have hncast : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [abs_mul, hncast]
    calc
      |etaKick n r expansion| * (n : ℝ) *
          |∫ y, D x y * f y ∂normalizedIntervalMeasure| ≤
        |etaKick n r expansion| * (n : ℝ) * (kappa * ‖f‖) := by
          gcongr
          exact hintegral x hxsource
      _ = |etaKick n r expansion| * (n : ℝ) * kappa * ‖f‖ := by ring
  have hnorm := Lp.norm_le_of_ae_bound (p := (2 : ℝ≥0∞))
    (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg n)) hkappa)
      (norm_nonneg f)) hpoint
  simpa [kappa, f, normalizedIntervalMeasure_univ, measureUnivNNReal] using hnorm

/-- Product-net Hoeffding concentration for the mixed old--new kernel. -/
theorem measureReal_postKickMixedCurveUniformKernelGoodEvent_compl_le_explicit
    {n r N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {I J : Type*} [Fintype I] [Fintype J]
    (ThetaNet : I → ℝ → Fin r → ℝ) (PsiNet : J → ℝ → Fin r → ℝ)
    (newAdmissible oldAdmissible : Set (ℝ → Fin r → ℝ))
    {R H L delta epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hdelta : 0 ≤ delta)
    (hnewBound : ∀ Theta ∈ newAdmissible, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |Theta t k| ≤ H)
    (holdBound : ∀ Psi ∈ oldAdmissible, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |Psi t k| ≤ H)
    (hThetaNetBound : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |ThetaNet i t k| ≤ H)
    (hPsiNetBound : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |PsiNet j t k| ≤ H)
    (hThetaNetLip : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |ThetaNet i s k - ThetaNet i t k| ≤ L * |s - t|)
    (hPsiNetLip : ∀ j, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k,
      |PsiNet j s k - PsiNet j t k| ≤ L * |s - t|)
    (hThetaCover : ∀ Theta ∈ newAdmissible, ∃ i,
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, |Theta t k - ThetaNet i t k| ≤ delta)
    (hPsiCover : ∀ Psi ∈ oldAdmissible, ∃ j,
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, |Psi t k - PsiNet j t k| ≤ delta) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (postKickMixedCurveUniformKernelGoodEvent (N := N)
        newAdmissible oldAdmissible R H L delta epsilon)ᶜ ≤
      (Fintype.card I * Fintype.card J * (N + 1) ^ 2) *
        (2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := fun _ ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  let K := (I × J) × ↑(compactifiedChordEndpointGrid N)
  let badGrid : Set (Fin n → ℝ × (Fin r → ℝ)) :=
    ⋃ ijq : K,
      {rows | epsilon < |postKickMixedCurveCovarianceKernelDeviation
        (ThetaNet ijq.1.1) (PsiNet ijq.1.2) rows ijq.2.1.1 ijq.2.1.2|}
  have hsubset :
      (postKickMixedCurveUniformKernelGoodEvent (N := N)
        newAdmissible oldAdmissible R H L delta epsilon)ᶜ ⊆ badGrid := by
    intro rows hrows
    by_contra hnot
    have hgrid : ∀ i j, ∀ q ∈ compactifiedChordEndpointGrid N,
        |postKickMixedCurveCovarianceKernelDeviation
          (ThetaNet i) (PsiNet j) rows q.1 q.2| ≤ epsilon := by
      intro i j q hq
      apply le_of_not_gt
      intro hbad
      apply hnot
      exact Set.mem_iUnion.2 ⟨((i, j), ⟨q, hq⟩), hbad⟩
    apply hrows
    intro hrow Theta hTheta Psi hPsi x hx y hy
    exact abs_postKickMixedCurveCovarianceKernelDeviation_le_of_productNet_grid
      hn hr hN ThetaNet PsiNet newAdmissible oldAdmissible rows hrow hH hL hdelta
        hnewBound holdBound hThetaNetBound hPsiNetBound hThetaNetLip hPsiNetLip
        hThetaCover hPsiCover hgrid hTheta hPsi hx hy
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        (postKickMixedCurveUniformKernelGoodEvent (N := N)
          newAdmissible oldAdmissible R H L delta epsilon)ᶜ ≤
      (outerFeatureMatrixFiberRowMeasure n r).real badGrid :=
        measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ Fintype.card K *
        (2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2))) := by
      let newCurve : K → ℝ → Fin r → ℝ := fun ijq ↦ ThetaNet ijq.1.1
      let oldCurve : K → ℝ → Fin r → ℝ := fun ijq ↦ PsiNet ijq.1.2
      let point : K → ℝ × ℝ := fun ijq ↦ ijq.2.1
      simpa only [badGrid, newCurve, oldCurve, point] using
        measureReal_iUnion_postKickMixedCurveCovarianceKernelDeviation_absTail_le_explicit
          hn hr newCurve oldCurve point hepsilon
    _ = (Fintype.card I * Fintype.card J * (N + 1) ^ 2) *
        (2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2))) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
        card_compactifiedChordEndpointGrid hN]
      push_cast
      ring

end

end MMNNTrain
