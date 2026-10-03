import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianFixedCurveKernelUniform
import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCurveGridEnvelope

/-!
# Source-localized fixed-curve kernel interpolation

The endpoint interpolation argument only compares source points in `[-1,1]`.
This module records that exact hypothesis, avoiding the unnecessarily global
Lipschitz premise that polynomial curve nets cannot satisfy in degree above
one.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Curve-net and endpoint-grid control with Lipschitz continuity required
only on the normalized source interval. -/
theorem abs_postKickFixedCurveCovarianceKernelDeviation_le_of_curveNet_grid_localized
    {n r N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {I : Type*} [Fintype I] (ThetaNet : I → ℝ → Fin r → ℝ)
    (admissible : Set (ℝ → Fin r → ℝ))
    (rows : Fin n → ℝ × (Fin r → ℝ))
    {R H L delta epsilon : ℝ}
    (hrows : postKickFixedCurveRowL1Bound rows R)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hdelta : 0 ≤ delta)
    (hbound : ∀ Theta ∈ admissible, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j| ≤ H)
    (hnetBound : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |ThetaNet i t j| ≤ H)
    (hnetLip : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |ThetaNet i s j - ThetaNet i t j| ≤ L * |s - t|)
    (hcover : ∀ Theta ∈ admissible, ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j - ThetaNet i t j| ≤ delta)
    (hgrid : ∀ i, ∀ q ∈ compactifiedChordEndpointGrid N,
      |postKickFixedCurveCovarianceKernelDeviation
        (ThetaNet i) rows q.1 q.2| ≤ epsilon)
    {Theta : ℝ → Fin r → ℝ} (hTheta : Theta ∈ admissible)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |postKickFixedCurveCovarianceKernelDeviation Theta rows x y| ≤
      epsilon + (R + H / 3) * (2 * delta + L * (4 / N)) := by
  obtain ⟨i, hi⟩ := hcover Theta hTheta
  obtain ⟨q, hq, hqx, hqy, hqdist⟩ :=
    compactifiedChordEndpointGrid_covers hN x hx y hy
  let Dx := delta + L * |x - q.1|
  let Dy := delta + L * |y - q.2|
  have hDx : 0 ≤ Dx := add_nonneg hdelta (mul_nonneg hL (abs_nonneg _))
  have hDy : 0 ≤ Dy := add_nonneg hdelta (mul_nonneg hL (abs_nonneg _))
  have hxclose (j : Fin r) : |Theta x j - ThetaNet i q.1 j| ≤ Dx := by
    calc
      |Theta x j - ThetaNet i q.1 j| =
          |(Theta x j - ThetaNet i x j) +
            (ThetaNet i x j - ThetaNet i q.1 j)| := by ring_nf
      _ ≤ |Theta x j - ThetaNet i x j| +
          |ThetaNet i x j - ThetaNet i q.1 j| := abs_add_le _ _
      _ ≤ delta + L * |x - q.1| :=
        add_le_add (hi x hx j) (hnetLip i x hx q.1 hqx j)
  have hyclose (j : Fin r) : |Theta y j - ThetaNet i q.2 j| ≤ Dy := by
    calc
      |Theta y j - ThetaNet i q.2 j| =
          |(Theta y j - ThetaNet i y j) +
            (ThetaNet i y j - ThetaNet i q.2 j)| := by ring_nf
      _ ≤ |Theta y j - ThetaNet i y j| +
          |ThetaNet i y j - ThetaNet i q.2 j| := abs_add_le _ _
      _ ≤ delta + L * |y - q.2| :=
        add_le_add (hi y hy j) (hnetLip i y hy q.2 hqy j)
  have hemp := abs_postKickFixedCurveEmpiricalCovarianceKernel_sub_le
    hn Theta (ThetaNet i) rows hrows hDx hDy hxclose hyclose
  have hpop := abs_postKickPopulationGaussianCovarianceKernel_sub_le
    hr Theta (ThetaNet i) hH hDx hDy
      (hbound Theta hTheta x hx) (hbound Theta hTheta y hy)
      (hnetBound i q.1 hqx) (hnetBound i q.2 hqy) hxclose hyclose
  unfold postKickFixedCurveCovarianceKernelDeviation
  calc
    |postKickFixedCurveEmpiricalCovarianceKernel Theta rows x y -
        postKickPopulationGaussianCovarianceKernel r Theta x y| ≤
      |postKickFixedCurveEmpiricalCovarianceKernel Theta rows x y -
        postKickFixedCurveEmpiricalCovarianceKernel (ThetaNet i) rows q.1 q.2| +
      |postKickFixedCurveCovarianceKernelDeviation (ThetaNet i) rows q.1 q.2| +
      |postKickPopulationGaussianCovarianceKernel r (ThetaNet i) q.1 q.2 -
        postKickPopulationGaussianCovarianceKernel r Theta x y| := by
          calc
            _ = |(postKickFixedCurveEmpiricalCovarianceKernel Theta rows x y -
                postKickFixedCurveEmpiricalCovarianceKernel (ThetaNet i) rows q.1 q.2) +
              postKickFixedCurveCovarianceKernelDeviation (ThetaNet i) rows q.1 q.2 +
              (postKickPopulationGaussianCovarianceKernel r (ThetaNet i) q.1 q.2 -
                postKickPopulationGaussianCovarianceKernel r Theta x y)| := by
                  congr 1
                  unfold postKickFixedCurveCovarianceKernelDeviation
                  ring
            _ ≤ _ := (abs_add_le _ _).trans
              (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ R * (Dx + Dy) + epsilon + (H / 3) * (Dx + Dy) := by
      gcongr
      · exact hgrid i q hq
      · simpa only [abs_sub_comm] using hpop
    _ = epsilon + (R + H / 3) * (Dx + Dy) := by ring
    _ ≤ epsilon + (R + H / 3) * (2 * delta + L * (4 / N)) := by
      have hcoef : 0 ≤ R + H / 3 := by
        let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        have hR : 0 ≤ R :=
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hrows k0)
        positivity
      have hdist : Dx + Dy ≤ 2 * delta + L * (4 / N) := by
        dsimp only [Dx, Dy]
        calc
          (delta + L * |x - q.1|) + (delta + L * |y - q.2|) =
            2 * delta + L * (|x - q.1| + |y - q.2|) := by ring
          _ ≤ 2 * delta + L * (4 / N) := by gcongr
      simpa only [add_comm] using
        add_le_add_left (mul_le_mul_of_nonneg_left hdist hcoef) epsilon

/-- The uniform finite-net covariance event has the same tail bound when the
net curves are assumed Lipschitz only on the normalized source interval. -/
theorem measureReal_postKickFixedCurveUniformKernelGoodEvent_compl_le_localized
    {n r N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {I : Type*} [Fintype I] (ThetaNet : I → ℝ → Fin r → ℝ)
    (admissible : Set (ℝ → Fin r → ℝ))
    {R H L delta epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hdelta : 0 ≤ delta)
    (hbound : ∀ Theta ∈ admissible, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j| ≤ H)
    (hnetBound : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |ThetaNet i t j| ≤ H)
    (hnetLip : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |ThetaNet i s j - ThetaNet i t j| ≤ L * |s - t|)
    (hcover : ∀ Theta ∈ admissible, ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j - ThetaNet i t j| ≤ delta) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (postKickFixedCurveUniformKernelGoodEvent
        (N := N) admissible R H L delta epsilon)ᶜ ≤
      (Fintype.card I * (N + 1) ^ 2) *
        (2 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-(n : ℝ)⁻¹) (n : ℝ)⁻¹))) := by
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
  let badGrid : Set (Fin n → ℝ × (Fin r → ℝ)) :=
    ⋃ iq : I × ↑(compactifiedChordEndpointGrid N),
      {rows | epsilon <
        |postKickFixedCurveCovarianceKernelDeviation
          (ThetaNet iq.1) rows iq.2.1.1 iq.2.1.2|}
  have hsubset :
      (postKickFixedCurveUniformKernelGoodEvent
        (N := N) admissible R H L delta epsilon)ᶜ ⊆ badGrid := by
    intro rows hrows
    by_contra hnot
    have hgrid : ∀ i, ∀ q ∈ compactifiedChordEndpointGrid N,
        |postKickFixedCurveCovarianceKernelDeviation
          (ThetaNet i) rows q.1 q.2| ≤ epsilon := by
      intro i q hq
      apply le_of_not_gt
      intro hbad
      apply hnot
      exact Set.mem_iUnion.2 ⟨(i, ⟨q, hq⟩), hbad⟩
    apply hrows
    intro hrow Theta hTheta x hx y hy
    exact abs_postKickFixedCurveCovarianceKernelDeviation_le_of_curveNet_grid_localized
      hn hr hN ThetaNet admissible rows hrow hH hL hdelta hbound
        hnetBound hnetLip hcover hgrid hTheta hx hy
  calc
    (outerFeatureMatrixFiberRowMeasure n r).real
        (postKickFixedCurveUniformKernelGoodEvent
          (N := N) admissible R H L delta epsilon)ᶜ ≤
      (outerFeatureMatrixFiberRowMeasure n r).real badGrid :=
        measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ (Fintype.card I * (N + 1) ^ 2) *
        (2 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-(n : ℝ)⁻¹) (n : ℝ)⁻¹))) := by
      exact measureReal_curveNet_endpointGrid_postKickCovarianceKernel_absTail_le
        hn hr hN ThetaNet hepsilon

/-- Explicit width-scale form of the source-localized uniform finite-net
concentration estimate. -/
theorem measureReal_postKickFixedCurveUniformKernelGoodEvent_compl_le_explicit_localized
    {n r N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {I : Type*} [Fintype I] (ThetaNet : I → ℝ → Fin r → ℝ)
    (admissible : Set (ℝ → Fin r → ℝ))
    {R H L delta epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hdelta : 0 ≤ delta)
    (hbound : ∀ Theta ∈ admissible, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j| ≤ H)
    (hnetBound : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |ThetaNet i t j| ≤ H)
    (hnetLip : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |ThetaNet i s j - ThetaNet i t j| ≤ L * |s - t|)
    (hcover : ∀ Theta ∈ admissible, ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j - ThetaNet i t j| ≤ delta) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (postKickFixedCurveUniformKernelGoodEvent
        (N := N) admissible R H L delta epsilon)ᶜ ≤
      (Fintype.card I * (N + 1) ^ 2) *
        (2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2))) := by
  have htail :=
    measureReal_postKickFixedCurveUniformKernelGoodEvent_compl_le_localized
      hn hr hN ThetaNet admissible (R := R) hepsilon hH hL hdelta hbound
        hnetBound hnetLip hcover
  rw [sum_postKickFixedCurveCovariance_subgaussianVariance_eq hn] at htail
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hexponent :
      -epsilon ^ 2 / (2 * (1 / (n : ℝ))) =
        -(epsilon ^ 2 * (n : ℝ) / 2) := by
    field_simp [hnreal]
  rwa [hexponent] at htail

end

end MMNNTrain
