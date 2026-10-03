import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianFixedCurveKernelInterpolation

/-!
# Uniform fixed-curve kernel concentration from a finite net

The finite Hoeffding union bound controls every curve in a deterministic net
on the compactified endpoint grid.  Deterministic interpolation then controls
every admissible curve, provided the sampled outer rows satisfy the stated
`ℓ¹` bound.  The net index type remains explicit for a later entropy
certificate.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The uniform covariance-kernel event, conditional only on the deterministic
row `ℓ¹` bound needed for interpolation. -/
def postKickFixedCurveUniformKernelGoodEvent {n r N : ℕ}
    (admissible : Set (ℝ → Fin r → ℝ))
    (R H L delta epsilon : ℝ) :
    Set (Fin n → ℝ × (Fin r → ℝ)) :=
  {rows | postKickFixedCurveRowL1Bound rows R →
    ∀ Theta ∈ admissible, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |postKickFixedCurveCovarianceKernelDeviation Theta rows x y| ≤
        epsilon + (R + H / 3) * (2 * delta + L * (4 / N))}

/-- A finite curve net and endpoint-grid Hoeffding bound imply uniform kernel
control over every covered admissible curve.  The event is phrased as an
implication from the row `ℓ¹` bound, so no separate row-tail charge is hidden
in this concentration estimate. -/
theorem measureReal_postKickFixedCurveUniformKernelGoodEvent_compl_le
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
    (hnetLip : ∀ i, ∀ s t, ∀ j,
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
    exact abs_postKickFixedCurveCovarianceKernelDeviation_le_of_curveNet_grid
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

/-- Explicit width-scale version of the uniform finite-net concentration
bound. -/
theorem measureReal_postKickFixedCurveUniformKernelGoodEvent_compl_le_explicit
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
    (hnetLip : ∀ i, ∀ s t, ∀ j,
      |ThetaNet i s j - ThetaNet i t j| ≤ L * |s - t|)
    (hcover : ∀ Theta ∈ admissible, ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j - ThetaNet i t j| ≤ delta) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      (postKickFixedCurveUniformKernelGoodEvent
        (N := N) admissible R H L delta epsilon)ᶜ ≤
      (Fintype.card I * (N + 1) ^ 2) *
        (2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2))) := by
  have htail := measureReal_postKickFixedCurveUniformKernelGoodEvent_compl_le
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
