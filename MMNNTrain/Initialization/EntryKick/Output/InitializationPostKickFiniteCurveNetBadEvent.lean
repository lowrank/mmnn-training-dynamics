import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianFixedCurveKernelUniform
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickOuterRowL1Bound

/-!
# Measurable initialized bad event for a finite deterministic curve net

Only the finite curve-net/source-grid event is made measurable.  Its exact
outer-row product-law tail is pulled back through the initialized outer feature
matrix.  Deterministic interpolation then supplies uniform control outside
this measurable preimage, without assigning measurable structure to the
uncountable admissible curve class.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Failure of one finite curve-net test at one compactified endpoint-grid pair. -/
def postKickFiniteCurveNetEndpointGridBadEvent
    {n r N : ℕ} {I : Type*} [Fintype I]
    (ThetaNet : I → ℝ → Fin r → ℝ) (epsilon : ℝ) :
    Set (Fin n → ℝ × (Fin r → ℝ)) :=
  ⋃ iq : I × ↑(compactifiedChordEndpointGrid N),
    {rows | epsilon <
      |postKickFixedCurveCovarianceKernelDeviation
        (ThetaNet iq.1) rows iq.2.1.1 iq.2.1.2|}

/-- The finite curve-net/source-grid bad event is Borel measurable. -/
theorem measurableSet_postKickFiniteCurveNetEndpointGridBadEvent
    {n r N : ℕ} {I : Type*} [Fintype I]
    (ThetaNet : I → ℝ → Fin r → ℝ) (epsilon : ℝ) :
    MeasurableSet (postKickFiniteCurveNetEndpointGridBadEvent
      (n := n) (N := N) ThetaNet epsilon) := by
  unfold postKickFiniteCurveNetEndpointGridBadEvent
  apply MeasurableSet.iUnion
  intro iq
  apply measurableSet_lt measurable_const
  have hdev : Measurable (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
      postKickFixedCurveCovarianceKernelDeviation
        (ThetaNet iq.1) rows iq.2.1.1 iq.2.1.2) := by
    unfold postKickFixedCurveCovarianceKernelDeviation
      postKickFixedCurveEmpiricalCovarianceKernel
    apply (measurable_const.mul ?_).sub measurable_const
    apply Finset.measurable_sum
    intro k _
    exact (measurable_postKickFixedCurveCovarianceRow
      (ThetaNet iq.1) iq.2.1.1 iq.2.1.2).comp (measurable_pi_apply k)
  simpa only [Real.norm_eq_abs] using hdev.norm

/-- Pullback of the finite bad event to the literal initialization space. -/
def initializationPostKickFiniteCurveNetEndpointGridBadEvent
    {n r N : ℕ} {I : Type*} [Fintype I]
    (ThetaNet : I → ℝ → Fin r → ℝ) (epsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationOuterFeatureMatrix n r ⁻¹'
    postKickFiniteCurveNetEndpointGridBadEvent (n := n) (N := N) ThetaNet epsilon

theorem measurableSet_initializationPostKickFiniteCurveNetEndpointGridBadEvent
    {n r N : ℕ} {I : Type*} [Fintype I]
    (ThetaNet : I → ℝ → Fin r → ℝ) (epsilon : ℝ) :
    MeasurableSet (initializationPostKickFiniteCurveNetEndpointGridBadEvent
      (n := n) (N := N) ThetaNet epsilon) :=
  (measurableSet_postKickFiniteCurveNetEndpointGridBadEvent
    (n := n) (N := N) ThetaNet epsilon).preimage
      (measurable_initializationOuterFeatureMatrix n r)

/-- The explicit fibre Hoeffding union bound transfers exactly to the
initialization preimage through the outer-feature-matrix pushforward law. -/
theorem measureReal_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le
    {n r N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {I : Type*} [Fintype I] (ThetaNet : I → ℝ → Fin r → ℝ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickFiniteCurveNetEndpointGridBadEvent
        (n := n) (N := N) ThetaNet epsilon) ≤
      (Fintype.card I * (N + 1) ^ 2) *
        (2 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-(n : ℝ)⁻¹) (n : ℝ)⁻¹))) := by
  unfold initializationPostKickFiniteCurveNetEndpointGridBadEvent
  rw [← map_measureReal_apply]
  · rw [initialization_outerFeatureMatrix_map_eq_pi_rowPair]
    exact measureReal_curveNet_endpointGrid_postKickCovarianceKernel_absTail_le
      hn hr hN ThetaNet hepsilon
  · exact measurable_initializationOuterFeatureMatrix n r
  · exact measurableSet_postKickFiniteCurveNetEndpointGridBadEvent
      (n := n) (N := N) ThetaNet epsilon

/-- Width-explicit form of the initialized finite bad-event tail. -/
theorem measureReal_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le_explicit
    {n r N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {I : Type*} [Fintype I] (ThetaNet : I → ℝ → Fin r → ℝ)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickFiniteCurveNetEndpointGridBadEvent
        (n := n) (N := N) ThetaNet epsilon) ≤
      (Fintype.card I * (N + 1) ^ 2) *
        (2 * Real.exp (-(epsilon ^ 2 * (n : ℝ) / 2))) := by
  have htail :=
    measureReal_initializationPostKickFiniteCurveNetEndpointGridBadEvent_le
      hn hr hN ThetaNet hepsilon
  rw [sum_postKickFixedCurveCovariance_subgaussianVariance_eq hn] at htail
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hexponent :
      -epsilon ^ 2 / (2 * (1 / (n : ℝ))) =
        -(epsilon ^ 2 * (n : ℝ) / 2) := by
    field_simp [hnreal]
  rwa [hexponent] at htail

/-- Outside the measurable finite bad event, deterministic curve-net and
source-grid interpolation gives uniform control over the entire admissible
class, assuming only the literal row `ℓ1` bound. -/
theorem abs_postKickFixedCurveCovarianceKernelDeviation_le_of_not_mem_initializationBadEvent
    {n r N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {I : Type*} [Fintype I] (ThetaNet : I → ℝ → Fin r → ℝ)
    (admissible : Set (ℝ → Fin r → ℝ))
    {R H L delta epsilon : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hdelta : 0 ≤ delta)
    (hbound : ∀ Theta ∈ admissible, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j| ≤ H)
    (hnetBound : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |ThetaNet i t j| ≤ H)
    (hnetLip : ∀ i, ∀ s t, ∀ j,
      |ThetaNet i s j - ThetaNet i t j| ≤ L * |s - t|)
    (hcover : ∀ Theta ∈ admissible, ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j - ThetaNet i t j| ≤ delta)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∉ initializationPostKickFiniteCurveNetEndpointGridBadEvent
      (n := n) (N := N) ThetaNet epsilon)
    (hrow : postKickFixedCurveRowL1Bound
      (initializationOuterFeatureMatrix n r z) R)
    {Theta : ℝ → Fin r → ℝ} (hTheta : Theta ∈ admissible)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |postKickFixedCurveCovarianceKernelDeviation Theta
        (initializationOuterFeatureMatrix n r z) x y| ≤
      epsilon + (R + H / 3) * (2 * delta + L * (4 / N)) := by
  have hgrid : ∀ i, ∀ q ∈ compactifiedChordEndpointGrid N,
      |postKickFixedCurveCovarianceKernelDeviation (ThetaNet i)
        (initializationOuterFeatureMatrix n r z) q.1 q.2| ≤ epsilon := by
    intro i q hq
    apply le_of_not_gt
    intro hbad
    apply hz
    exact Set.mem_iUnion.2 ⟨(i, ⟨q, hq⟩), hbad⟩
  exact abs_postKickFixedCurveCovarianceKernelDeviation_le_of_curveNet_grid
    hn hr hN ThetaNet admissible (initializationOuterFeatureMatrix n r z)
      hrow hH hL hdelta hbound hnetBound hnetLip hcover hgrid hTheta hx hy

end

end MMNNTrain
