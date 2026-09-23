import MMNNTrain.InitializationPostKickFiniteCurveNetBadEvent
import MMNNTrain.InitializationPostKickEmpiricalPopulationKernelOperatorBound

/-!
# Finite curve-net event to the literal post-kick operator

This file closes the deterministic chain from a finite measurable net event
to the empirical/population operator comparison for the actual initialized
post-kick hidden curve.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- Outside the finite curve-net bad event, membership of the literal
post-kick curve in the covered class yields the required operator-norm bound. -/
theorem norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_of_finiteCurveNet
    {n r N : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    {I : Type*} [Fintype I] (ThetaNet : I → ℝ → Fin r → ℝ)
    (admissible : Set (ℝ → Fin r → ℝ))
    {R H L delta epsilon : ℝ}
    (hR : 0 ≤ R) (hH : 0 ≤ H) (hL : 0 ≤ L) (hdelta : 0 ≤ delta)
    (hepsilon : 0 ≤ epsilon)
    (hbound : ∀ Theta ∈ admissible, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j| ≤ H)
    (hnetBound : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |ThetaNet i t j| ≤ H)
    (hnetLip : ∀ i, ∀ s t, ∀ j,
      |ThetaNet i s j - ThetaNet i t j| ≤ L * |s - t|)
    (hcover : ∀ Theta ∈ admissible, ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j,
      |Theta t j - ThetaNet i t j| ≤ delta)
    (target : RealTrigPolynomial) (expansion : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∉ initializationPostKickFiniteCurveNetEndpointGridBadEvent
      (n := n) (N := N) ThetaNet epsilon)
    (hrow : postKickFixedCurveRowL1Bound
      (initializationOuterFeatureMatrix n r z) R)
    (hTheta : (initializationPostFirstKickHiddenCurveContinuousMap
      target expansion z : ℝ → Fin r → ℝ) ∈ admissible) :
    ‖initializationPostFirstKickOutputFeatureCovariance target
        (etaKick n r expansion) z -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤
      epsilon + (R + H / 3) * (2 * delta + L * (4 / N)) := by
  let eta := epsilon + (R + H / 3) * (2 * delta + L * (4 / N))
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have heta : 0 ≤ eta := by
    dsimp only [eta]
    positivity
  apply norm_initializationPostFirstKickOutputFeatureCovariance_sub_population_le_on_sourceIcc
    hn hr target expansion z heta
  intro x hx y hy
  exact abs_postKickFixedCurveCovarianceKernelDeviation_le_of_not_mem_initializationBadEvent
    hn hr hN ThetaNet admissible hH hL hdelta hbound hnetBound hnetLip hcover
      hz hrow hTheta hx hy

end

end MMNNTrain
