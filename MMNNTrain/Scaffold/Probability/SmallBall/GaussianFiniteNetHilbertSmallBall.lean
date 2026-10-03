import MMNNTrain.Scaffold.Probability.SmallBall.GaussianFiniteFamilyHilbertSmallBall

/-!
Transfer of a finite Hilbert-Gaussian small-ball bound from a chosen finite
net to an arbitrary parameter family.

The deterministic covering estimate is kept as an explicit hypothesis.  This
lets the source point/chord chart supply its own metric and Lipschitz bound
without rebuilding the Gaussian argument.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A pointwise `δ`-approximation by a finite net transfers the finite-family
Hilbert Gaussian fifth-margin bound to the full parameter family, with radius
increased by `δ`. -/
theorem measure_exists_norm_le_of_hilbertGaussian_fifthMargin_of_finite_net
    {ι κ Ω E F : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (Y : κ → Ω → F) (net : ι → κ) (H : ι → E →ₗ[ℝ] F)
    (hGaussian : ∀ i, HasGaussianLaw (Y (net i)) P)
    (hcovariance : ∀ (i : ι) (a b : F),
      cov[fun ω ↦ inner ℝ a (Y (net i) ω), fun ω ↦ inner ℝ b (Y (net i) ω); P] =
        inner ℝ a ((H i ∘ₗ (H i).adjoint) b))
    {σ u δ : ℝ} (hσ : 0 < σ) (hsingular : ∀ i, σ ≤ (H i).singularValues 4)
    (hcover : ∀ k ω, ∃ i, ‖Y k ω - Y (net i) ω‖ ≤ δ) :
    P {ω | ∃ k, ‖Y k ω‖ ≤ u} ≤
      ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) *
          ENNReal.ofReal (2 * (u + δ))) ^ 5 := by
  calc
    P {ω | ∃ k, ‖Y k ω‖ ≤ u} ≤ P {ω | ∃ i, ‖Y (net i) ω‖ ≤ u + δ} := by
      apply measure_mono
      intro ω hω
      rcases hω with ⟨k, hk⟩
      rcases hcover k ω with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      calc
        ‖Y (net i) ω‖ = ‖(Y (net i) ω - Y k ω) + Y k ω‖ := by
          rw [sub_add_cancel]
        _ ≤ ‖Y (net i) ω - Y k ω‖ + ‖Y k ω‖ := norm_add_le _ _
        _ = ‖Y k ω - Y (net i) ω‖ + ‖Y k ω‖ := by
          rw [norm_sub_rev]
        _ ≤ δ + u := add_le_add hi hk
        _ = u + δ := add_comm _ _
    _ ≤ ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) *
          ENNReal.ofReal (2 * (u + δ))) ^ 5 := by
      simpa using measure_exists_norm_le_of_finite_hilbertGaussian_fifthMargin
        (fun i => Y (net i)) H hGaussian hcovariance hσ hsingular

end

end MMNNTrain
