import MMNNTrain.Scaffold.Probability.SmallBall.GaussianHilbertCovarianceFiveSmallBall

/-!
A finite-net union bound for the Hilbert Gaussian five-direction reduction.

This is the finite part of the manuscript's point/chord small-ball argument:
once a source-specific covariance identity and fifth singular-value margin are
available at every net point, the only price for the net is its literal finite
sum.  It does not construct the source chart, its net, or the missing margin.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

noncomputable section

/-- A finite family of Hilbert-valued Gaussian fields with a common fifth
singular-value margin has a finite-net small-ball bound.  The result is stated
for norms, so each field's five orthonormal coordinate bound is used only via
the elementary implication `‖Y‖ ≤ u → |⟪a, Y⟫| ≤ u`. -/
theorem measure_exists_norm_le_of_finite_hilbertGaussian_fifthMargin
    {ι Ω E F : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (Y : ι → Ω → F) (H : ι → E →ₗ[ℝ] F)
    (hGaussian : ∀ p, HasGaussianLaw (Y p) P)
    (hcovariance : ∀ (p : ι) (a b : F),
      cov[fun ω ↦ inner ℝ a (Y p ω), fun ω ↦ inner ℝ b (Y p ω); P] =
        inner ℝ a ((H p ∘ₗ (H p).adjoint) b))
    {σ u : ℝ} (hσ : 0 < σ) (hsingular : ∀ p, σ ≤ (H p).singularValues 4) :
    P {ω | ∃ p, ‖Y p ω‖ ≤ u} ≤
      ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
  classical
  let C : ENNReal :=
    (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5
  have hpoint (p : ι) : P {ω | ‖Y p ω‖ ≤ u} ≤ C := by
    obtain ⟨a, ha, hsmallBall⟩ :=
      exists_orthonormal_finFive_projection_smallBall_of_covariance_eq_gram
        (hGaussian p) (H p) (hcovariance p) hσ (hsingular p)
    calc
      P {ω | ‖Y p ω‖ ≤ u} ≤ P {ω | ∀ i, |inner ℝ (a i) (Y p ω)| ≤ u} := by
        apply measure_mono
        intro ω hω i
        calc
          |inner ℝ (a i) (Y p ω)| = ‖inner ℝ (a i) (Y p ω)‖ := by
            rw [Real.norm_eq_abs]
          _ ≤ ‖a i‖ * ‖Y p ω‖ := norm_inner_le_norm _ _
          _ = ‖Y p ω‖ := by rw [ha.norm_eq_one, one_mul]
          _ ≤ u := hω
      _ ≤ C := by simpa [C] using hsmallBall
  calc
    P {ω | ∃ p, ‖Y p ω‖ ≤ u} = P (⋃ p, {ω | ‖Y p ω‖ ≤ u}) := by
      congr 1
      ext ω
      simp
    _ ≤ ∑ p, P {ω | ‖Y p ω‖ ≤ u} := measure_iUnion_fintype_le P _
    _ ≤ ∑ _ : ι, C := by
      apply Finset.sum_le_sum
      intro p _
      exact hpoint p
    _ = ∑ _ : ι,
        (ENNReal.ofReal ((√(2 * Real.pi) * σ)⁻¹) * ENNReal.ofReal (2 * u)) ^ 5 := by
      rfl

end

end MMNNTrain
