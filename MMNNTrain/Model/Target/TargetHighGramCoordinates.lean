import MMNNTrain.Initialization.SourceOutput.InitializationSourceOutputCovarianceApproximation
import MMNNTrain.Model.Target.TargetCenteredFiniteRank

/-!
The exact two-coordinate restriction of the direct-Taylor high-sector output
Gram to the manuscript's target space.  This reduces a prospective target
ridge to a finite weighted Gram inequality, but deliberately proves no such
inequality.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The `2 × 2` Gram matrix obtained by applying the adjoint of the
high-sector output map to the centered target coordinates. -/
noncomputable def directTaylorHighTargetGram (target : RealTrigPolynomial)
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (τ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.gram ℝ fun i =>
    ContinuousLinearMap.adjoint
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ)
      (target.centeredTargetL2Basis i)

/-- The finite centered-coordinate sum is exactly the existing target
synthesis map. -/
theorem sum_smul_centeredTargetL2Basis (target : RealTrigPolynomial)
    (a : Fin 2 → ℝ) :
    ∑ i, a i • target.centeredTargetL2Basis i =
      target.centeredTargetL2Synthesis (a 0) (a 1) := by
  rw [Fin.sum_univ_two]
  rfl

/-- The quadratic form of the target-restricted high Gram is the quadratic
form of the high-sector output covariance on the corresponding target
synthesis. -/
theorem directTaylorHighTargetGram_quadratic_eq_highCovariance
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (τ : ℝ) (a : Fin 2 → ℝ) :
    dotProduct a (Matrix.mulVec (target.directTaylorHighTargetGram e M τ) a) =
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance
          e M τ (target.centeredTargetL2Synthesis (a 0) (a 1)))
        (target.centeredTargetL2Synthesis (a 0) (a 1)) := by
  let H := sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighApproximation e M τ
  let f := target.centeredTargetL2Synthesis (a 0) (a 1)
  have hsum : ∑ i, a i • ContinuousLinearMap.adjoint H
      (target.centeredTargetL2Basis i) = ContinuousLinearMap.adjoint H f := by
    calc
      ∑ i, a i • ContinuousLinearMap.adjoint H (target.centeredTargetL2Basis i) =
          ∑ i, ContinuousLinearMap.adjoint H (a i • target.centeredTargetL2Basis i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
      _ = ContinuousLinearMap.adjoint H
          (∑ i, a i • target.centeredTargetL2Basis i) :=
        (map_sum (ContinuousLinearMap.adjoint H)
          (fun i => a i • target.centeredTargetL2Basis i) Finset.univ).symm
      _ = ContinuousLinearMap.adjoint H f := by
        rw [target.sum_smul_centeredTargetL2Basis]
  calc
    dotProduct a (Matrix.mulVec (target.directTaylorHighTargetGram e M τ) a) =
        inner ℝ (∑ i, a i • ContinuousLinearMap.adjoint H
          (target.centeredTargetL2Basis i))
          (∑ i, a i • ContinuousLinearMap.adjoint H
            (target.centeredTargetL2Basis i)) := by
      rw [directTaylorHighTargetGram]
      simpa only [star_trivial] using
        (Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ)
          (fun i => ContinuousLinearMap.adjoint H (target.centeredTargetL2Basis i)) a a)
    _ = inner ℝ (ContinuousLinearMap.adjoint H f) (ContinuousLinearMap.adjoint H f) := by
      rw [hsum]
    _ = inner ℝ (H (ContinuousLinearMap.adjoint H f)) f :=
      ContinuousLinearMap.adjoint_inner_right H (ContinuousLinearMap.adjoint H f) f
    _ = inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ
          (target.centeredTargetL2Synthesis (a 0) (a 1)))
        (target.centeredTargetL2Synthesis (a 0) (a 1)) := by
      rfl

/-- A finite weighted lower bound for the displayed `2 × 2` high Gram gives
the corresponding lower quadratic bound on the actual target subspace.
The matrix lower bound remains an explicit analytic hypothesis. -/
theorem directTaylorHighCovariance_quadratic_lower_on_target_of_matrix
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (τ κ : ℝ)
    (hlower : ∀ a : Fin 2 → ℝ,
      κ * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec (target.directTaylorHighTargetGram e M τ) a))
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    κ * ‖f‖ ^ 2 ≤
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ f) f := by
  obtain ⟨a, b, hab⟩ := target.exists_centeredTargetL2Synthesis_eq_of_mem hf
  let c : Fin 2 → ℝ := ![a, b]
  have hmatrix := hlower c
  rw [target.directTaylorHighTargetGram_quadratic_eq_highCovariance e M τ c] at hmatrix
  change κ * (a ^ 2 + b ^ 2 * target.centeredTargetL2Energy) ≤
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorHighCovariance e M τ
          (target.centeredTargetL2Synthesis a b))
        (target.centeredTargetL2Synthesis a b) at hmatrix
  rw [← target.norm_sq_centeredTargetL2Synthesis_eq, hab] at hmatrix
  exact hmatrix

end RealTrigPolynomial

end

end MMNNTrain
