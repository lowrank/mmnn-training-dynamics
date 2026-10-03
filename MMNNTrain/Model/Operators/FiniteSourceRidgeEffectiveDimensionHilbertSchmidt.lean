import MMNNTrain.Model.Operators.FiniteRankCovarianceRidgeEnergy
import MMNNTrain.Model.Operators.FiniteSourceRidgeEffectiveDimension
import MMNNTrain.Initialization.Reference.InitializationStrictComplementHilbertSchmidtReduction
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
The Hilbert--Schmidt bound for finite-source ridge effective dimension.

The Gram and covariance ridge resolvents intertwine through the source map.
Consequently the existing covariance-resolvent energy estimate bounds every
source-basis contribution, and the finite sum is exactly the squared
coordinate Hilbert--Schmidt norm.  This is deterministic finite-rank algebra;
it does not provide a scale-sensitive Hilbert--Schmidt estimate for a
particular reference feature map.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A finite source map intertwines its Gram and covariance ridge resolvents.
This transports the standard covariance-resolvent energy estimate to the
finite-source effective-dimension summands. -/
theorem finiteRankGramResolvent_apply_intertwines_covarianceResolvent
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) (x : E) :
    T (finiteRankGramResolvent T mu hmu x) =
      finiteRankCovarianceResolvent T mu hmu (T x) := by
  have hgram : (ContinuousLinearMap.adjoint T) (T (finiteRankGramResolvent T mu hmu x)) +
      mu • finiteRankGramResolvent T mu hmu x = x := by
    simpa only [finiteRankGramShift, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply] using finiteRankGramResolvent_apply T hmu x
  have hshift : finiteRankCovarianceShift T mu (T (finiteRankGramResolvent T mu hmu x)) =
      T x := by
    change T ((ContinuousLinearMap.adjoint T)
      (T (finiteRankGramResolvent T mu hmu x))) +
        mu • T (finiteRankGramResolvent T mu hmu x) = T x
    simpa only [map_add, map_smul] using congrArg T hgram
  have hleft : finiteRankCovarianceResolvent T mu hmu
      (finiteRankCovarianceShift T mu (T (finiteRankGramResolvent T mu hmu x))) =
      T (finiteRankGramResolvent T mu hmu x) := by
    have h := congrArg (fun S : H →L[ℝ] H ↦
      S (T (finiteRankGramResolvent T mu hmu x)))
      (finiteRankCovarianceResolvent_mul_shift T hmu)
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  calc
    T (finiteRankGramResolvent T mu hmu x) =
        finiteRankCovarianceResolvent T mu hmu
          (finiteRankCovarianceShift T mu (T (finiteRankGramResolvent T mu hmu x))) :=
      hleft.symm
    _ = finiteRankCovarianceResolvent T mu hmu (T x) := by rw [hshift]

/-- Map-level finite-source covariance/Gram resolvent identity.  It removes
the ambient Hilbert-space inverse from the range of the source feature map. -/
theorem finiteRankCovarianceResolvent_comp_eq_comp_gramResolvent
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) :
    finiteRankCovarianceResolvent T mu hmu ∘L T =
      T ∘L finiteRankGramResolvent T mu hmu := by
  apply ContinuousLinearMap.ext
  intro x
  exact (finiteRankGramResolvent_apply_intertwines_covarianceResolvent T hmu x).symm

/-- The covariance-resolvent energy of a source-range vector is exactly the
corresponding source-Gram quadratic form. -/
theorem finiteRankCovarianceResolvent_quadratic_range_eq_sourceGram
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) {mu : ℝ} (hmu : 0 < mu) (x : E) :
    inner ℝ (finiteRankCovarianceResolvent T mu hmu (T x)) (T x) =
      inner ℝ (finiteRankGramResolvent T mu hmu x)
        (ContinuousLinearMap.adjoint T (T x)) := by
  rw [← finiteRankGramResolvent_apply_intertwines_covarianceResolvent T hmu x]
  rw [← ContinuousLinearMap.adjoint_inner_right T
    (finiteRankGramResolvent T mu hmu x) (T x)]

/-- The finite-source ridge effective dimension is bounded by source
Hilbert--Schmidt mass divided by the ridge. -/
theorem finiteSourceRidgeEffectiveDimension_le_hilbertSchmidt_sq_div
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {mu : ℝ} (hmu : 0 < mu) :
    finiteSourceRidgeEffectiveDimension T mu hmu ≤
      euclideanBasisHilbertSchmidtNorm T ^ 2 / mu := by
  apply (le_div_iff₀ hmu).mpr
  unfold finiteSourceRidgeEffectiveDimension
  calc
    (∑ k : Fin n, inner ℝ
        (T (finiteRankGramResolvent T mu hmu (EuclideanSpace.basisFun (Fin n) ℝ k)))
        (T (EuclideanSpace.basisFun (Fin n) ℝ k))) * mu =
        ∑ k : Fin n, mu * inner ℝ
          (T (finiteRankGramResolvent T mu hmu (EuclideanSpace.basisFun (Fin n) ℝ k)))
          (T (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ ∑ k : Fin n, ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [finiteRankGramResolvent_apply_intertwines_covarianceResolvent]
      exact finiteRankCovarianceResolvent_quadratic_le_norm_sq T hmu _
    _ = euclideanBasisHilbertSchmidtNorm T ^ 2 :=
      (euclideanBasisHilbertSchmidtNorm_sq T).symm

/-- Any supplied Hilbert--Schmidt envelope immediately gives the associated
finite-source ridge effective-dimension envelope. -/
theorem finiteSourceRidgeEffectiveDimension_le_of_hilbertSchmidt_le
    {n : ℕ} (T : InitialAmplitudeEuclideanSpace n →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure)
    {mu rho : ℝ} (hmu : 0 < mu)
    (hrho : euclideanBasisHilbertSchmidtNorm T ≤ rho) :
    finiteSourceRidgeEffectiveDimension T mu hmu ≤ rho ^ 2 / mu := by
  have hhs_nonneg : 0 ≤ euclideanBasisHilbertSchmidtNorm T := by
    unfold euclideanBasisHilbertSchmidtNorm
    exact norm_nonneg _
  have hrho_nonneg : 0 ≤ rho := hhs_nonneg.trans hrho
  calc
    finiteSourceRidgeEffectiveDimension T mu hmu ≤
        euclideanBasisHilbertSchmidtNorm T ^ 2 / mu :=
      finiteSourceRidgeEffectiveDimension_le_hilbertSchmidt_sq_div T hmu
    _ ≤ rho ^ 2 / mu :=
      div_le_div_of_nonneg_right
        ((sq_le_sq₀ hhs_nonneg hrho_nonneg).mpr hrho) hmu.le

end

end MMNNTrain
