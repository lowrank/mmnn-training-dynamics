import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticEnergyMajorant
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeFourthMoment
import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickQuadraticRemainderBound

/-!
The diagonal part of the literal five-score quadratic remainder has an exact
width-decaying second moment under the initialized amplitude law.  This does
not discard the off-diagonal terms of the literal remainder: they require a
separate estimate before this result can bound the full exact score event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Centered diagonal part of one literal quadratic score coordinate. -/
def sourceInitialHiddenKickQuadraticCenteredDiagonal
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (j : Fin 5)
    (z : InitializationCoordinate n r → ℝ) : ℝ :=
  ∑ k, ((n : ℝ)⁻¹ *
      sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j k k) *
    (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3)

/-- Exact second moment: the diagonal fluctuation sees only the squared
diagonal coefficients, not the coarse PSD majorant trace. -/
theorem integral_sq_sourceInitialHiddenKickQuadraticCenteredDiagonal
    {n r : ℕ} (hn : n ≠ 0) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (j : Fin 5) :
    ∫ z, sourceInitialHiddenKickQuadraticCenteredDiagonal v a e j z ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (2 / 9 : ℝ) * ∑ k,
        ((n : ℝ)⁻¹ * sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j k k) ^ 2 := by
  exact initialization_standardizedOutputAmplitude_integral_sum_centered_sq_sq
    n r hn (fun k ↦ (n : ℝ)⁻¹ *
      sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j k k)

/-- An entrywise coefficient envelope yields a genuine `1/n` decay for the
centered diagonal component, in contrast to the nondecaying coarse PSD trace. -/
theorem integral_sq_sourceInitialHiddenKickQuadraticCenteredDiagonal_le
    {n r : ℕ} (hn : n ≠ 0) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (j : Fin 5) {K : ℝ} (hK : 0 ≤ K)
    (hcoeff : ∀ k, |sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j k k| ≤ K) :
    ∫ z, sourceInitialHiddenKickQuadraticCenteredDiagonal v a e j z ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) ≤
      (2 / 9 : ℝ) * (n : ℝ)⁻¹ * K ^ 2 := by
  rw [integral_sq_sourceInitialHiddenKickQuadraticCenteredDiagonal hn]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : (∑ k : Fin n,
      ((n : ℝ)⁻¹ * sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j k k) ^ 2) ≤
      ∑ _k : Fin n, ((n : ℝ)⁻¹ * K) ^ 2 := by
    apply Finset.sum_le_sum
    intro k _
    rw [← sq_abs ((n : ℝ)⁻¹ *
      sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j k k)]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hnpos.le) hK)).mpr
    calc
      |(n : ℝ)⁻¹ * sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j k k| =
          (n : ℝ)⁻¹ *
            |sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j k k| := by
              rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnpos.le)]
      _ ≤ (n : ℝ)⁻¹ * K :=
        mul_le_mul_of_nonneg_left (hcoeff k) (inv_nonneg.mpr hnpos.le)
  calc
    (2 / 9 : ℝ) * (∑ k : Fin n,
        ((n : ℝ)⁻¹ * sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j k k) ^ 2) ≤
      (2 / 9 : ℝ) * ∑ _k : Fin n, ((n : ℝ)⁻¹ * K) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (2 / 9 : ℝ) * (n : ℝ)⁻¹ * K ^ 2 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp

/-- For literal point-kernel score sections, the initialized outer-weight
envelope makes the centered diagonal second moment at most `8 W²/(9n)`. -/
theorem integral_sq_sourceInitialHiddenKickQuadraticCenteredDiagonal_innerKernel_le
    {n r : ℕ} (hn : n ≠ 0) (fixed : FixedParameters n r)
    (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (j : Fin 5)
    {W : ℝ} (hW : 0 ≤ W)
    (houter : ∀ l i, |initialOuterWeightFromEnvironment e l i| ≤ W) :
    ∫ z, sourceInitialHiddenKickQuadraticCenteredDiagonal
        (fun j ↦ innerKernel fixed (x j)) a e j z ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) ≤
      (8 / 9 : ℝ) * (n : ℝ)⁻¹ * W ^ 2 := by
  have hcoeff (k : Fin n) :
      |sourceInitialHiddenKickQuadraticCoefficientMatrix
        (fun j ↦ innerKernel fixed (x j)) a e j k k| ≤ 2 * W := by
    change |initialHiddenKickScoreQuadraticCoefficient e
      (innerKernel fixed (x j)) (a j) k k| ≤ 2 * W
    exact (abs_initialHiddenKickScoreQuadraticCoefficient_innerKernel_le
      hn e fixed (x j) (a j) k k).trans
        (mul_le_mul_of_nonneg_left (houter k (a j)) (by norm_num))
  have hbound := integral_sq_sourceInitialHiddenKickQuadraticCenteredDiagonal_le
    hn (fun j ↦ innerKernel fixed (x j)) a e j
    (mul_nonneg (by norm_num) hW) hcoeff
  convert hbound using 1; ring

end

end MMNNTrain
