import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorRemainderL2Bridge

/-!
A finite Euclidean-to-Hilbert bound for the exact direct-Taylor source
compression error.  The right side is the explicit Hilbert--Schmidt sum of
the standardized concrete `L²` remainder columns; no degree-dependent
Legendre estimate is asserted.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The squared norm of the direct-Taylor source-compression error is bounded
by the Euclidean square of `ξ` times the finite squared sum of its
standardized concrete remainder-column norms. -/
theorem norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (ξ : Fin n → ℝ) :
    ‖sourceInitialAmplitudeL2HilbertContinuousLinearMap e ξ -
      (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M ξ :
        InitialAmplitudeL2HilbertField r)‖ ^ 2 ≤
      (∑ k, ξ k ^ 2) * ∑ q, ∑ k,
        (|(Real.sqrt (n : ℝ))⁻¹| *
          ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 := by
  let remainder : Option (Fin r) → Lp ℝ 2 normalizedIntervalMeasure :=
    fun q => ∑ k, ((Real.sqrt (n : ℝ))⁻¹ * ξ k) •
      initialAmplitudeDirectTaylorRemainderL2 e q k M
  have hfield :
      sourceInitialAmplitudeL2HilbertContinuousLinearMap e ξ -
        (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M ξ :
          InitialAmplitudeL2HilbertField r) = WithLp.toLp 2 remainder := by
    apply PiLp.ext
    intro q
    change (sourceInitialAmplitudeL2HilbertContinuousLinearMap e ξ -
      (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M ξ :
        InitialAmplitudeL2HilbertField r)) q = remainder q
    exact sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_apply e M ξ q
  have hcoordinate (q : Option (Fin r)) :
      ‖remainder q‖ ^ 2 ≤
        (∑ k, ξ k ^ 2) * ∑ k,
          (|(Real.sqrt (n : ℝ))⁻¹| *
            ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 := by
    have hnorm : ‖remainder q‖ ≤ ∑ k, |ξ k| *
        (|(Real.sqrt (n : ℝ))⁻¹| *
          ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) := by
      calc
        ‖remainder q‖ ≤ ∑ k, ‖((Real.sqrt (n : ℝ))⁻¹ * ξ k) •
            initialAmplitudeDirectTaylorRemainderL2 e q k M‖ := by
          exact norm_sum_le _ _
        _ = ∑ k, |ξ k| * (|(Real.sqrt (n : ℝ))⁻¹| *
            ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          ring
    have hsum_nonneg : 0 ≤ ∑ k, |ξ k| *
        (|(Real.sqrt (n : ℝ))⁻¹| *
          ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) :=
      Finset.sum_nonneg fun _ _ =>
        mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    calc
      ‖remainder q‖ ^ 2 ≤
          (∑ k, |ξ k| * (|(Real.sqrt (n : ℝ))⁻¹| *
            ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hsum_nonneg).mpr hnorm
      _ ≤ (∑ k, ξ k ^ 2) * ∑ k,
          (|(Real.sqrt (n : ℝ))⁻¹| *
            ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 := by
        simpa only [sq_abs] using
          (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
            (fun k => |ξ k|)
            (fun k => |(Real.sqrt (n : ℝ))⁻¹| *
              ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖))
  rw [hfield]
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    (∑ q, ‖remainder q‖ ^ 2) ≤ ∑ q,
        (∑ k, ξ k ^ 2) * ∑ k,
          (|(Real.sqrt (n : ℝ))⁻¹| *
            ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 :=
      Finset.sum_le_sum fun q _ => hcoordinate q
    _ = (∑ k, ξ k ^ 2) * ∑ q, ∑ k,
        (|(Real.sqrt (n : ℝ))⁻¹| *
          ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 := by
      rw [Finset.mul_sum]

end

end MMNNTrain
