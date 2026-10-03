import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceDirectTaylorHilbertSchmidtBound

/-!
The deterministic `H^10`-field substitution in the finite direct-Taylor
source-compression bound.  The finite environment lift is retained exactly;
no full-entry transfer or degree-dependent approximation rate is claimed.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The direct-Taylor source-compression error is bounded by coefficient
energy times the square of the standardized smooth-core `H^10` jet
Hilbert--Schmidt norm at the same lifted non-amplitude environment. -/
theorem norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le_H10JetHSNorm
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (ξ : Fin n → ℝ)
    (hM : 10 ≤ M) :
    ‖sourceInitialAmplitudeL2HilbertContinuousLinearMap e ξ -
      (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M ξ :
        InitialAmplitudeL2HilbertField r)‖ ^ 2 ≤
      (∑ k, ξ k ^ 2) *
        sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM ^ 2 := by
  have hcolumn (q : Option (Fin r)) (k : Fin n) :
      (|(Real.sqrt (n : ℝ))⁻¹| *
        ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 ≤
        ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM‖ ^ 2 := by
    have hnorm : |(Real.sqrt (n : ℝ))⁻¹| *
        ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖ ≤
        ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        (norm_smul_initialAmplitudeDirectTaylorRemainderL2_le_sourceH10Jet e q k M hM)
    exact (sq_le_sq₀
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mpr hnorm
  have hsum : ∑ q, ∑ k,
      (|(Real.sqrt (n : ℝ))⁻¹| *
        ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 ≤
      sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM ^ 2 := by
    calc
      (∑ q, ∑ k, (|(Real.sqrt (n : ℝ))⁻¹| *
          ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2) ≤
          ∑ q, ∑ k,
            ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
              (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
              (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro q _
        exact Finset.sum_le_sum fun k _ => hcolumn q k
      _ = sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM ^ 2 := by
        rw [sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm,
          Real.sq_sqrt]
        · simp only [Fintype.sum_prod_type]
        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    ‖sourceInitialAmplitudeL2HilbertContinuousLinearMap e ξ -
        (sourceInitialAmplitudeDirectTaylorL2HilbertCompression e M ξ :
          InitialAmplitudeL2HilbertField r)‖ ^ 2 ≤
        (∑ k, ξ k ^ 2) * ∑ q, ∑ k,
          (|(Real.sqrt (n : ℝ))⁻¹| *
            ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖) ^ 2 :=
      norm_sq_sourceInitialAmplitudeL2Hilbert_sub_directTaylorCompression_le e M ξ
    _ ≤ (∑ k, ξ k ^ 2) *
        sourceInitialAmplitudeDirectTaylorRemainderH10JetHSNorm
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 M hM ^ 2 :=
      mul_le_mul_of_nonneg_left hsum
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end

end MMNNTrain
