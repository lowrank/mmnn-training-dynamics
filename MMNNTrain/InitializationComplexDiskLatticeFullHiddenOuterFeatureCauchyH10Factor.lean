import MMNNTrain.InitializationComplexDiskLatticeFullHiddenOuterFeatureCauchyH10Field
import MMNNTrain.InitializationFullEntryComplexEnvelopeAggregation
import MMNNTrain.InitializationSourceNormalizationCancellation

/-!
Exact extraction of the common radius-two geometric factor from the
full-hidden outer-feature Cauchy `H^10` field envelope.  The remaining finite
option-column Hilbert--Schmidt residual is left explicit.
-/

namespace MMNNTrain

noncomputable section

/-- The non-geometric part of one standardized full-hidden outer-feature
Cauchy `H^10` column envelope. -/
def initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelope
    (n r : ℕ) (N : ℕ) (energyBound ε W : ℝ) (q : Option (Fin r)) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    match q with
    | none => √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 *
          initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
            n r N energyBound ε W *
          (M + 1).factorial / (M - m.1).factorial) ^ 2)
    | some _ => √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 *
          initializationComplexDiskLatticeFullHiddenOuterWeightCosineFeatureCauchyAmplitude
            n r N energyBound ε W *
          (M + 1).factorial / (M - m.1).factorial) ^ 2)

/-- The finite option-column Hilbert--Schmidt aggregation of the residual
full-hidden outer-feature Cauchy envelopes. -/
def initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
    (n r : ℕ) (N : ℕ) (energyBound ε W : ℝ) (M : ℕ) : ℝ :=
  √(∑ qk : Option (Fin r) × Fin n,
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelope
      n r N energyBound ε W qk.1 M ^ 2)

/-- The output component of the full-hidden outer-feature Cauchy residual. -/
def initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
    (n r : ℕ) (N : ℕ) (energyBound ε W : ℝ) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    √(∑ m : Fin 11,
      (((2 : ℝ)⁻¹) ^ m.1 *
        initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
          n r N energyBound ε W *
        (M + 1).factorial / (M - m.1).factorial) ^ 2)

/-- The response component of the full-hidden outer-feature Cauchy residual. -/
def initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
    (n r : ℕ) (N : ℕ) (energyBound ε W : ℝ) (M : ℕ) : ℝ :=
  |(Real.sqrt (n : ℝ))⁻¹| *
    √(∑ m : Fin 11,
      (((2 : ℝ)⁻¹) ^ m.1 *
        initializationComplexDiskLatticeFullHiddenOuterWeightCosineFeatureCauchyAmplitude
          n r N energyBound ε W *
        (M + 1).factorial / (M - m.1).factorial) ^ 2)

private theorem scaled_geometricTaylorH10Envelope_factor
    (n M : ℕ) (A : ℝ) :
    |(Real.sqrt (n : ℝ))⁻¹| *
      √(∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A (2 : ℝ)⁻¹ m ^ 2) =
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        (|(Real.sqrt (n : ℝ))⁻¹| *
          √(∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
              (M - m.1).factorial) ^ 2)) := by
  have hq : 0 ≤ ((2 : ℝ)⁻¹) ^ (M + 1) := by positivity
  have hsum :
      (∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A (2 : ℝ)⁻¹ m ^ 2) =
        (((2 : ℝ)⁻¹) ^ (M + 1)) ^ 2 *
          ∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
              (M - m.1).factorial) ^ 2 := by
    calc
      (∑ m : Fin 11, geometricTaylorH10DerivativeEnvelope M A (2 : ℝ)⁻¹ m ^ 2) =
          ∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ (M + 1) *
              (((1 / 2 : ℝ)) ^ m.1 * A * (M + 1).factorial /
                (M - m.1).factorial)) ^ 2 := by
          simp_rw [geometricTaylorH10DerivativeEnvelope_factor]
      _ = ∑ m : Fin 11, (((2 : ℝ)⁻¹) ^ (M + 1)) ^ 2 *
          (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
            (M - m.1).factorial) ^ 2 := by
          apply Finset.sum_congr rfl
          intro m _
          ring
      _ = (((2 : ℝ)⁻¹) ^ (M + 1)) ^ 2 *
          ∑ m : Fin 11,
            (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
              (M - m.1).factorial) ^ 2 := by
          rw [Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg (((2 : ℝ)⁻¹) ^ (M + 1))),
    Real.sqrt_sq_eq_abs, abs_of_nonneg hq]
  ring_nf

/-- Each full-hidden outer-feature Cauchy column envelope has the exact
common radius-two factor `(1 / 2)^(M + 1)`. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope_factor
    (n r : ℕ) (N : ℕ) (energyBound ε W : ℝ) (q : Option (Fin r)) (M : ℕ) :
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
        n r N energyBound ε W q M =
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelope
          n r N energyBound ε W q M := by
  cases q <;>
    unfold initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope
      initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelope <;>
    exact scaled_geometricTaylorH10Envelope_factor n M _

private theorem sqrt_sum_sq_factor
    {ι : Type*} [Fintype ι] (q : ℝ) (hq : 0 ≤ q) (f : ι → ℝ) :
    √(∑ i, (q * f i) ^ 2) = q * √(∑ i, (f i) ^ 2) := by
  have hsum : (∑ i, (q * f i) ^ 2) = q ^ 2 * ∑ i, (f i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq_eq_abs, abs_of_nonneg hq]

/-- The full-hidden outer-feature Cauchy `H^10` Hilbert--Schmidt envelope has
the exact common factor `(1 / 2)^(M + 1)`. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm_factor
    (n r : ℕ) (N : ℕ) (energyBound ε W : ℝ) (M : ℕ) :
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
        n r N energyBound ε W M =
      ((2 : ℝ)⁻¹) ^ (M + 1) *
        initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
          n r N energyBound ε W M := by
  unfold initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10EnvelopeHSNorm
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
  simp_rw [initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10Envelope_factor]
  apply sqrt_sum_sq_factor
  positivity

private theorem initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_eq
    (n r : ℕ) (N : ℕ) (energyBound ε W : ℝ) (M : ℕ) :
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
        n r N energyBound ε W M =
      √((n : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
            n r N energyBound ε W M ^ 2 +
        (r : ℝ) * (n : ℝ) *
          initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
            n r N energyBound ε W M ^ 2) := by
  unfold initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelope,
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope,
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  ring

private theorem sourceInitialAmplitudeDirectTaylorH10ResidualEnvelope_le
    (n M : ℕ) (A : ℝ) (hA : 0 ≤ A) (hM : 10 ≤ M) :
    |(Real.sqrt (n : ℝ))⁻¹| *
      √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
          (M - m.1).factorial) ^ 2) ≤
      |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) * A * (M + 1 : ℝ) ^ 11 := by
  have hP : 0 ≤ (M + 1 : ℝ) ^ 11 := by positivity
  have hAP : 0 ≤ A * (M + 1 : ℝ) ^ 11 := mul_nonneg hA hP
  have hterm : ∀ m : Fin 11,
      ((2 : ℝ)⁻¹) ^ m.1 * A * ((M + 1).factorial : ℝ) /
          (M - m.1).factorial ≤ A * (M + 1 : ℝ) ^ 11 := by
    intro m
    have hq : ((2 : ℝ)⁻¹) ^ m.1 ≤ 1 := by
      apply pow_le_one₀ <;> norm_num
    have hratio := factorial_ratio_le_pow_of_fin11 M hM m
    have hbase : (1 : ℝ) ≤ M + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le M)
    have hmorder : m.1 + 1 ≤ 11 := by omega
    have hpower : (M + 1 : ℝ) ^ (m.1 + 1) ≤ (M + 1 : ℝ) ^ 11 := by
      exact pow_le_pow_right₀ hbase hmorder
    have hratio' : ((M + 1).factorial : ℝ) / (M - m.1).factorial ≤
        (M + 1 : ℝ) ^ 11 := hratio.trans hpower
    calc
      ((2 : ℝ)⁻¹) ^ m.1 * A * ((M + 1).factorial : ℝ) /
          (M - m.1).factorial ≤
          1 * A * ((M + 1).factorial : ℝ) / (M - m.1).factorial := by
            gcongr
      _ = A * (((M + 1).factorial : ℝ) / (M - m.1).factorial) := by ring
      _ ≤ A * (M + 1 : ℝ) ^ 11 := by gcongr
  have hsum :
      (∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
          (M - m.1).factorial) ^ 2) ≤
        (11 : ℝ) * (A * (M + 1 : ℝ) ^ 11) ^ 2 := by
    calc
      (∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
          (M - m.1).factorial) ^ 2) ≤
          ∑ _m : Fin 11, (A * (M + 1 : ℝ) ^ 11) ^ 2 := by
            apply Finset.sum_le_sum
            intro m _
            exact (sq_le_sq₀ (by positivity) hAP).mpr (hterm m)
      _ = (11 : ℝ) * (A * (M + 1 : ℝ) ^ 11) ^ 2 := by norm_num
  have hsqrt :
      √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
          (M - m.1).factorial) ^ 2) ≤
        √(11 : ℝ) * (A * (M + 1 : ℝ) ^ 11) := by
    calc
      √(∑ m : Fin 11,
        (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
          (M - m.1).factorial) ^ 2) ≤
          √((11 : ℝ) * (A * (M + 1 : ℝ) ^ 11) ^ 2) :=
        Real.sqrt_le_sqrt hsum
      _ = √(11 : ℝ) * (A * (M + 1 : ℝ) ^ 11) := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (11 : ℝ)),
          Real.sqrt_sq_eq_abs, abs_of_nonneg hAP]
  calc
    |(Real.sqrt (n : ℝ))⁻¹| *
        √(∑ m : Fin 11,
          (((2 : ℝ)⁻¹) ^ m.1 * A * (M + 1).factorial /
            (M - m.1).factorial) ^ 2) ≤
        |(Real.sqrt (n : ℝ))⁻¹| *
          (√(11 : ℝ) * (A * (M + 1 : ℝ) ^ 11)) :=
      mul_le_mul_of_nonneg_left hsqrt (abs_nonneg _)
    _ = |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) * A * (M + 1 : ℝ) ^ 11 := by ring

private theorem sqrt_output_response_commonFactor_sq
    (r W c A P : ℝ) (hc : 0 ≤ c) (hA : 0 ≤ A) (hP : 0 ≤ P) :
    √((c * A * P) ^ 2 + (r : ℝ) * (c * (W * A) * P) ^ 2) =
      c * A * P * √(1 + (r : ℝ) * W ^ 2) := by
  have hcommon : 0 ≤ c * A * P := mul_nonneg (mul_nonneg hc hA) hP
  rw [show (c * A * P) ^ 2 + (r : ℝ) * (c * (W * A) * P) ^ 2 =
      (c * A * P) ^ 2 * (1 + (r : ℝ) * W ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg (c * A * P)), Real.sqrt_sq_eq_abs,
    abs_of_nonneg hcommon]

/-- For nonempty source width, degree at least ten, and nonnegative
outer-weight scale, the full-hidden Cauchy residual is bounded by the
radius-seven output amplitude, the degree-eleven loss, and
`sqrt(1 + r W^2)`. -/
theorem initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_le_explicit
    (n r : ℕ) (N : ℕ) (energyBound ε W : ℝ) (M : ℕ)
    (hn : n ≠ 0) (hM : 10 ≤ M) (hW : 0 ≤ W) :
    initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm
      n r N energyBound ε W M ≤
      √(11 : ℝ) *
        initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
          n r N energyBound ε W *
        (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2) := by
  let A := initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude
    n r N energyBound ε W
  let c : ℝ := |(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ)
  let P : ℝ := (M + 1 : ℝ) ^ 11
  have hA : 0 ≤ A := by
    dsimp only [A, initializationComplexDiskLatticeFullHiddenOuterFeatureCauchyAmplitude]
    exact (Real.exp_pos _).le
  have hc : 0 ≤ c := by
    dsimp only [c]
    positivity
  have hP : 0 ≤ P := by
    dsimp only [P]
    positivity
  have hout :
      initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
          n r N energyBound ε W M ≤ c * A * P := by
    dsimp only [c, A, P]
    exact sourceInitialAmplitudeDirectTaylorH10ResidualEnvelope_le n M _ hA hM
  have hresponse :
      initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
          n r N energyBound ε W M ≤ c * (W * A) * P := by
    have hWA : 0 ≤ W * A := mul_nonneg hW hA
    dsimp only [initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope,
      initializationComplexDiskLatticeFullHiddenOuterWeightCosineFeatureCauchyAmplitude]
    exact sourceInitialAmplitudeDirectTaylorH10ResidualEnvelope_le n M _ hWA hM
  have hout0 : 0 ≤
      initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
          n r N energyBound ε W M := by
    unfold initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
    positivity
  have hresponse0 : 0 ≤
      initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
          n r N energyBound ε W M := by
    unfold initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
    positivity
  have hUpperOut0 : 0 ≤ c * A * P := mul_nonneg (mul_nonneg hc hA) hP
  have hUpperResponse0 : 0 ≤ c * (W * A) * P :=
    mul_nonneg (mul_nonneg hc (mul_nonneg hW hA)) hP
  rw [initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorRemainderH10ResidualEnvelopeHSNorm_eq]
  calc
    √((n : ℝ) *
        initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorOutputH10ResidualEnvelope
          n r N energyBound ε W M ^ 2 +
      (r : ℝ) * (n : ℝ) *
        initializationComplexDiskLatticeFullHiddenOuterFeatureCauchySourceInitialAmplitudeDirectTaylorResponseH10ResidualEnvelope
          n r N energyBound ε W M ^ 2) ≤
        √((n : ℝ) * (c * A * P) ^ 2 +
          (r : ℝ) * (n : ℝ) * (c * (W * A) * P) ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hout0 hUpperOut0).mpr hout)
          (by positivity)
      · exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hresponse0 hUpperResponse0).mpr hresponse)
          (by positivity)
    _ = √(n : ℝ) *
        √((c * A * P) ^ 2 + (r : ℝ) * (c * (W * A) * P) ^ 2) :=
      sqrt_nat_weighted_output_response_sq_sum_eq n r _ _
    _ = √(n : ℝ) *
        (c * A * P * √(1 + (r : ℝ) * W ^ 2)) := by
      rw [sqrt_output_response_commonFactor_sq r W c A P hc hA hP]
    _ = √(11 : ℝ) * A * (M + 1 : ℝ) ^ 11 *
        √(1 + (r : ℝ) * W ^ 2) := by
      dsimp only [c, P]
      calc
        Real.sqrt (n : ℝ) *
            (|(Real.sqrt (n : ℝ))⁻¹| * √(11 : ℝ) * A *
              (M + 1 : ℝ) ^ 11 * √(1 + (r : ℝ) * W ^ 2)) =
            (Real.sqrt (n : ℝ) * |(Real.sqrt (n : ℝ))⁻¹|) *
              (√(11 : ℝ) * A * (M + 1 : ℝ) ^ 11 *
                √(1 + (r : ℝ) * W ^ 2)) := by ring
        _ = _ := by
          rw [sourceNormalization_sqrt_mul_abs_inv_eq_one n hn]
          ring

end

end MMNNTrain
