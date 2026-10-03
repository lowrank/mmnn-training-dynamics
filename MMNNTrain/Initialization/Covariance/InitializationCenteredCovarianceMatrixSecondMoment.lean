import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeFourthMoment

/-!
Finite-coordinate second moments of the centered frozen covariance.

After choosing an orthonormal basis for a finite frozen feature span, a row
family is represented by `row : Fin n → Fin d → ℝ`.  This file records the
exact second moment of every entry of its centered weighted covariance.  It
is the finite Gram calculation behind the Hilbert--Schmidt Markov route; no
operator-norm comparison is claimed here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The finite coordinate matrix of the covariance fluctuation
`n⁻¹ Σₖ (ξₖ² - 1/3) cₖ ⊗ cₖ`. -/
def initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix
    (n r d : ℕ) (row : Fin n → Fin d → ℝ)
    (z : InitializationCoordinate n r → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ (n : ℝ)⁻¹ * ∑ k,
    (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3) * row k i * row k j

/-- Each matrix entry is a deterministic weighted sum of the independent
centered amplitude squares. -/
theorem initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix_apply
    (n r d : ℕ) (row : Fin n → Fin d → ℝ)
    (z : InitializationCoordinate n r → ℝ) (i j : Fin d) :
    initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z i j =
      ∑ k, ((n : ℝ)⁻¹ * row k i * row k j) *
        (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3) := by
  unfold initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The exact entrywise second moment of the centered covariance matrix.
The diagonal amplitude calculation is the sole probabilistic input; all row
dependence remains in the displayed deterministic finite sum. -/
theorem integral_sq_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix_apply
    (n r d : ℕ) (hn : n ≠ 0) (row : Fin n → Fin d → ℝ) (i j : Fin d) :
    ∫ z,
      initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z i j ^ 2
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (2 / 9 : ℝ) * ∑ k, ((n : ℝ)⁻¹ * row k i * row k j) ^ 2 := by
  let weight : Fin n → ℝ := fun k ↦ (n : ℝ)⁻¹ * row k i * row k j
  calc
    ∫ z,
        initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z i j ^ 2
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) =
        ∫ z, (∑ k, weight k *
          (initializationStandardizedOutputAmplitudeVector n r z k ^ 2 - 1 / 3)) ^ 2
          ∂(initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)) := by
          apply integral_congr_ae
          filter_upwards with z
          rw [initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix_apply]
    _ = (2 / 9 : ℝ) * ∑ k, weight k ^ 2 :=
      initialization_standardizedOutputAmplitude_integral_sum_centered_sq_sq n r hn weight
    _ = (2 / 9 : ℝ) * ∑ k, ((n : ℝ)⁻¹ * row k i * row k j) ^ 2 := by rfl

/-- Summing the exact entry moments gives the finite-coordinate
Hilbert--Schmidt trace formula.  The right-hand side depends on a row only
through its squared Euclidean coordinate mass. -/
theorem sum_integral_sq_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix
    (n r d : ℕ) (hn : n ≠ 0) (row : Fin n → Fin d → ℝ) :
    ∑ i, ∑ j,
      ∫ z,
        initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z i j ^ 2
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) =
      (2 / 9 : ℝ) * ∑ k, (n : ℝ)⁻¹ ^ 2 * (∑ i, row k i ^ 2) ^ 2 := by
  rw [show (∑ i, ∑ j,
      ∫ z,
        initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z i j ^ 2
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ))) =
      ∑ i, ∑ j, (2 / 9 : ℝ) * ∑ k,
        ((n : ℝ)⁻¹ * row k i * row k j) ^ 2 by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact integral_sq_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix_apply
            n r d hn row i j]
  calc
    ∑ i, ∑ j, (2 / 9 : ℝ) * ∑ k,
        ((n : ℝ)⁻¹ * row k i * row k j) ^ 2 =
        (2 / 9 : ℝ) * ∑ i, ∑ j, ∑ k,
          ((n : ℝ)⁻¹ * row k i * row k j) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
    _ = (2 / 9 : ℝ) * ∑ k, ∑ i, ∑ j,
        ((n : ℝ)⁻¹ * row k i * row k j) ^ 2 := by
          congr 1
          calc
            ∑ i, ∑ j, ∑ k,
                ((n : ℝ)⁻¹ * row k i * row k j) ^ 2 =
                ∑ i, ∑ k, ∑ j,
                  ((n : ℝ)⁻¹ * row k i * row k j) ^ 2 := by
                    apply Finset.sum_congr rfl
                    intro i _
                    exact Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j,
                ((n : ℝ)⁻¹ * row k i * row k j) ^ 2 := Finset.sum_comm
    _ = (2 / 9 : ℝ) * ∑ k, (n : ℝ)⁻¹ ^ 2 * (∑ i, row k i ^ 2) ^ 2 := by
      apply congrArg ((2 / 9 : ℝ) * ·)
      apply Finset.sum_congr rfl
      intro k _
      calc
        ∑ i, ∑ j, ((n : ℝ)⁻¹ * row k i * row k j) ^ 2 =
            ∑ i, ∑ j, (n : ℝ)⁻¹ ^ 2 * row k i ^ 2 * row k j ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = (n : ℝ)⁻¹ ^ 2 * (∑ i, row k i ^ 2) ^ 2 := by
              calc
                ∑ i, ∑ j, (n : ℝ)⁻¹ ^ 2 * row k i ^ 2 * row k j ^ 2 =
                    (∑ i, ∑ j, row k i ^ 2 * row k j ^ 2) * (n : ℝ)⁻¹ ^ 2 := by
                      calc
                        ∑ i, ∑ j, (n : ℝ)⁻¹ ^ 2 * row k i ^ 2 * row k j ^ 2 =
                            ∑ i, (∑ j, row k i ^ 2 * row k j ^ 2) * (n : ℝ)⁻¹ ^ 2 := by
                              apply Finset.sum_congr rfl
                              intro i _
                              rw [Finset.sum_mul]
                              apply Finset.sum_congr rfl
                              intro j _
                              ring
                        _ = (∑ i, ∑ j, row k i ^ 2 * row k j ^ 2) * (n : ℝ)⁻¹ ^ 2 := by
                          rw [Finset.sum_mul]
                _ = ((∑ i, row k i ^ 2) * ∑ j, row k j ^ 2) * (n : ℝ)⁻¹ ^ 2 := by
                  rw [Fintype.sum_mul_sum]
                _ = (n : ℝ)⁻¹ ^ 2 * (∑ i, row k i ^ 2) ^ 2 := by
                  ring

/-- Unit Euclidean mass of every frozen row gives the width-decaying
finite-coordinate Hilbert--Schmidt second-moment bound `2 / (9 n)`. -/
theorem sum_integral_sq_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix_le
    (n r d : ℕ) (hn : n ≠ 0) (row : Fin n → Fin d → ℝ)
    (hrow : ∀ k, ∑ i, row k i ^ 2 ≤ 1) :
    ∑ i, ∑ j,
      ∫ z,
        initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z i j ^ 2
        ∂(initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)) ≤
      (2 / 9 : ℝ) * (n : ℝ)⁻¹ := by
  rw [sum_integral_sq_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix
    n r d hn row]
  have hn_real : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  have hmass_nonneg (k : Fin n) : 0 ≤ ∑ i, row k i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmass_sq (k : Fin n) : (∑ i, row k i ^ 2) ^ 2 ≤ 1 :=
    by simpa using (sq_le_sq₀ (hmass_nonneg k) zero_le_one).mpr (hrow k)
  calc
    (2 / 9 : ℝ) * ∑ k, (n : ℝ)⁻¹ ^ 2 * (∑ i, row k i ^ 2) ^ 2 ≤
        (2 / 9 : ℝ) * ∑ k, (n : ℝ)⁻¹ ^ 2 * 1 := by
          apply mul_le_mul_of_nonneg_left
          · apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul_of_nonneg_left (hmass_sq k) (sq_nonneg _)
          · norm_num
    _ = (2 / 9 : ℝ) * (n : ℝ)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.card_univ, Fintype.card_fin]
      field_simp

/-- The squared finite-coordinate covariance entry is integrable. -/
theorem integrable_sq_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix_apply
    (n r d : ℕ) (hn : n ≠ 0) (row : Fin n → Fin d → ℝ) (i j : Fin d) :
    Integrable (fun z ↦
      initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z i j ^ 2)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let weight : Fin n → ℝ := fun k ↦ (n : ℝ)⁻¹ * row k i * row k j
  have hweight := integrable_initializationStandardizedOutputAmplitude_sum_centered_sq_sq
    n r hn weight
  apply hweight.congr
  filter_upwards with z
  rw [initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix_apply]

/-- Squared Frobenius energy of the finite-coordinate centered covariance.
It is written as a literal finite sum, avoiding any choice of a competing
matrix norm. -/
def initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy
    (n r d : ℕ) (row : Fin n → Fin d → ℝ)
    (z : InitializationCoordinate n r → ℝ) : ℝ :=
  ∑ i, ∑ j,
    initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z i j ^ 2

/-- The finite-coordinate Frobenius energy is integrable. -/
theorem integrable_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy
    (n r d : ℕ) (hn : n ≠ 0) (row : Fin n → Fin d → ℝ) :
    Integrable (initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy
      n r d row) (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  unfold initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy
  apply integrable_finsetSum Finset.univ
  intro i _
  apply integrable_finsetSum Finset.univ
  intro j _
  exact integrable_sq_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix_apply
    n r d hn row i j

/-- Exact finite-coordinate Hilbert--Schmidt second moment. -/
theorem integral_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy_eq
    (n r d : ℕ) (hn : n ≠ 0) (row : Fin n → Fin d → ℝ) :
    ∫ z, initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r d row z
      ∂(initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) =
      (2 / 9 : ℝ) * ∑ k, (n : ℝ)⁻¹ ^ 2 * (∑ i, row k i ^ 2) ^ 2 := by
  have hentry (i j : Fin d) :=
    integrable_sq_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix_apply
      n r d hn row i j
  calc
    ∫ z, initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r d row z
        ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
        ∑ i, ∑ j, ∫ z,
          initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z i j ^ 2
          ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) := by
            unfold initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy
            calc
              ∫ z, ∑ i, ∑ j,
                  initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z i j
                    ^ 2
                  ∂(initializationProbabilitySpace n r :
                    Measure (InitializationCoordinate n r → ℝ)) =
                  ∑ i, ∫ z, ∑ j,
                    initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z
                      i j ^ 2
                    ∂(initializationProbabilitySpace n r :
                      Measure (InitializationCoordinate n r → ℝ)) :=
                integral_finsetSum Finset.univ fun i _ ↦
                  integrable_finsetSum Finset.univ fun j _ ↦
                    hentry i j
              _ = ∑ i, ∑ j, ∫ z,
                  initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d row z i j
                    ^ 2
                  ∂(initializationProbabilitySpace n r :
                    Measure (InitializationCoordinate n r → ℝ)) := by
                      apply Finset.sum_congr rfl
                      intro i _
                      exact integral_finsetSum Finset.univ fun j _ ↦ hentry i j
    _ = (2 / 9 : ℝ) * ∑ k, (n : ℝ)⁻¹ ^ 2 * (∑ i, row k i ^ 2) ^ 2 :=
      sum_integral_sq_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix n r d hn row

/-- Markov's inequality turns the exact finite-coordinate trace computation
into a width-decaying Frobenius-energy tail under a unit row-mass bound. -/
theorem measureReal_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy_ge_le
    (n r d : ℕ) (hn : n ≠ 0) (row : Fin n → Fin d → ℝ)
    (hrow : ∀ k, ∑ i, row k i ^ 2 ≤ 1) {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ^ 2 ≤
        initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r d row z} ≤
      ((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ :=
    initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r d row
  have hnonneg : 0 ≤ᵐ[μ] energy :=
    Filter.Eventually.of_forall fun z ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hintegrable : Integrable energy μ := by
    simpa only [energy, μ] using
      integrable_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy
        n r d hn row
  have hmoment : ∫ z, energy z ∂μ ≤ (2 / 9 : ℝ) * (n : ℝ)⁻¹ := by
    calc
      ∫ z, energy z ∂μ = (2 / 9 : ℝ) * ∑ k,
          (n : ℝ)⁻¹ ^ 2 * (∑ i, row k i ^ 2) ^ 2 := by
            simpa only [energy, μ] using
              integral_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy_eq
                n r d hn row
      _ ≤ (2 / 9 : ℝ) * (n : ℝ)⁻¹ := by
        rw [← sum_integral_sq_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix
          n r d hn row]
        exact sum_integral_sq_initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix_le
          n r d hn row hrow
  have hmarkov : radius ^ 2 * μ.real {z | radius ^ 2 ≤ energy z} ≤
      (2 / 9 : ℝ) * (n : ℝ)⁻¹ := by
    calc
      radius ^ 2 * μ.real {z | radius ^ 2 ≤ energy z} ≤ ∫ z, energy z ∂μ :=
        mul_meas_ge_le_integral_of_nonneg hnonneg hintegrable (radius ^ 2)
      _ ≤ (2 / 9 : ℝ) * (n : ℝ)⁻¹ := hmoment
  change μ.real {z | radius ^ 2 ≤ energy z} ≤ _
  rw [le_div_iff₀ (sq_pos_of_pos hradius)]
  simpa [mul_comm] using hmarkov

end

end MMNNTrain
