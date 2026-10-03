import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticRankCertificateCandidate
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeTails

/-!
An explicit amplitude-box tail for the literal quadratic hidden-kick remainder.

The exact score's quadratic part is controlled here by a uniform entrywise
coefficient envelope and by the existing finite standardized-amplitude tail.
No coefficient envelope, fifth singular-value margin, or optimized choice of
the amplitude threshold is asserted: each remains an explicit analytic input.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The standardized-amplitude box used as the good set for the literal
quadratic remainder. -/
def sourceInitialHiddenKickQuadraticAmplitudeBox (n : ℕ) (B : ℝ) :
    Set (InitialAmplitudeEuclideanSpace n) :=
  {xi | ∀ k, |xi k| ≤ B}

/-- The deterministic remainder radius obtained from an entrywise coefficient
envelope `K` and a standardized-amplitude box of radius `B`. -/
def sourceInitialHiddenKickQuadraticAmplitudeBoxRemainderBound
    (n : ℕ) (B K : ℝ) : ℝ :=
  Real.sqrt (5 : ℝ) * (n : ℝ) ^ 2 * ((Real.sqrt (n : ℝ))⁻¹ * B) ^ 2 * K

/-- The finite union bound already available for failure of the standardized
amplitude box. -/
def sourceInitialHiddenKickQuadraticAmplitudeBoxTailBudget (n : ℕ) (B : ℝ) : ℝ :=
  ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ)))

/-- An entrywise coefficient envelope bounds one coordinate of the literal
quadratic remainder on the standardized-amplitude box. -/
theorem abs_sourceInitialHiddenKickQuadraticLiteralRemainder_apply_le_of_coefficient_envelope
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hxi : xi ∈ sourceInitialHiddenKickQuadraticAmplitudeBox n B)
    (hcoeff : ∀ j k l,
      |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤ K)
    (j : Fin 5) :
    |sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j| ≤
      (n : ℝ) ^ 2 * ((Real.sqrt (n : ℝ))⁻¹ * B) ^ 2 * K := by
  let D : ℝ := (Real.sqrt (n : ℝ))⁻¹ * B
  have hD : 0 ≤ D := by
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hB
  have hscaled (k : Fin n) : |(Real.sqrt (n : ℝ))⁻¹ * xi k| ≤ D := by
    rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hxi k) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hterm (k l : Fin n) :
      |(Real.sqrt (n : ℝ))⁻¹ * xi k| * |(Real.sqrt (n : ℝ))⁻¹ * xi l| *
          |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤ D * D * K := by
    calc
      |(Real.sqrt (n : ℝ))⁻¹ * xi k| * |(Real.sqrt (n : ℝ))⁻¹ * xi l| *
          |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤
          (D * |(Real.sqrt (n : ℝ))⁻¹ * xi l|) *
            |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hscaled k) (abs_nonneg _)) (abs_nonneg _)
      _ ≤ (D * D) * |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hscaled l) hD) (abs_nonneg _)
      _ ≤ D * D * K := by
          exact mul_le_mul_of_nonneg_left (hcoeff j k l) (mul_nonneg hD hD)
  have hfactor : (∑ _k : Fin n, ∑ _l : Fin n, D * D * K) =
      (n : ℝ) ^ 2 * D ^ 2 * K := by
    simp [nsmul_eq_mul]
    ring
  rw [sourceInitialHiddenKickQuadraticLiteralRemainder_apply]
  calc
    |∑ k, ∑ l,
        ((Real.sqrt (n : ℝ))⁻¹ * xi k) * ((Real.sqrt (n : ℝ))⁻¹ * xi l) *
          initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤
        ∑ k, |∑ l,
          ((Real.sqrt (n : ℝ))⁻¹ * xi k) * ((Real.sqrt (n : ℝ))⁻¹ * xi l) *
            initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, ∑ l,
        |((Real.sqrt (n : ℝ))⁻¹ * xi k) * ((Real.sqrt (n : ℝ))⁻¹ * xi l) *
          initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| := by
        apply Finset.sum_le_sum
        intro k _
        exact Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = ∑ k, ∑ l,
        |(Real.sqrt (n : ℝ))⁻¹ * xi k| * |(Real.sqrt (n : ℝ))⁻¹ * xi l| *
          |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| := by
        simp only [abs_mul]
    _ ≤ ∑ k, ∑ l, D * D * K := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro l _
        exact hterm k l
    _ = _ := by
        rw [hfactor]

/-- The entrywise coefficient envelope bounds the Euclidean norm of the
entire five-coordinate literal quadratic remainder on the amplitude box. -/
theorem norm_sourceInitialHiddenKickQuadraticLiteralRemainder_le_of_coefficient_envelope
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hxi : xi ∈ sourceInitialHiddenKickQuadraticAmplitudeBox n B)
    (hcoeff : ∀ j k l,
      |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤ K) :
    ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
      sourceInitialHiddenKickQuadraticAmplitudeBoxRemainderBound n B K := by
  let Q : ℝ := (n : ℝ) ^ 2 * ((Real.sqrt (n : ℝ))⁻¹ * B) ^ 2 * K
  have hQ : 0 ≤ Q := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hK
  have hcoordinate (j : Fin 5) :
      |sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j| ≤ Q := by
    simpa only [Q] using
      abs_sourceInitialHiddenKickQuadraticLiteralRemainder_apply_le_of_coefficient_envelope
        target v a e xi hB hK hxi hcoeff j
  have hright : 0 ≤ Real.sqrt (5 : ℝ) * Q :=
    mul_nonneg (Real.sqrt_nonneg _) hQ
  have hnorm : ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
      Real.sqrt (5 : ℝ) * Q := by
    apply (sq_le_sq₀ (norm_nonneg _) hright).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ j, (sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j) ^ 2 ≤
          ∑ _j : Fin 5, Q ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hQ).mpr (hcoordinate j)
      _ = (Real.sqrt (5 : ℝ) * Q) ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        conv_rhs => rw [mul_pow]
        rw [Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]
        ring
  calc
    ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
        Real.sqrt (5 : ℝ) * Q := hnorm
    _ = sourceInitialHiddenKickQuadraticAmplitudeBoxRemainderBound n B K := by
      unfold sourceInitialHiddenKickQuadraticAmplitudeBoxRemainderBound
      dsimp only [Q]
      ring

/-- The standardized initialized amplitude lies in the amplitude box outside
the existing all-coordinate standardized-amplitude tail. -/
theorem
    standardizedAmplitudeEuclidean_mem_quadraticAmplitudeBox_of_not_mem_allTail
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) {B : ℝ}
    (hz : z ∉ initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) :
    initializationStandardizedOutputAmplitudeEuclideanVector n r z ∈
      sourceInitialHiddenKickQuadraticAmplitudeBox n B := by
  intro k
  change |initializationStandardizedOutputAmplitudeVector n r z k| ≤ B
  exact abs_standardizedOutputAmplitude_le_of_not_mem_allTail n r z hz k

/-- Failure of the standardized-amplitude box is contained in the established
all-coordinate standardized-amplitude tail. -/
theorem standardizedAmplitude_quadraticAmplitudeBox_compl_subset_allTail
    (n r : ℕ) (B : ℝ) :
    {z | initializationStandardizedOutputAmplitudeEuclideanVector n r z ∈
      (sourceInitialHiddenKickQuadraticAmplitudeBox n B)ᶜ} ⊆
      initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B := by
  intro z hz
  by_contra htail
  exact hz
    (standardizedAmplitudeEuclidean_mem_quadraticAmplitudeBox_of_not_mem_allTail z htail)

/-- The complement of the amplitude-box good set has the existing finite
standardized Gaussian coordinate-union bound, now in the `ENNReal` form
required by the rank-five certificate. -/
theorem initializationStandardizedOutputAmplitude_quadraticAmplitudeBox_compl_measure_le
    (n r : ℕ) (hn : n ≠ 0) {B : ℝ} (hB : 0 ≤ B) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | initializationStandardizedOutputAmplitudeEuclideanVector n r z ∈
        (sourceInitialHiddenKickQuadraticAmplitudeBox n B)ᶜ} ≤
      ENNReal.ofReal (sourceInitialHiddenKickQuadraticAmplitudeBoxTailBudget n B) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have htailReal : P.real (initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) ≤
      sourceInitialHiddenKickQuadraticAmplitudeBoxTailBudget n B := by
    simpa only [P, sourceInitialHiddenKickQuadraticAmplitudeBoxTailBudget] using
      initialization_allStandardizedOutputAmplitude_absTail_measure_le n r hn hB
  have htailFinite : P (initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) ≠ ∞ :=
    MeasureTheory.measure_ne_top _ _
  have htail : P (initializationAllStandardizedOutputAmplitudeAbsTailEvent n r B) ≤
      ENNReal.ofReal (sourceInitialHiddenKickQuadraticAmplitudeBoxTailBudget n B) := by
    rw [← ENNReal.ofReal_toReal htailFinite]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using htailReal)
  exact (measure_mono
    (standardizedAmplitude_quadraticAmplitudeBox_compl_subset_allTail n r B)).trans htail

/-- A uniform coefficient envelope and a uniform fifth-singular-value margin
produce the literal rank-five certificate, with the amplitude-box tail as
its explicit quadratic-remainder failure budget. -/
noncomputable def hasSourceInitialHiddenKickQuadraticFiveRankCertificateOn_of_amplitudeBox
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma B K : ℝ)
    (hn : n ≠ 0) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hcoeff : ∀ e ∈ E, ∀ j k l,
      |initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l| ≤ K)
    (hfifth_singular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap) 4) :
    HasSourceInitialHiddenKickQuadraticFiveRankCertificateOn n r target v a E sigma
      (sourceInitialHiddenKickQuadraticAmplitudeBoxRemainderBound n B K)
      (sourceInitialHiddenKickQuadraticAmplitudeBoxTailBudget n B) := by
  apply hasSourceInitialHiddenKickQuadraticFiveRankCertificateOn_of_literalLinearization
    target v a E sigma
    (sourceInitialHiddenKickQuadraticAmplitudeBoxRemainderBound n B K)
    (sourceInitialHiddenKickQuadraticAmplitudeBoxTailBudget n B) htarget hv
    (fun _ ↦ sourceInitialHiddenKickQuadraticAmplitudeBox n B)
  · intro e he xi hxi
    exact norm_sourceInitialHiddenKickQuadraticLiteralRemainder_le_of_coefficient_envelope
      target v a e xi hB hK hxi (hcoeff e he)
  · intro e he
    exact initializationStandardizedOutputAmplitude_quadraticAmplitudeBox_compl_measure_le
      n r hn hB
  · exact hfifth_singular

end

end MMNNTrain
