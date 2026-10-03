import MMNNTrain.Initialization.Fields.Score.InitializationExactScoreQuadraticChernoffCalibration
import MMNNTrain.Initialization.Fields.Score.InitializationActualScoreProjectedEnergyReduction
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightUniformProjectedEnergySharp

/-!
# One spectral-mass budget for both signs of the exact score

The signed quadratic Chernoff theorem requests separate square-sum bounds
for a Hermitian score matrix and its negative. Both are the same Frobenius
mass, so the already available projected-row estimate pays them together.
-/

namespace MMNNTrain

noncomputable section

/-- Negating a real Hermitian matrix preserves its squared signed spectral
mass, independently of how its eigenvalues are ordered. -/
theorem signedQuadratic_neg_eigenvalue_sq_sum_eq
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian) :
    ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue (-Q) hQ.neg k ^ 2 =
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Q hQ k ^ 2 := by
  simp only [sourceInitialHiddenSignedQuadraticEigenvalue]
  rw [actualScoreSignedEigenvalue_sq_sum_eq_entry_sq_sum (-Q) hQ.neg,
    actualScoreSignedEigenvalue_sq_sum_eq_entry_sq_sum Q hQ]
  simp only [Matrix.neg_apply, neg_sq]

/-- Every positive-sign exact-score spectral-mass budget also pays the
negative-sign budget required by the quadratic small-ball theorem. -/
theorem exactScoreFiveProjection_negativeMass_of_positiveMass
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ) {S : ℝ}
    (hpositiveMass : ∀ j,
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
        (exactScoreProjectedHermitianMatrix e v (w j))
        (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)) k ^ 2 ≤ S) :
    ∀ j, ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
      (-exactScoreProjectedHermitianMatrix e v (w j))
      (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)).neg k ^ 2 ≤ S := by
  intro j
  rw [signedQuadratic_neg_eigenvalue_sq_sum_eq]
  exact hpositiveMass j

/-- The common projected-row event controls both signed spectral masses
without imposing an amplitude-dependent full-entry event.  Frequency support
and projected-row energy are properties of the exposed environment alone. -/
theorem exactScoreFiveProjection_bothMass_of_frequency_and_uniformProjectedEnergy
    {n r : ℕ} (hn : 0 < n) (z : InitializationCoordinate n r → ℝ)
    (fixed : FixedParameters n r) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    {rowThreshold netThreshold : ℝ}
    (hgood : z ∉ initializationOuterWeightUniformProjectedEnergySharpBadEvent
      n r rowThreshold netThreshold)
    (w : Fin 5 → Fin r → ℝ)
    (hw : ∀ j, ∑ i, w j i ^ 2 = 1) (x y : ℝ) :
    let e := nonAmplitudeEnvironmentTuple n r z
    let v := innerKernelCompactifiedChord fixed x y
    let S := (n : ℝ)⁻¹ *
      (2 * netThreshold + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * rowThreshold))
    (∀ j, ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
      (exactScoreProjectedHermitianMatrix e v (w j))
      (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)) k ^ 2 ≤ S) ∧
    (∀ j, ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
      (-exactScoreProjectedHermitianMatrix e v (w j))
      (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)).neg k ^ 2 ≤ S) := by
  dsimp only
  have hpos (j : Fin 5) :
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
        (exactScoreProjectedHermitianMatrix
          (nonAmplitudeEnvironmentTuple n r z) (innerKernelCompactifiedChord fixed x y) (w j))
        (exactScoreProjectedHermitianMatrix_isHermitian
          (nonAmplitudeEnvironmentTuple n r z) (innerKernelCompactifiedChord fixed x y)
          (w j)) k ^ 2 ≤
      (n : ℝ)⁻¹ *
        (2 * netThreshold +
          2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * rowThreshold)) := by
    have hrows : initializationOuterWeightProjectedEnergy n r (w j) z ≤
        2 * netThreshold +
          2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * rowThreshold) := by
      by_contra hnot
      apply hgood
      exact ⟨w j, hw j, lt_of_not_ge hnot⟩
    have hspectral :=
      exactScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_projectedOuterRowEnergy
        hn z fixed x y (w j) hfrequency
    have hroweq :
        ∑ l, (actualScoreProjectedOuterRow n r (w j) z l) ^ 2 =
          initializationOuterWeightProjectedEnergy n r (w j) z := by rfl
    rw [hroweq] at hspectral
    exact le_trans hspectral
      (mul_le_mul_of_nonneg_left hrows (inv_nonneg.mpr (Nat.cast_nonneg n)))
  exact ⟨hpos,
    exactScoreFiveProjection_negativeMass_of_positiveMass
      (nonAmplitudeEnvironmentTuple n r z) (innerKernelCompactifiedChord fixed x y) w hpos⟩

/-- On the common full-entry and projected-row event, every unit projected
exact-score direction has the same quantitative budget for both signs. -/
theorem exactScoreFiveProjection_bothMass_of_uniformProjectedEnergy
    {n r : ℕ} (hn : 0 < n) (B A W H : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (hentry : z ∈ fullEntryEvent n r B A W H)
    {rowThreshold netThreshold : ℝ}
    (hgood : z ∉ initializationOuterWeightUniformProjectedEnergySharpBadEvent
      n r rowThreshold netThreshold)
    (w : Fin 5 → Fin r → ℝ)
    (hw : ∀ j, ∑ i, w j i ^ 2 = 1) (x y : ℝ) :
    let e := nonAmplitudeEnvironmentTuple n r z
    let v := innerKernelCompactifiedChord (decodeInitialization z).1 x y
    let S := (n : ℝ)⁻¹ *
      (2 * netThreshold + 2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * rowThreshold))
    (∀ j, ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
      (exactScoreProjectedHermitianMatrix e v (w j))
      (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)) k ^ 2 ≤ S) ∧
    (∀ j, ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
      (-exactScoreProjectedHermitianMatrix e v (w j))
      (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)).neg k ^ 2 ≤ S) := by
  dsimp only
  have hpos (j : Fin 5) :
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
        (exactScoreProjectedHermitianMatrix
          (nonAmplitudeEnvironmentTuple n r z)
          (innerKernelCompactifiedChord (decodeInitialization z).1 x y) (w j))
        (exactScoreProjectedHermitianMatrix_isHermitian
          (nonAmplitudeEnvironmentTuple n r z)
          (innerKernelCompactifiedChord (decodeInitialization z).1 x y) (w j)) k ^ 2 ≤
      (n : ℝ)⁻¹ *
        (2 * netThreshold +
          2 * (1 / (4 * (r : ℝ))) * ((n : ℝ) * rowThreshold)) := by
    simpa only [sourceInitialHiddenSignedQuadraticEigenvalue] using
      (exactScoreProjectedHermitianMatrix_signedEigenvalue_sq_sum_le_of_uniformProjectedEnergy
        hn B A W H z hentry hgood (w j) (hw j) x y)
  exact ⟨hpos,
    exactScoreFiveProjection_negativeMass_of_positiveMass
      (nonAmplitudeEnvironmentTuple n r z)
      (innerKernelCompactifiedChord (decodeInitialization z).1 x y) w hpos⟩

#print axioms signedQuadratic_neg_eigenvalue_sq_sum_eq
#print axioms exactScoreFiveProjection_negativeMass_of_positiveMass
#print axioms exactScoreFiveProjection_bothMass_of_frequency_and_uniformProjectedEnergy
#print axioms exactScoreFiveProjection_bothMass_of_uniformProjectedEnergy

end

end MMNNTrain
