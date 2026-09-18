import MMNNTrain.InitializationCauchyUniformReferenceCalibration
import MMNNTrain.InitializationLogarithmicRankTargetExplicitMesh

/-!
Uniform positivity calibration for the target-reference determinant threshold
at the manuscript logarithmic hidden rank.  The target mesh tail already has
its rate; this module chooses its two fixed tolerances after a cofinal
determinant floor so the retained threshold is strictly positive.
-/

namespace MMNNTrain

open Filter MeasureTheory Topology

noncomputable section

namespace RealTrigPolynomial

/-- Four uniform entry bounds control the explicit `2 x 2` determinant loss. -/
theorem finiteTwoDeterminantEntrywiseLoss_le_of_abs_le
    {A : Matrix (Fin 2) (Fin 2) ℝ} {H q : ℝ} (hH : ∀ i j, |A i j| ≤ H)
    (hq : 0 ≤ q) : finiteTwoDeterminantEntrywiseLoss A q ≤ 4 * H * q + 2 * q ^ 2 := by
  have h00 := mul_le_mul_of_nonneg_right (hH 0 0) hq
  have h01 := mul_le_mul_of_nonneg_right (hH 0 1) hq
  have h10 := mul_le_mul_of_nonneg_right (hH 1 0) hq
  have h11 := mul_le_mul_of_nonneg_right (hH 1 1) hq
  unfold finiteTwoDeterminantEntrywiseLoss
  nlinarith

/-- A fixed positive determinant floor selects one width- and rank-uniform
entrywise tolerance whose finite determinant loss is strictly below that
floor. -/
theorem exists_pos_targetReferenceDeterminantLossTolerance_of_det_floor
    (target : RealTrigPolynomial) {d : ℝ} (hd : 0 < d) :
    ∃ q : ℝ, 0 < q ∧ ∀ n r : ℕ,
      finiteTwoDeterminantEntrywiseLoss
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) q <
        d := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let H : ℝ := (1 / 2 : ℝ) * C ^ 2
  let L : ℝ := 4 * H + 1
  have hHnonneg : 0 ≤ H := by
    dsimp only [H]
    positivity
  have hLpos : 0 < L := by
    dsimp only [L]
    linarith
  let q : ℝ := min (1 / 2 : ℝ) (d / (2 * L))
  have hq : 0 < q := by
    dsimp only [q]
    exact lt_min (by norm_num) (div_pos hd (by positivity))
  have hqhalf : q ≤ 1 / 2 := by
    dsimp only [q]
    exact min_le_left _ _
  have hqL : q * L ≤ d / 2 := by
    have hqdiv : q ≤ d / (2 * L) := by
      dsimp only [q]
      exact min_le_right _ _
    calc
      q * L ≤ (d / (2 * L)) * L := mul_le_mul_of_nonneg_right hqdiv hLpos.le
      _ = d / 2 := by field_simp [hLpos.ne']
  have hquad : 2 * q ^ 2 ≤ q := by
    have hfactor : 0 ≤ q * (1 / 2 - q) :=
      mul_nonneg hq.le (sub_nonneg.mpr hqhalf)
    nlinarith
  refine ⟨q, hq, ?_⟩
  intro n r
  have hentry : ∀ i j : Fin 2,
      |initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
        H := by
    intro i j
    simpa only [H, C] using
      abs_targetBasisTestPopulationReference_apply_le_half_envelope_sq target n r i j
  calc
    finiteTwoDeterminantEntrywiseLoss
        (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r) q ≤
        4 * H * q + 2 * q ^ 2 :=
      finiteTwoDeterminantEntrywiseLoss_le_of_abs_le hentry hq.le
    _ ≤ (4 * H + 1) * q := by nlinarith
    _ = q * L := by rfl
    _ ≤ d / 2 := hqL
    _ < d := by linarith

/-- A supplied cofinal target-reference determinant floor feeds the already
calibrated logarithmic-rank determinant tail without reselecting that floor. -/
theorem exists_eventually_targetReferenceDetLowerTail_logarithmicRank_of_floor
    (target : RealTrigPolynomial) {R d meshBudget epsilon D : ℝ} (hR : 2 ≤ R)
    (hfloor : ∀ᶠ n : ℕ in atTop,
      d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
        target n (logarithmicHiddenRank R n)).det)
    (hmeshBudget : 0 < meshBudget) (hepsilon : 0 < epsilon) (hD : 0 ≤ D) :
    ∃ delta sigma : ℝ, 0 < delta ∧ delta < 1 ∧ 0 < sigma ∧
      ∀ᶠ n : ℕ in atTop,
        (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
          Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
          (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
            target n (logarithmicHiddenRank R n)
            (d - finiteTwoDeterminantEntrywiseLoss
              (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target n (logarithmicHiddenRank R n))
              (epsilon + meshBudget)))ᶜ < logarithmicTailTolerance n D := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  obtain ⟨delta, sigma, hdelta, hdelta_lt_one, hsigma, hmesh⟩ :=
    exists_eventually_targetRelativeBandExplicitMeshCalibration_logarithmicRank
      target hRpos hmeshBudget
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  let a : ℝ := meshBudget / (4 * C ^ 2)
  have ha : 0 < a := by
    dsimp only [a, C]
    positivity
  have hrate := eventually_four_mul_targetReferenceRelativeBandFailureCharge_lt
    target hR ha hdelta hdelta_lt_one hsigma hepsilon hD
  refine ⟨delta, sigma, hdelta, hdelta_lt_one, hsigma, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 1),
    hfloor, hmesh, hrate] with n hn hpositiveRank hfloor hmesh hrate
  have hnPos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnNe : n ≠ 0 := Nat.ne_of_gt hnPos
  have hrPos : 0 < logarithmicHiddenRank R n :=
    lt_of_lt_of_le Nat.zero_lt_one hpositiveRank
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    n (logarithmicHiddenRank R n) (n : ℝ) a
  have hN : 0 < N := by
    dsimp only [N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      n (logarithmicHiddenRank R n) (n : ℝ) a
  have htail := measureReal_targetBasisTestReferenceDetLowerEvent_compl_le_relativeBand
    (0 : Fin n) hnNe hrPos hN target delta (9 * sigma * (n : ℝ)) (n : ℝ)
      epsilon meshBudget d hdelta.le hdelta_lt_one hmesh.1 (by positivity)
      (Nat.cast_nonneg _) hepsilon.le hmesh.2 hfloor
  have hcharge :
      8 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n (logarithmicHiddenRank R n) delta (9 * sigma * (n : ℝ)) +
          2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
            Real.exp (-(3 * (n : ℝ) / 2))) < logarithmicTailTolerance n D := by
    have hvariance :
        (↑(∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
          (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)) : ℝ) =
          C ^ 4 / (n : ℝ) := by
      simpa only [C, NNReal.coe_sum] using targetBasisTestGramEntry_varianceSum_eq target hnNe
    have hnonneg : 0 ≤
        8 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n (logarithmicHiddenRank R n) delta (9 * sigma * (n : ℝ)) +
            2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
              Real.exp (-(3 * (n : ℝ) / 2))) := by
      unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
      positivity
    have hscaled : 4 *
        (8 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
            (-target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n)
            (target.outerFeatureMatrixFiberTargetBasisTestGramEntryEnvelope n))) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
              initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
                n (logarithmicHiddenRank R n) delta (9 * sigma * (n : ℝ)) +
            2 * (logarithmicHiddenRank R n : ℝ) * (n : ℝ) *
              Real.exp (-(3 * (n : ℝ) / 2)))) < logarithmicTailTolerance n D := by
      rw [hvariance]
      dsimp only [N, a, C] at hrate ⊢
      exact hrate
    nlinarith
  exact htail.trans_lt hcharge

/-- Positive centered target energy gives a positive retained target
determinant threshold and its full inverse-logarithmic lower-tail estimate. -/
theorem exists_pos_eventually_targetReferenceDetLowerTail_logarithmicRank_posThreshold
    (target : RealTrigPolynomial) {R D : ℝ} (hR : 2 ≤ R)
    (henergy : 0 < target.centeredTargetL2Energy) (hD : 0 ≤ D) :
    ∃ d q delta sigma : ℝ, 0 < d ∧ 0 < q ∧ 0 < delta ∧ delta < 1 ∧ 0 < sigma ∧
      ∀ᶠ n : ℕ in atTop,
        0 < d - finiteTwoDeterminantEntrywiseLoss
          (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target n (logarithmicHiddenRank R n)) q ∧
        (initializationProbabilitySpace n (logarithmicHiddenRank R n) :
          Measure (InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ)).real
          (initializationOuterFeatureMatrixFiberTargetBasisTestReferenceDetLowerEvent
            target n (logarithmicHiddenRank R n)
            (d - finiteTwoDeterminantEntrywiseLoss
              (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
                target n (logarithmicHiddenRank R n)) q))ᶜ < logarithmicTailTolerance n D := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  obtain ⟨d, hd, hfloor⟩ :=
    exists_pos_eventually_targetBasisTestPopulationReference_det_lower_logarithmicRank
      target hRpos henergy
  obtain ⟨q, hq, hloss⟩ :=
    exists_pos_targetReferenceDeterminantLossTolerance_of_det_floor target hd
  let epsilon : ℝ := q / 2
  let meshBudget : ℝ := q / 2
  have hepsilon : 0 < epsilon := by
    dsimp only [epsilon]
    positivity
  have hmeshBudget : 0 < meshBudget := by
    dsimp only [meshBudget]
    positivity
  obtain ⟨delta, sigma, hdelta, hdelta_lt_one, hsigma, htail⟩ :=
    exists_eventually_targetReferenceDetLowerTail_logarithmicRank_of_floor
      target hR hfloor hmeshBudget hepsilon hD
  refine ⟨d, q, delta, sigma, hd, hq, hdelta, hdelta_lt_one, hsigma, ?_⟩
  filter_upwards [htail] with n htail
  have hsum : epsilon + meshBudget = q := by
    dsimp only [epsilon, meshBudget]
    ring
  rw [hsum] at htail
  exact ⟨sub_pos.mpr (hloss n (logarithmicHiddenRank R n)), htail⟩

end RealTrigPolynomial

end

end MMNNTrain
