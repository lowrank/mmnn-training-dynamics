import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordDiagonalActualTailCalibration

/-!
The diagonal mesh/reference-tail calibration is upgraded from an arbitrarily
large selected width to an eventual statement at every sufficiently large
diagonal width.
-/

namespace MMNNTrain

open Filter Topology

noncomputable section

namespace RealTrigPolynomial

/-- The compactified relative-band mesh budget and its literal Cauchy-facing
hidden-energy failure hold with suitable rank and mesh data at every
sufficiently large diagonal width. -/
theorem eventually_diagonalGaussianChord_mesh_actualRelativeBandCalibration
    (target : RealTrigPolynomial) {rho epsilon q : ℝ} (hrho : 0 < rho)
    (hepsilon : 0 < epsilon) (hq : 0 < q) :
    ∀ᶠ t : ℕ in atTop, ∃ N : ℕ, ∃ delta eta failureBudget : ℝ,
      5 ≤ t ∧ 0 < N ∧ 0 < delta ∧ delta < 1 ∧
      2 / (9 * (t : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
      0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
      initializationAllHiddenWeightRowEnergyThreshold t t failureBudget = (t : ℝ) ∧
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho ∧
      target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
        t t N delta eta epsilon failureBudget < q := by
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  let a : ℝ := rho / (4 * C ^ 2)
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  let delta : ℝ := min (1 / 2) (9 * rho / (64 * C ^ 2))
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min (by norm_num) (by positivity)
  have hdelta_lt_one : delta < 1 := by
    dsimp only [delta]
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let sigma : ℝ := rho / (8 * C ^ 2)
  have hsigma : 0 < sigma := by
    dsimp only [sigma]
    positivity
  let c : ℝ := 81 * sigma ^ 2 / 8
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 / (9 * delta) ≤ (M : ℝ) := exists_nat_ge _
  have hrank : ∀ t : ℕ, M ≤ t → 2 / (9 * (t : ℝ) + 2) ≤ delta := by
    intro t ht
    have hden : 0 < 9 * (t : ℝ) + 2 := by positivity
    apply (div_le_iff₀ hden).mpr
    have hmul := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 9 * delta)
    have hdelta_ne : delta ≠ 0 := ne_of_gt hdelta
    field_simp [hdelta_ne] at hmul
    have hMt : (M : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hscale : 9 * delta * (M : ℝ) ≤ 9 * delta * (t : ℝ) := by gcongr
    nlinarith
  have hrankEvent : ∀ᶠ t : ℕ in atTop,
      2 / (9 * (t : ℝ) + 2) ≤ delta :=
    eventually_atTop.2 ⟨M, fun t ht ↦ hrank t ht⟩
  have hledgerEvent : ∀ᶠ t : ℕ in atTop,
      ((initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
        t t (t : ℝ) a + 1 : ℕ) : ℝ) ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * sigma * (t : ℝ)) +
          8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) +
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) < q :=
    (tendsto_diagonalGaussianChord_jointFailureCharge_zero target ha hdelta hdelta_lt_one
      hsigma hepsilon).eventually (Iio_mem_nhds hq)
  have henergyEvent : ∀ᶠ t : ℕ in atTop,
      2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) < a / 2 :=
    tendsto_diagonalGaussianChord_energyCharge_zero.eventually (Iio_mem_nhds (half_pos ha))
  have hprofileLim : Tendsto (fun t : ℕ ↦ Real.exp (-(c * (t : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hprofileEvent : ∀ᶠ t : ℕ in atTop,
      Real.exp (-(c * (t : ℝ))) < rho / (32 * C ^ 2) :=
    hprofileLim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 5, hrankEvent, hledgerEvent, henergyEvent, hprofileEvent]
    with t ht htRank hledger henergy hprofileExp
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have htne : t ≠ 0 := Nat.ne_of_gt htpos
  let eta : ℝ := 9 * sigma * (t : ℝ)
  have heta : 0 ≤ eta := by
    dsimp only [eta]
    positivity
  let N := initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice
    t t (t : ℝ) a
  have hN : 0 < N := by
    dsimp only [N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceMeshResolutionChoice_pos
      t t (t : ℝ) a
  let failureBudget : ℝ :=
    4 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2))
  have hfailureBudget : 0 < failureBudget := by
    dsimp only [failureBudget]
    positivity
  have hfailureBudget_le : failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) := by
    have hexp : Real.exp (-(3 * (t : ℝ) / 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have htNonneg : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
      nlinarith
    calc
      failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) * 1 := by
        dsimp only [failureBudget]
        gcongr
      _ = 4 * (t : ℝ) * (t : ℝ) := by ring
  have hthreshold : initializationAllHiddenWeightRowEnergyThreshold t t failureBudget =
      (t : ℝ) := by
    dsimp only [failureBudget]
    exact initializationAllHiddenWeightRowEnergyThreshold_eq_of_charge t t htne htne (t : ℝ)
  have hmesh : initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
      t t N (t : ℝ) < a := by
    dsimp only [N]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess_lt_of_choice
      htpos htpos (Nat.cast_nonneg _) ha henergy
  have hsum : (∑ _j ∈ (Finset.univ : Finset (Fin t)),
      boundedIntervalSubgaussianVariance 0 4) = (4 : NNReal) * (t : NNReal) := by
    norm_num [boundedIntervalSubgaussianVariance, Finset.sum_const, nsmul_eq_mul]
    ring
  have hlinear : eta / (18 * (t : ℝ)) = sigma / 2 := by
    dsimp only [eta]
    have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast htne
    field_simp
    ring
  have hquadratic : eta ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) = c * (t : ℝ) := by
    rw [hsum]
    dsimp only [eta, c]
    push_cast
    have htReal : (t : ℝ) ≠ 0 := by exact_mod_cast htne
    field_simp
    ring
  have hquadratic_neg : -eta ^ 2 /
      (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
        boundedIntervalSubgaussianVariance 0 4) : ℝ)) = -(c * (t : ℝ)) := by
    rw [show -eta ^ 2 /
        (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
          boundedIntervalSubgaussianVariance 0 4) : ℝ)) =
        -(eta ^ 2 / (2 * (↑(∑ _j ∈ (Finset.univ : Finset (Fin t)),
          boundedIntervalSubgaussianVariance 0 4) : ℝ))) by ring]
    rw [hquadratic]
  have hdeltaSmall : 2 * delta / 9 ≤ rho / (32 * C ^ 2) := by
    have hbound : delta ≤ 9 * rho / (64 * C ^ 2) := by
      dsimp only [delta]
      exact min_le_right _ _
    calc
      2 * delta / 9 ≤ 2 * (9 * rho / (64 * C ^ 2)) / 9 := by gcongr
      _ = rho / (32 * C ^ 2) := by ring
  have hsigmaHalf : sigma / 2 = rho / (16 * C ^ 2) := by
    dsimp only [sigma]
    ring
  have hprofileDeviation :
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        t delta eta < rho / (8 * C ^ 2) := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    rw [hlinear, hquadratic_neg, hsigmaHalf]
    have hsixteenth : rho / (16 * C ^ 2) = 2 * (rho / (32 * C ^ 2)) := by ring
    have heighth : rho / (8 * C ^ 2) = 4 * (rho / (32 * C ^ 2)) := by ring
    rw [hsixteenth, heighth]
    nlinarith
  have hcombined :
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget) < rho / C ^ 2 := by
    rw [hthreshold]
    calc
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N (t : ℝ) <
          rho / (8 * C ^ 2) + rho / (4 * C ^ 2) := by gcongr
      _ = 3 * rho / (8 * C ^ 2) := by ring
      _ < rho / C ^ 2 := by
        rw [show 3 * rho / (8 * C ^ 2) = (3 * rho / 8) / C ^ 2 by ring]
        apply (div_lt_div_iff_of_pos_right hC2).mpr
        nlinarith
  have hbudget : C ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤ rho := by
    apply le_of_lt
    calc
      C ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
              t delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
              (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) <
          C ^ 2 * (rho / C ^ 2) := mul_lt_mul_of_pos_left hcombined hC2
      _ = rho := by field_simp [hC.ne']
  have hledgerN :
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            t t delta (9 * sigma * (t : ℝ)) +
          8 * Real.exp (-epsilon ^ 2 /
            (2 * (target.centeredTargetL2BasisRepresentativeEnvelope ^ 4 / (t : ℝ))))) +
        2 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) < q := by
    simpa only [N] using hledger
  have hfailure := diagonalGaussianChord_actualRelativeBandFailure_lt_of_ledger
    target htne (show failureBudget =
      4 * (t : ℝ) * (t : ℝ) * Real.exp (-(3 * (t : ℝ) / 2)) by rfl) hledgerN
  refine ⟨N, delta, eta, failureBudget, ht, hN, hdelta, hdelta_lt_one, htRank,
    heta, hfailureBudget, hfailureBudget_le, hthreshold, ?_, hfailure⟩
  simpa only [C] using hbudget

/-- A returned compactified mesh budget also controls the relative-band width.
The profile deviation contains the nonnegative term `2 * delta / 9`, while
the compactified mesh excess is nonnegative, so no internal choice of `delta`
needs to be exposed by the eventual selector. -/
theorem diagonalGaussianChord_mesh_delta_le_of_profile_budget
    (target : RealTrigPolynomial) {t N : ℕ} {delta eta tau rho : ℝ}
    (ht : 0 < t) (hN : 0 < N) (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (hbudget : target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N tau) ≤
      rho) :
    delta ≤ 9 * rho /
      (2 * target.centeredTargetL2BasisRepresentativeEnvelope ^ 2) := by
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  have htReal : 0 < (t : ℝ) := by exact_mod_cast ht
  have hprofile : 2 * delta / 9 ≤
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        t delta eta := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
    have heta_term : 0 ≤ eta / (18 * (t : ℝ)) := by positivity
    have hexp : 0 ≤ Real.exp (-eta ^ 2 / (2 * ∑ _j ∈ (Finset.univ : Finset (Fin t)),
        boundedIntervalSubgaussianVariance 0 4)) := by positivity
    nlinarith
  have hmesh : 0 ≤
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N tau := by
    unfold initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    have hNReal : 0 < (N : ℝ) := by exact_mod_cast hN
    positivity
  have hsum : 2 * delta / 9 ≤
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N tau :=
    hprofile.trans (le_add_of_nonneg_right hmesh)
  have hscaled : C ^ 2 * (2 * delta / 9) ≤ rho := by
    calc
      C ^ 2 * (2 * delta / 9) ≤ C ^ 2 *
          (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
            t delta eta +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N tau) :=
        mul_le_mul_of_nonneg_left hsum hC2.le
      _ ≤ rho := by simpa only [C] using hbudget
  apply (le_div_iff₀ (mul_pos (by norm_num) hC2)).2
  nlinarith

/-- Choosing the mesh budget as `q * C^2 / 288` makes the selected relative
band width small enough for the canonical `2 * delta` complement budget. -/
theorem eventually_diagonalGaussianChord_mesh_actualRelativeBandCalibration_with_delta_le_q_div_sixty_four
    (target : RealTrigPolynomial) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ t : ℕ in atTop, ∃ N : ℕ, ∃ delta eta failureBudget : ℝ,
      5 ≤ t ∧ 0 < N ∧ 0 < delta ∧ delta < 1 ∧
      2 / (9 * (t : ℝ) + 2) ≤ delta ∧ 0 ≤ eta ∧
      0 < failureBudget ∧ failureBudget ≤ 4 * (t : ℝ) * (t : ℝ) ∧
      initializationAllHiddenWeightRowEnergyThreshold t t failureBudget = (t : ℝ) ∧
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 *
        (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
          t delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess t t N
          (initializationAllHiddenWeightRowEnergyThreshold t t failureBudget)) ≤
        q * target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 / 288 ∧
      delta ≤ q / 64 ∧
      target.targetBasisTestPopulationReferenceRelativeBandHiddenEnergyFailure
        t t N delta eta 1 failureBudget < q := by
  let C := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 < C := by
    dsimp only [C]
    exact target.centeredTargetL2BasisRepresentativeEnvelope_pos
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  let rho : ℝ := q * C ^ 2 / 288
  have hrho : 0 < rho := by
    dsimp only [rho]
    positivity
  have hbase := eventually_diagonalGaussianChord_mesh_actualRelativeBandCalibration
    target hrho (show (0 : ℝ) < 1 by norm_num) hq
  filter_upwards [hbase] with t hdata
  rcases hdata with ⟨N, delta, eta, failureBudget, ht, hN, hdelta, hdelta_lt_one,
    hdelta_rank, heta, hfailureBudget, hfailureBudget_le, hthreshold, hbudget, hfailure⟩
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have htau : 0 ≤ initializationAllHiddenWeightRowEnergyThreshold t t failureBudget := by
    rw [hthreshold]
    exact Nat.cast_nonneg _
  have hdelta_bound := diagonalGaussianChord_mesh_delta_le_of_profile_budget target htpos hN
    heta htau hbudget
  have hdelta_q : delta ≤ q / 64 := by
    have hidentity : 9 * rho / (2 * C ^ 2) = q / 64 := by
      dsimp only [rho]
      field_simp [hC.ne']
      ring
    rw [hidentity] at hdelta_bound
    exact hdelta_bound
  exact ⟨N, delta, eta, failureBudget, ht, hN, hdelta, hdelta_lt_one, hdelta_rank,
    heta, hfailureBudget, hfailureBudget_le, hthreshold, by simpa only [C] using hbudget,
    hdelta_q, hfailure⟩

end RealTrigPolynomial

end

end MMNNTrain
