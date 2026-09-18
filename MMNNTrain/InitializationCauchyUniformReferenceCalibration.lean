import MMNNTrain.InitializationCauchyActualReferenceRawPLCalibration

/-!
Uniform deterministic preparation for the diagonal Cauchy calibration.

The diagonal relative-band tail can be made arbitrarily small once its two
tolerances are fixed.  The reference entries themselves have a width- and
rank-uniform envelope, and the raw determinant/PL scalars are monotone in the
determinant baseline.  These are the deterministic ingredients needed to
turn a future uniform lower bound for the target-reference determinant into
one tolerance chosen before the diagonal width.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- Every deterministic two-target reference entry is bounded by one half of
the squared representative envelope, uniformly in width and hidden rank. -/
theorem abs_targetBasisTestPopulationReference_apply_le_half_envelope_sq
    (target : RealTrigPolynomial) (n r : ℕ) (i j : Fin 2) :
    |initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
      (1 / 2 : ℝ) * target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let D : ℝ := (1 / 2 : ℝ) * C ^ 2
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  unfold initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ x, ∫ y,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
          target.centeredTargetL2BasisRepresentative i x *
            target.centeredTargetL2BasisRepresentative j y
          ∂normalizedIntervalMeasure ∂normalizedIntervalMeasure‖ ≤
        ∫ _x, D ∂normalizedIntervalMeasure := by
          apply norm_integral_le_of_norm_le (integrable_const_normalizedIntervalMeasure D)
          filter_upwards with x
          calc
            ‖∫ y,
                initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
                  target.centeredTargetL2BasisRepresentative i x *
                    target.centeredTargetL2BasisRepresentative j y
                ∂normalizedIntervalMeasure‖ ≤
                ∫ _y, D ∂normalizedIntervalMeasure := by
                  apply norm_integral_le_of_norm_le
                    (integrable_const_normalizedIntervalMeasure D)
                  filter_upwards with y
                  rw [Real.norm_eq_abs, abs_mul, abs_mul]
                  rw [abs_of_nonneg
                    (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_nonneg
                      n r x y)]
                  have hleft :
                      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
                        |target.centeredTargetL2BasisRepresentative i x| ≤ (1 / 2 : ℝ) * C := by
                    exact mul_le_mul
                      (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_le_half
                        n r x y)
                      (target.abs_centeredTargetL2BasisRepresentative_le_envelope i x)
                      (abs_nonneg _) (by norm_num)
                  calc
                    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y *
                        |target.centeredTargetL2BasisRepresentative i x| *
                          |target.centeredTargetL2BasisRepresentative j y| ≤
                        ((1 / 2 : ℝ) * C) * C := by
                          exact mul_le_mul hleft
                            (target.abs_centeredTargetL2BasisRepresentative_le_envelope j y)
                            (abs_nonneg _) (mul_nonneg (by norm_num) hC)
                    _ = D := by
                      dsimp only [D]
                      ring
            _ = D := by
              rw [integral_const]
              rw [show normalizedIntervalMeasure.real Set.univ = 1 by
                rw [Measure.real, normalizedIntervalMeasure_univ]
                norm_num]
              ring
    _ = D := by
      rw [integral_const]
      rw [show normalizedIntervalMeasure.real Set.univ = 1 by
        rw [Measure.real, normalizedIntervalMeasure_univ]
        norm_num]
      ring
    _ = (1 / 2 : ℝ) * target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 := by
      rfl

/-- Raising the supplied target-reference determinant baseline can only raise
the raw direct-Taylor determinant threshold. -/
theorem directTaylorActualReferenceDeterminantThreshold_mono_baseline
    (target : RealTrigPolynomial) (n r : ℕ) {d d' tolerance epsilon : ℝ}
    (hbaseline : d ≤ d') :
    target.directTaylorActualReferenceDeterminantThreshold n r d tolerance epsilon ≤
      target.directTaylorActualReferenceDeterminantThreshold n r d' tolerance epsilon := by
  unfold directTaylorActualReferenceDeterminantThreshold
  linarith

/-- At nonnegative Cauchy tolerance, raising the supplied target-reference
determinant baseline can only raise the raw initial PL coefficient. -/
theorem directTaylorActualReferenceRawPLCoefficient_mono_baseline
    (target : RealTrigPolynomial) (n r : ℕ) {d d' tolerance epsilon : ℝ}
    (htolerance : 0 ≤ tolerance) (hbaseline : d ≤ d') :
    target.directTaylorActualReferenceRawPLCoefficient n r d tolerance epsilon ≤
      target.directTaylorActualReferenceRawPLCoefficient n r d' tolerance epsilon := by
  let denominator := (1 + tolerance) ^ 2 * (1 + target.centeredTargetL2Energy) *
    max 1 target.centeredTargetL2Energy
  have hdenominator : 0 < denominator := by
    dsimp only [denominator]
    have henergy := target.centeredTargetL2Energy_nonneg
    have hsum : 0 < 1 + tolerance := by linarith
    positivity
  unfold directTaylorActualReferenceRawPLCoefficient
  apply sub_le_sub_right
  exact (div_le_div_iff_of_pos_right hdenominator).mpr
    (directTaylorActualReferenceDeterminantThreshold_mono_baseline target n r hbaseline)

/-- On any prescribed width--rank index set, a positive lower bound for the
reference determinant selects one positive Cauchy tolerance and one positive
split reference tolerance.  The index set makes the scalar argument reusable
for an eventual diagonal lower bound without duplicating its estimates. -/
theorem exists_pos_directTaylorActualReferenceRawPL_tailTolerances_of_det_lower_on
    (target : RealTrigPolynomial) (index : ℕ → ℕ → Prop) {d : ℝ} (hd : 0 < d) :
    ∃ tolerance epsilon rho : ℝ, 0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      ∀ n r : ℕ,
        index n r →
        d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target n r).det →
        0 < target.directTaylorActualReferenceDeterminantThreshold n r
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target n r).det / 2) tolerance (epsilon + rho) ∧
        0 < target.directTaylorActualReferenceRawPLCoefficient n r
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target n r).det / 2) tolerance (epsilon + rho) := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let H : ℝ := 1 + C ^ 2
  let B : ℝ := 1 + ∑ i : Fin 2, ‖target.centeredTargetL2Basis i‖
  let L : ℝ := B ^ 2
  let G : ℝ := 1 + H + L
  let P : ℝ := (1 + target.centeredTargetL2Energy) * max 1 target.centeredTargetL2Energy
  let D : ℝ := (9 / 4 : ℝ) * P
  let b : ℝ := d / 2
  let T : ℝ := 96 * G ^ 2 + 24 * D
  let q : ℝ := min (1 / 2 : ℝ) (b / T)
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hHone : 1 ≤ H := by
    dsimp only [H]
    nlinarith [sq_nonneg C]
  have hHnonneg : 0 ≤ H := zero_le_one.trans hHone
  have hBone : 1 ≤ B := by
    dsimp only [B]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hBnonneg : 0 ≤ B := zero_le_one.trans hBone
  have hLone : 1 ≤ L := by
    simpa only [L, one_pow] using
      ((sq_le_sq₀ (by norm_num) hBnonneg).mpr hBone)
  have hLnonneg : 0 ≤ L := zero_le_one.trans hLone
  have hGnonneg : 0 ≤ G := by
    dsimp only [G]
    linarith
  have hHleG : H ≤ G := by
    dsimp only [G]
    linarith
  have hLleG : L ≤ G := by
    dsimp only [G]
    linarith
  have henergy : 0 ≤ target.centeredTargetL2Energy := target.centeredTargetL2Energy_nonneg
  have hPpos : 0 < P := by
    dsimp only [P]
    have hmax : 0 < max 1 target.centeredTargetL2Energy :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hDpos : 0 < D := by
    dsimp only [D]
    exact mul_pos (by norm_num) hPpos
  have hbpos : 0 < b := by
    dsimp only [b]
    positivity
  have hTpos : 0 < T := by
    dsimp only [T]
    nlinarith [sq_nonneg G, hDpos]
  have hqpos : 0 < q := by
    dsimp only [q]
    exact lt_min (by norm_num) (div_pos hbpos hTpos)
  have hqnonneg : 0 ≤ q := hqpos.le
  have hqhalf : q ≤ 1 / 2 := by
    dsimp only [q]
    exact min_le_left _ _
  have hqone : q ≤ 1 := by linarith
  have hqT : q * T ≤ b := by
    have hqdiv : q ≤ b / T := by
      dsimp only [q]
      exact min_le_right _ _
    calc
      q * T ≤ (b / T) * T := mul_le_mul_of_nonneg_right hqdiv hTpos.le
      _ = b := by field_simp [hTpos.ne']
  have hnorm_le_B (i : Fin 2) : ‖target.centeredTargetL2Basis i‖ ≤ B := by
    have hsum : ‖target.centeredTargetL2Basis i‖ ≤
        ∑ j : Fin 2, ‖target.centeredTargetL2Basis j‖ := by
      exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    dsimp only [B]
    linarith
  have hnorm_prod_le_L (i j : Fin 2) :
      ‖target.centeredTargetL2Basis i‖ * ‖target.centeredTargetL2Basis j‖ ≤ L := by
    calc
      ‖target.centeredTargetL2Basis i‖ * ‖target.centeredTargetL2Basis j‖ ≤
          B * ‖target.centeredTargetL2Basis j‖ := by
            exact mul_le_mul_of_nonneg_right (hnorm_le_B i) (norm_nonneg _)
      _ ≤ B * B := by
        exact mul_le_mul_of_nonneg_left (hnorm_le_B j) hBnonneg
      _ = L := by
        dsimp only [L]
        ring
  have hreference_entry_bound (n r : ℕ) (i j : Fin 2) :
      |initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤ H := by
    calc
      |initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| ≤
          (1 / 2 : ℝ) * target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 :=
        abs_targetBasisTestPopulationReference_apply_le_half_envelope_sq target n r i j
      _ = (1 / 2 : ℝ) * C ^ 2 := by rfl
      _ ≤ H := by
        dsimp only [H]
        nlinarith [sq_nonneg C]
  have hq_sq : q ^ 2 ≤ q := by
    have hfactor : 0 ≤ q * (1 - q) :=
      mul_nonneg hqnonneg (sub_nonneg.mpr hqone)
    nlinarith
  have hthree_q : 0 ≤ 3 * q := by positivity
  have hscale : 2 * q + q ^ 2 ≤ 3 * q := by linarith
  have hqL : q ≤ q * L := by
    have hfactor : 0 ≤ q * (L - 1) :=
      mul_nonneg hqnonneg (sub_nonneg.mpr hLone)
    nlinarith
  have hentry_error (i j : Fin 2) :
      target.directTaylorActualCovarianceEntryError q q i j ≤ 4 * q * L := by
    unfold directTaylorActualCovarianceEntryError
    calc
      q + (2 * q + q ^ 2) * ‖target.centeredTargetL2Basis i‖ *
          ‖target.centeredTargetL2Basis j‖ ≤
          q + (3 * q) * ‖target.centeredTargetL2Basis i‖ *
            ‖target.centeredTargetL2Basis j‖ := by
              gcongr
      _ ≤ q + (3 * q) * L := by
        calc
          q + (3 * q) * ‖target.centeredTargetL2Basis i‖ *
              ‖target.centeredTargetL2Basis j‖ =
          q + (3 * q) *
                (‖target.centeredTargetL2Basis i‖ * ‖target.centeredTargetL2Basis j‖) := by
                  ring
          _ ≤ q + (3 * q) * L := by
            have hmul : (3 * q) *
                (‖target.centeredTargetL2Basis i‖ * ‖target.centeredTargetL2Basis j‖) ≤
                (3 * q) * L :=
              mul_le_mul_of_nonneg_left (hnorm_prod_le_L i j) hthree_q
            linarith only [hmul]
      _ ≤ 4 * q * L := by nlinarith
  have hentry_error_nonneg (i j : Fin 2) :
      0 ≤ target.directTaylorActualCovarianceEntryError q q i j := by
    unfold directTaylorActualCovarianceEntryError
    positivity
  have hlinear_term (n r : ℕ) (i j a b' : Fin 2) :
      |initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| *
          target.directTaylorActualCovarianceEntryError q q a b' ≤ 4 * H * q * L := by
    calc
      |initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r i j| *
          target.directTaylorActualCovarianceEntryError q q a b' ≤
          H * target.directTaylorActualCovarianceEntryError q q a b' :=
            mul_le_mul_of_nonneg_right (hreference_entry_bound n r i j)
              (hentry_error_nonneg a b')
      _ ≤ H * (4 * q * L) :=
        mul_le_mul_of_nonneg_left (hentry_error a b') hHnonneg
      _ = 4 * H * q * L := by ring
  have hquadratic_term (i j a b' : Fin 2) :
      target.directTaylorActualCovarianceEntryError q q i j *
          target.directTaylorActualCovarianceEntryError q q a b' ≤ 16 * q ^ 2 * L ^ 2 := by
    calc
      target.directTaylorActualCovarianceEntryError q q i j *
          target.directTaylorActualCovarianceEntryError q q a b' ≤
          (4 * q * L) * target.directTaylorActualCovarianceEntryError q q a b' :=
            mul_le_mul_of_nonneg_right (hentry_error i j) (hentry_error_nonneg a b')
      _ ≤ (4 * q * L) * (4 * q * L) :=
        mul_le_mul_of_nonneg_left (hentry_error a b') (by positivity)
      _ = 16 * q ^ 2 * L ^ 2 := by ring
  have hHL : H * L ≤ G ^ 2 := by
    calc
      H * L ≤ G * L := mul_le_mul_of_nonneg_right hHleG hLnonneg
      _ ≤ G * G := mul_le_mul_of_nonneg_left hLleG hGnonneg
      _ = G ^ 2 := by ring
  have hLsq : L ^ 2 ≤ G ^ 2 :=
    (sq_le_sq₀ hLnonneg hGnonneg).mpr hLleG
  have hlinear_main : 16 * H * q * L ≤ 16 * q * G ^ 2 := by
    have hqHL : q * (H * L) ≤ q * (G ^ 2) :=
      mul_le_mul_of_nonneg_left hHL hqnonneg
    nlinarith
  have hquadratic_main : 32 * q ^ 2 * L ^ 2 ≤ 32 * q * G ^ 2 := by
    have hq_sq_L : q ^ 2 * L ^ 2 ≤ q * L ^ 2 :=
      mul_le_mul_of_nonneg_right hq_sq (sq_nonneg L)
    have hq_L_G : q * L ^ 2 ≤ q * G ^ 2 :=
      mul_le_mul_of_nonneg_left hLsq hqnonneg
    nlinarith
  have hloss (n r : ℕ) :
      target.directTaylorActualReferenceDeterminantLoss n r q q ≤ 48 * q * G ^ 2 := by
    unfold directTaylorActualReferenceDeterminantLoss
    nlinarith only [hlinear_term n r 0 0 1 1, hlinear_term n r 1 1 0 0,
      hlinear_term n r 0 1 1 0, hlinear_term n r 1 0 0 1,
      hquadratic_term 0 0 1 1, hquadratic_term 0 1 1 0,
      hlinear_main, hquadratic_main]
  have hT_G : 96 * G ^ 2 ≤ T := by
    dsimp only [T]
    nlinarith only [hDpos]
  have hq_G : 96 * q * G ^ 2 ≤ b := by
    have hqT_G : q * (96 * G ^ 2) ≤ q * T :=
      mul_le_mul_of_nonneg_left hT_G hqnonneg
    calc
      96 * q * G ^ 2 = q * (96 * G ^ 2) := by ring
      _ ≤ q * T := hqT_G
      _ ≤ b := hqT
  have hloss_half (n r : ℕ) :
      target.directTaylorActualReferenceDeterminantLoss n r q q ≤ b / 2 := by
    nlinarith only [hloss n r, hq_G]
  have hq_poly : (1 + q) ^ 2 ≤ 9 / 4 := by
    have hfactor : (q - 1 / 2) * (q + 5 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    nlinarith only [hfactor]
  have hPnonneg : 0 ≤ P := hPpos.le
  have hdenominator_bound : (1 + q) ^ 2 * P ≤ D := by
    calc
      (1 + q) ^ 2 * P ≤ (9 / 4 : ℝ) * P :=
        mul_le_mul_of_nonneg_right hq_poly hPnonneg
      _ = D := by rfl
  have hbudget_bound :
      (2 * q + q ^ 2) * ((1 + q) ^ 2 * P) ≤ 3 * q * D := by
    calc
      (2 * q + q ^ 2) * ((1 + q) ^ 2 * P) ≤
          (3 * q) * ((1 + q) ^ 2 * P) :=
            mul_le_mul_of_nonneg_right hscale (by positivity)
      _ ≤ (3 * q) * D := mul_le_mul_of_nonneg_left hdenominator_bound hthree_q
      _ = 3 * q * D := by ring
  have hT_D : 24 * D ≤ T := by
    dsimp only [T]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg G))
  have hq_D : 24 * q * D ≤ b := by
    have hqT_D : q * (24 * D) ≤ q * T :=
      mul_le_mul_of_nonneg_left hT_D hqnonneg
    calc
      24 * q * D = q * (24 * D) := by ring
      _ ≤ q * T := hqT_D
      _ ≤ b := hqT
  have hbudget_small :
      (2 * q + q ^ 2) * ((1 + q) ^ 2 * P) ≤ b / 8 := by
    nlinarith only [hbudget_bound, hq_D]
  have hsplit : q / 2 + q / 2 = q := by ring
  refine ⟨q, q / 2, q / 2, hqpos, div_pos hqpos (by norm_num),
    div_pos hqpos (by norm_num), ?_⟩
  intro n r _ hreference
  have hbaseline : b ≤
      (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference target n r).det / 2 := by
    dsimp only [b]
    linarith only [hreference]
  have hthreshold_b :
      0 < target.directTaylorActualReferenceDeterminantThreshold n r b q q := by
    rw [target.directTaylorActualReferenceDeterminantThreshold_eq_sub_loss]
    nlinarith only [hloss_half n r, hbpos]
  have hbudget_strict :
      (2 * q + q ^ 2) *
          ((1 + q) ^ 2 * (1 + target.centeredTargetL2Energy) *
            max 1 target.centeredTargetL2Energy) <
        target.directTaylorActualReferenceDeterminantThreshold n r b q q := by
    rw [show (2 * q + q ^ 2) *
        ((1 + q) ^ 2 * (1 + target.centeredTargetL2Energy) *
          max 1 target.centeredTargetL2Energy) =
        (2 * q + q ^ 2) * ((1 + q) ^ 2 * P) by
          dsimp only [P]
          ring]
    rw [target.directTaylorActualReferenceDeterminantThreshold_eq_sub_loss]
    nlinarith only [hbudget_small, hloss_half n r, hbpos]
  have hcoefficient_b :
      0 < target.directTaylorActualReferenceRawPLCoefficient n r b q q := by
    exact target.directTaylorActualReferenceRawPLCoefficient_pos_of_budget n r b q q hqnonneg
      hbudget_strict
  constructor
  · simpa only [hsplit] using hthreshold_b.trans_le
      (directTaylorActualReferenceDeterminantThreshold_mono_baseline target n r hbaseline)
  · simpa only [hsplit] using hcoefficient_b.trans_le
      (directTaylorActualReferenceRawPLCoefficient_mono_baseline target n r hqnonneg hbaseline)

/-- A positive determinant lower bound that is uniform in width and rank
selects one positive Cauchy tolerance and one positive split reference
tolerance.  The result is deliberately conditional on the uniform lower
bound: proving that analytic lower bound is the remaining substantive task. -/
theorem exists_pos_uniform_directTaylorActualReferenceRawPL_tailTolerances_of_det_lower
    (target : RealTrigPolynomial) {d : ℝ} (hd : 0 < d) :
    ∃ tolerance epsilon rho : ℝ, 0 < tolerance ∧ 0 < epsilon ∧ 0 < rho ∧
      ∀ n r : ℕ,
        d ≤ (initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
          target n r).det →
        0 < target.directTaylorActualReferenceDeterminantThreshold n r
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target n r).det / 2) tolerance (epsilon + rho) ∧
        0 < target.directTaylorActualReferenceRawPLCoefficient n r
          ((initializationOuterFeatureMatrixFiberTargetBasisTestPopulationReference
            target n r).det / 2) tolerance (epsilon + rho) := by
  obtain ⟨tolerance, epsilon, rho, htolerance, hepsilon, hrho, hpositive⟩ :=
    target.exists_pos_directTaylorActualReferenceRawPL_tailTolerances_of_det_lower_on
      (fun _ _ ↦ True) hd
  refine ⟨tolerance, epsilon, rho, htolerance, hepsilon, hrho, ?_⟩
  intro n r hdet
  exact hpositive n r True.intro hdet

end RealTrigPolynomial

end

end MMNNTrain
