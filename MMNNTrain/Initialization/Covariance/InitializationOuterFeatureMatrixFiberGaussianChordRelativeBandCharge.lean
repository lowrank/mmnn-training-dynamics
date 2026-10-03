import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandZeroVariance

/-!
Variance cancellation in the positive-fiber relative Gaussian-chord charge.

The Chernoff parameters scale as the reciprocal conditional row variance.
After multiplication by their relative thresholds, the exact charge depends
only on rank and the relative error.
-/

namespace MMNNTrain

open Filter Topology MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The variance-free two-sided relative-band Chernoff charge. -/
def uniformFixedBlockGaussianChordRelativeBandUniversalCharge
    (r : ℕ) (delta : ℝ) : ℝ :=
  Real.exp (-(delta * (r : ℝ) / 2)) *
      ∏ _ : Fin r, (Real.sqrt (1 / (1 + delta)))⁻¹ +
    Real.exp (delta * (r : ℝ) / 2) *
      ∏ _ : Fin r, (Real.sqrt (1 / (1 - delta)))⁻¹

/-- On a positive-variance fiber, the displayed relative-band charge is the
variance-free rank-and-error expression. -/
theorem uniformFixedBlockGaussianChordRelativeBandCharge_eq_universal
    {n r : ℕ} (x y delta : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (u : UniformFixedBlock n)
    (hvariance : 0 < uniformFixedBlockGaussianChordRowVariance n x y u) :
    uniformFixedBlockGaussianChordRelativeBandCharge n r x y delta u =
      uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta := by
  let V : ℝ := uniformFixedBlockGaussianChordRowVariance n x y u
  have hV : V ≠ 0 := ne_of_gt (by simpa only [V] using hvariance)
  have hplus : 1 + delta ≠ 0 := by linarith
  have hminus : 1 - delta ≠ 0 := by linarith
  have hmulPlus : (delta / ((1 + delta) * V)) * ((1 + delta) * (r : ℝ) * V) =
      delta * (r : ℝ) := by
    field_simp [hplus, hV]
  have hmulMinus : (delta / ((1 - delta) * V)) * ((1 - delta) * (r : ℝ) * V) =
      delta * (r : ℝ) := by
    field_simp [hminus, hV]
  have hbasePlus : 1 - (delta / ((1 + delta) * V)) * V = 1 / (1 + delta) := by
    field_simp [hplus, hV]
    ring
  have hbaseMinus : 1 + (delta / ((1 - delta) * V)) * V = 1 / (1 - delta) := by
    field_simp [hminus, hV]
    ring
  change Real.exp (-((delta / ((1 + delta) * V)) *
    ((1 + delta) * (r : ℝ) * V) / 2)) *
      ∏ _ : Fin r, (Real.sqrt (1 - (delta / ((1 + delta) * V)) * V))⁻¹ +
    Real.exp ((delta / ((1 - delta) * V)) *
      ((1 - delta) * (r : ℝ) * V) / 2) *
      ∏ _ : Fin r, (Real.sqrt (1 + (delta / ((1 - delta) * V)) * V))⁻¹ =
      uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta
  rw [hmulPlus, hmulMinus, hbasePlus, hbaseMinus]
  rfl

/-- The variance-free relative-band Chernoff charge is nonnegative. -/
theorem uniformFixedBlockGaussianChordRelativeBandUniversalCharge_nonneg
    (r : ℕ) (delta : ℝ) :
    0 ≤ uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta := by
  unfold uniformFixedBlockGaussianChordRelativeBandUniversalCharge
  apply add_nonneg <;> apply mul_nonneg
  all_goals first | exact (Real.exp_pos _).le |
    exact Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- At every fixed relative tolerance in `(0, 1)`, the variance-free
relative-band Chernoff charge vanishes as the hidden rank tends to infinity. -/
theorem tendsto_uniformFixedBlockGaussianChordRelativeBandUniversalCharge_zero
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    Tendsto (fun r : ℕ ↦ uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta)
      atTop (𝓝 0) := by
  let plus : ℝ := Real.exp (-delta / 2) * Real.sqrt (1 + delta)
  let minus : ℝ := Real.exp (delta / 2) * Real.sqrt (1 - delta)
  have hplus_nonneg : 0 ≤ plus := by positivity
  have hminus_nonneg : 0 ≤ minus := by positivity
  have hsqrt_plus : Real.sqrt (1 + delta) < Real.exp (delta / 2) := by
    rw [Real.exp_half]
    exact Real.sqrt_lt_sqrt (by linarith) (by
      simpa [add_comm] using Real.add_one_lt_exp (ne_of_gt hdelta))
  have hsqrt_minus : Real.sqrt (1 - delta) < Real.exp (-delta / 2) := by
    rw [Real.exp_half]
    apply Real.sqrt_lt_sqrt (by linarith)
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hdelta))
    nlinarith
  have hplus_lt_one : plus < 1 := by
    calc
      plus < Real.exp (-delta / 2) * Real.exp (delta / 2) := by
        dsimp only [plus]
        gcongr
      _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have hminus_lt_one : minus < 1 := by
    calc
      minus < Real.exp (delta / 2) * Real.exp (-delta / 2) := by
        dsimp only [minus]
        gcongr
      _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have hformula : ∀ r : ℕ,
      uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta = plus ^ r + minus ^ r := by
    intro r
    unfold uniformFixedBlockGaussianChordRelativeBandUniversalCharge
    dsimp only [plus, minus]
    rw [show -(delta * (r : ℝ) / 2) = (r : ℝ) * (-delta / 2) by ring]
    rw [Real.exp_nat_mul]
    rw [show delta * (r : ℝ) / 2 = (r : ℝ) * (delta / 2) by ring]
    rw [Real.exp_nat_mul]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show 1 / (1 + delta) = (1 + delta)⁻¹ by field_simp]
    rw [show 1 / (1 - delta) = (1 - delta)⁻¹ by field_simp]
    simp only [Real.sqrt_inv, inv_inv]
    rw [mul_pow, mul_pow]
  rw [tendsto_congr hformula]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hplus_nonneg hplus_lt_one).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hminus_nonneg hminus_lt_one)

/-- At fixed positive relative tolerance, the variance-free rank charge is
bounded by a positive exponential rate. -/
theorem exists_pos_uniformFixedBlockGaussianChordRelativeBandUniversalCharge_exp_bound
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ,
      uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta ≤
        2 * Real.exp (-(c * (r : ℝ))) := by
  let plus : ℝ := Real.exp (-delta / 2) * Real.sqrt (1 + delta)
  let minus : ℝ := Real.exp (delta / 2) * Real.sqrt (1 - delta)
  have hplus_pos : 0 < plus := by
    dsimp only [plus]
    positivity
  have hminus_pos : 0 < minus := by
    dsimp only [minus]
    positivity
  have hsqrt_plus : Real.sqrt (1 + delta) < Real.exp (delta / 2) := by
    rw [Real.exp_half]
    exact Real.sqrt_lt_sqrt (by linarith) (by
      simpa [add_comm] using Real.add_one_lt_exp (ne_of_gt hdelta))
  have hsqrt_minus : Real.sqrt (1 - delta) < Real.exp (-delta / 2) := by
    rw [Real.exp_half]
    apply Real.sqrt_lt_sqrt (by linarith)
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hdelta))
    nlinarith
  have hplus_lt_one : plus < 1 := by
    calc
      plus < Real.exp (-delta / 2) * Real.exp (delta / 2) := by
        dsimp only [plus]
        gcongr
      _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have hminus_lt_one : minus < 1 := by
    calc
      minus < Real.exp (delta / 2) * Real.exp (-delta / 2) := by
        dsimp only [minus]
        gcongr
      _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have hformula : ∀ r : ℕ,
      uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta = plus ^ r + minus ^ r := by
    intro r
    unfold uniformFixedBlockGaussianChordRelativeBandUniversalCharge
    dsimp only [plus, minus]
    rw [show -(delta * (r : ℝ) / 2) = (r : ℝ) * (-delta / 2) by ring]
    rw [Real.exp_nat_mul]
    rw [show delta * (r : ℝ) / 2 = (r : ℝ) * (delta / 2) by ring]
    rw [Real.exp_nat_mul]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show 1 / (1 + delta) = (1 + delta)⁻¹ by field_simp]
    rw [show 1 / (1 - delta) = (1 - delta)⁻¹ by field_simp]
    simp only [Real.sqrt_inv, inv_inv]
    rw [mul_pow, mul_pow]
  let c : ℝ := min (-Real.log plus) (-Real.log minus)
  have hc : 0 < c := by
    dsimp only [c]
    exact lt_min (neg_pos.mpr (Real.log_neg hplus_pos hplus_lt_one))
      (neg_pos.mpr (Real.log_neg hminus_pos hminus_lt_one))
  refine ⟨c, hc, ?_⟩
  intro r
  rw [hformula]
  have hplusRate : plus ^ r ≤ Real.exp (-(c * (r : ℝ))) := by
    rw [← Real.exp_log hplus_pos, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hrate : c ≤ -Real.log plus := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg r)
    nlinarith
  have hminusRate : minus ^ r ≤ Real.exp (-(c * (r : ℝ))) := by
    rw [← Real.exp_log hminus_pos, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hrate : c ≤ -Real.log minus := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg r)
    nlinarith
  calc
    plus ^ r + minus ^ r ≤ Real.exp (-(c * (r : ℝ))) + Real.exp (-(c * (r : ℝ))) :=
      add_le_add hplusRate hminusRate
    _ = 2 * Real.exp (-(c * (r : ℝ))) := by ring

/-- A sufficiently large hidden rank both meets the relative-band admissibility
threshold and makes its variance-free Chernoff charge arbitrarily small. -/
theorem exists_uniformFixedBlockGaussianChordRelativeBand_rank_calibration
    {delta epsilon : ℝ} (hdelta : 0 < delta) (hdelta_lt_one : delta < 1)
    (hepsilon : 0 < epsilon) :
    ∃ r : ℕ, 0 < r ∧ 2 / (9 * (r : ℝ) + 2) ≤ delta ∧
      uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta < epsilon := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 / (9 * delta) ≤ (M : ℝ) := exists_nat_ge _
  have hrank : ∀ r : ℕ, M ≤ r → 2 / (9 * (r : ℝ) + 2) ≤ delta := by
    intro r hr
    have hden : 0 < 9 * (r : ℝ) + 2 := by positivity
    apply (div_le_iff₀ hden).mpr
    have hmul := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 9 * delta)
    have hdelta_ne : delta ≠ 0 := ne_of_gt hdelta
    field_simp [hdelta_ne] at hmul
    have hMr : (M : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hscale : 9 * delta * (M : ℝ) ≤ 9 * delta * (r : ℝ) := by
      gcongr
    nlinarith
  have hlim := tendsto_uniformFixedBlockGaussianChordRelativeBandUniversalCharge_zero
    delta hdelta hdelta_lt_one
  have hsmall : ∀ᶠ r : ℕ in atTop,
      uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta < epsilon :=
    hlim.eventually (eventually_lt_nhds hepsilon)
  obtain ⟨r, hr, hsmall⟩ := ((eventually_ge_atTop (max M 1)).and hsmall).exists
  refine ⟨r, lt_of_lt_of_le (by simp) (le_max_right _ _ |>.trans hr), ?_, hsmall⟩
  exact hrank r ((le_max_left _ _).trans hr)

/-- After the positive and zero fibers are joined, only the relative-band
radius remains an environment-dependent hypothesis. -/
theorem initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_radiusTail_on_or_zero
    {n r : ℕ} (hr : 0 < r) (x y delta epsilon : ℝ) (hdelta : 0 ≤ delta)
    (hdelta_lt_one : delta < 1) (hepsilon : 0 ≤ epsilon)
    (A : Set (UniformFixedBlock n)) (hA : MeasurableSet A)
    (hvariance : ∀ u ∈ A, 0 < uniformFixedBlockGaussianChordRowVariance n x y u)
    (hradius : ∀ u ∈ A,
      uniformFixedBlockGaussianChordRelativeBandRadius n r x y delta u ≤ epsilon) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      {z | epsilon < |outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
          uniformFixedBlockGaussianChordConditionalMean n r x y
            (initializationUniformFixedBlock n r z)|} ≤
      ((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationUniformFixedBlock n r)).real
        (A ∪ {u | uniformFixedBlockGaussianChordRowVariance n x y u = 0})ᶜ +
          uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta := by
  apply initialization_outerFeatureMatrixFiberGaussianChord_relativeBand_absTail_on_or_zero
    hr x y delta epsilon (uniformFixedBlockGaussianChordRelativeBandUniversalCharge r delta)
    hdelta hdelta_lt_one hepsilon
    (uniformFixedBlockGaussianChordRelativeBandUniversalCharge_nonneg r delta) A hA hvariance
    hradius
  intro u hu
  rw [uniformFixedBlockGaussianChordRelativeBandCharge_eq_universal x y delta hdelta
    hdelta_lt_one u (hvariance u hu)]

end

end MMNNTrain
