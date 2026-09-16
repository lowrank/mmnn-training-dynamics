import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandZeroVariance

/-!
Variance cancellation in the positive-fiber relative Gaussian-chord charge.

The Chernoff parameters scale as the reciprocal conditional row variance.
After multiplication by their relative thresholds, the exact charge depends
only on rank and the relative error.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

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
