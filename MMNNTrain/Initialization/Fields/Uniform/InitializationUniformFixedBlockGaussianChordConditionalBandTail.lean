import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockGaussianChordConditionalLowTail

/-!
Two-sided fixed-block Chernoff control for the initialized Gaussian chord.

Conditional on the common uniform block, the hidden-coordinate chord energy
has independent Gaussian rows.  The existing negative- and positive-Laplace
products therefore give a literal chord band whose two endpoints are the
Gaussian-chord images of chosen energy thresholds.  This is not yet centered
at the deterministic population reference; controlling the common block is a
separate layer.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The conditional Gaussian chord leaves an energy-image band with probability
at most the sum of its exact lower- and upper-energy Chernoff charges. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_band_compl_measureReal_le
    (n r : ℕ) (hr : 0 < r) (x y lowerThreshold upperThreshold lowerC upperC : ℝ)
    (hlowerC : 0 ≤ lowerC) (hupperC : 0 ≤ upperC) (u : UniformFixedBlock n)
    (hupperCV : upperC * (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
      (Real.sin (u.1 j * x + u.2.1 j) -
        Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ) < 1) :
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
      (Set.Icc (uniformFixedBlockGaussianChordHighTailLevel r upperThreshold)
        (uniformFixedBlockGaussianChordHighTailLevel r lowerThreshold))ᶜ ≤
      Real.exp (-(upperC * upperThreshold / 2)) *
        ∏ _ : Fin r, (Real.sqrt (1 - upperC *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ +
      Real.exp (lowerC * lowerThreshold / 2) *
        ∏ _ : Fin r, (Real.sqrt (1 + lowerC *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ := by
  let low := uniformFixedBlockGaussianChordHighTailLevel r upperThreshold
  let high := uniformFixedBlockGaussianChordHighTailLevel r lowerThreshold
  have hcompl : (Set.Icc low high)ᶜ = Set.Iio low ∪ Set.Ioi high := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or]
    constructor
    · rintro (ht | ht)
      · exact Or.inl (lt_of_not_ge ht)
      · exact Or.inr (lt_of_not_ge ht)
    · rintro (ht | ht)
      · exact Or.inl (not_le_of_gt ht)
      · exact Or.inr (not_le_of_gt ht)
  rw [hcompl]
  calc
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
        (Set.Iio low ∪ Set.Ioi high) ≤
        (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real (Set.Iio low) +
          (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real (Set.Ioi high) :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-(upperC * upperThreshold / 2)) *
        ∏ _ : Fin r, (Real.sqrt (1 - upperC *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ +
        Real.exp (lowerC * lowerThreshold / 2) *
          ∏ _ : Fin r, (Real.sqrt (1 + lowerC *
            (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
              (Real.sin (u.1 j * x + u.2.1 j) -
                Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ := by
      gcongr
      · exact uniformFixedBlockGaussianChordConditionalKernel_lowTail_measureReal_le
          n r hr x y upperThreshold upperC hupperC u hupperCV
      · exact uniformFixedBlockGaussianChordConditionalKernel_highTail_measureReal_le_chernoff
          n r hr x y lowerThreshold lowerC hlowerC u

/-- At positive row variance, the standard relative-energy thresholds have
admissible Chernoff parameters for the conditional Gaussian-chord band. -/
theorem uniformFixedBlockGaussianChordConditionalKernel_relativeBand_compl_measureReal_le
    (n r : ℕ) (hr : 0 < r) (x y delta : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (u : UniformFixedBlock n)
    (hvariance : 0 < (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
      (Real.sin (u.1 j * x + u.2.1 j) -
        Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)) :
    (uniformFixedBlockGaussianChordConditionalKernel n r x y u).real
      (Set.Icc (uniformFixedBlockGaussianChordHighTailLevel r
        ((1 + delta) * (r : ℝ) * (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (Real.sin (u.1 j * x + u.2.1 j) -
            Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))
        (uniformFixedBlockGaussianChordHighTailLevel r
          ((1 - delta) * (r : ℝ) * (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ))))ᶜ ≤
      Real.exp (-((delta / ((1 + delta) *
        (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (Real.sin (u.1 j * x + u.2.1 j) -
            Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ))) *
        ((1 + delta) * (r : ℝ) * (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (Real.sin (u.1 j * x + u.2.1 j) -
            Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)) / 2)) *
        ∏ _ : Fin r, (Real.sqrt (1 - (delta / ((1 + delta) *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ))) *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ +
      Real.exp ((delta / ((1 - delta) *
        (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (Real.sin (u.1 j * x + u.2.1 j) -
            Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ))) *
        ((1 - delta) * (r : ℝ) * (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
          (Real.sin (u.1 j * x + u.2.1 j) -
            Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)) / 2) *
        ∏ _ : Fin r, (Real.sqrt (1 + (delta / ((1 - delta) *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ))) *
          (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
            (Real.sin (u.1 j * x + u.2.1 j) -
              Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)))⁻¹ := by
  let V := (Real.toNNReal ((trainableVariance n : ℝ) * ∑ j,
    (Real.sin (u.1 j * x + u.2.1 j) -
      Real.sin (u.1 j * y + u.2.1 j)) ^ 2) : ℝ)
  have hV : 0 < V := hvariance
  have hOneSub : 0 < 1 - delta := by linarith
  have hOneAdd : 0 < 1 + delta := by linarith
  have hLowerC : 0 ≤ delta / ((1 - delta) * V) := by
    exact div_nonneg hdelta (le_of_lt (mul_pos hOneSub hvariance))
  have hUpperC : 0 ≤ delta / ((1 + delta) * V) := by
    exact div_nonneg hdelta (le_of_lt (mul_pos hOneAdd hvariance))
  have hUpperCV : (delta / ((1 + delta) * V)) * V < 1 := by
    calc
      (delta / ((1 + delta) * V)) * V = delta / (1 + delta) := by
        field_simp [hOneAdd.ne', hV.ne']
      _ < 1 := (div_lt_one hOneAdd).mpr (by linarith)
  simpa only [V] using
    uniformFixedBlockGaussianChordConditionalKernel_band_compl_measureReal_le
      n r hr x y ((1 - delta) * (r : ℝ) * V) ((1 + delta) * (r : ℝ) * V)
        (delta / ((1 - delta) * V)) (delta / ((1 + delta) * V)) hLowerC hUpperC u hUpperCV

end

end MMNNTrain
