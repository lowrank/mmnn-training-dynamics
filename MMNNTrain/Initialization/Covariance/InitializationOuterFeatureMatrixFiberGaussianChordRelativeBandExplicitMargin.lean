import
  MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordRelativeBandHiddenEnergyMeshChoice
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFivePopulationReferenceMargin

/-!
An explicit determinant-to-entry-radius calibration for the relative-band
five-Gram tail.  It bypasses the qualitative determinant-continuity radius.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The quadratic margin supplied by a lower determinant bound for the
five-mode population reference. -/
def relativeBandReferenceQuadraticMargin (n : ℕ) (d : ℝ) : ℝ :=
  d / (5 * (n : ℝ)) ^ 4

/-- An entrywise perturbation of this size loses at most one half of the
reference quadratic margin in dimension five. -/
def relativeBandReferenceEntryRadius (n : ℕ) (d : ℝ) : ℝ :=
  relativeBandReferenceQuadraticMargin n d / 10

theorem relativeBandReferenceEntryRadius_nonneg {n : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ relativeBandReferenceEntryRadius n d := by
  unfold relativeBandReferenceEntryRadius relativeBandReferenceQuadraticMargin
  positivity

/-- Entrywise closeness at the explicit radius transfers the reference
determinant margin to the conditional five-mode population matrix. -/
theorem initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent_subset_quadraticMargin
    {n r : ℕ} (hn : n ≠ 0) {d : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤ (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det) :
    initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
        (n := n) (r := r) (initializationOuterFeatureMatrixFiberFivePopulationReference n r)
        (fun _ _ ↦ relativeBandReferenceEntryRadius n d) ⊆
      initializationOuterFeatureMatrixFiberFiveMeanQuadraticMarginEvent
        (n := n) (r := r) (relativeBandReferenceQuadraticMargin n d / 2) := by
  intro z hz x
  have hreference : ∀ x : Fin 5 → ℝ,
      relativeBandReferenceQuadraticMargin n d * dotProduct x x ≤
        dotProduct x (Matrix.mulVec
          (initializationOuterFeatureMatrixFiberFivePopulationReference n r) x) := by
    intro x
    simpa only [relativeBandReferenceQuadraticMargin] using
      quadratic_lower_initializationOuterFeatureMatrixFiberFivePopulationReference_of_det_lower
        hn hdet x
  have hentry : ∀ i j : Fin 5,
      |initializationOuterFeatureMatrixFiberFiveMeanMatrix z i j -
          initializationOuterFeatureMatrixFiberFivePopulationReference n r i j| ≤
        relativeBandReferenceEntryRadius n d := by
    intro i j
    exact le_of_lt (hz i j)
  have hmargin := Matrix.quadratic_lower_finFive_of_entrywise_abs_sub_le
    (initializationOuterFeatureMatrixFiberFivePopulationReference n r)
    (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) hreference
    (relativeBandReferenceEntryRadius_nonneg hd) hentry x
  have hmargin_eq : relativeBandReferenceQuadraticMargin n d -
      5 * relativeBandReferenceEntryRadius n d =
        relativeBandReferenceQuadraticMargin n d / 2 := by
    unfold relativeBandReferenceEntryRadius
    ring
  simpa only [hmargin_eq] using hmargin

/-- The relative-band compactified tail bounds the initialized five-Gram
margin with a determinant-derived explicit entrywise radius. -/
theorem relativeBandReferenceTail_fiveGramMargin_measureReal_le_explicitMargin
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (delta eta tau : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    {d epsilon : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤ (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det)
    (hbudget : ∀ _ _ : Fin 5, (n : ℝ) * 4 *
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta +
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess n r N tau) <
        relativeBandReferenceEntryRadius n d)
    (hepsilon : 0 ≤ epsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (finiteFiveGramQuadraticMarginBadEvent
        (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
        (relativeBandReferenceQuadraticMargin n d / 2) epsilon) ≤
      50 * Real.exp (-epsilon ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
        (((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta + 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
  let rho : Matrix (Fin 5) (Fin 5) ℝ := fun _ _ ↦ relativeBandReferenceEntryRadius n d
  let E := initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent
    (n := n) (r := r) (initializationOuterFeatureMatrixFiberFivePopulationReference n r) rho
  have hlower : ∀ z ∈ E, ∀ x,
      (relativeBandReferenceQuadraticMargin n d / 2) * dotProduct x x ≤
        dotProduct x (Matrix.mulVec (initializationOuterFeatureMatrixFiberFiveMeanMatrix z) x) := by
    intro z hz x
    apply
      initializationOuterFeatureMatrixFiberFiveMeanReferenceEntrywiseEvent_subset_quadraticMargin
        hn hd hdet hz
  have hmargin :=
    initializationOuterFeatureMatrixFiniteFiveQuadraticMarginBadEvent_measureReal_le_add
      hn E hlower hepsilon
  have htail : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real Eᶜ ≤
      ((N + 1 : ℕ) : ℝ) ^ 2 *
          initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
            n r delta eta + 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
    exact relativeBandReferenceTail_fiveMeanEvent_compl_measureReal_le_of_profileRadiusEnvelope
      k hn hr hN delta eta tau hdelta hdelta_lt_one hdelta_rank heta htau rho
        (by simpa only [rho] using hbudget)
  exact hmargin.trans (add_le_add_right htail _)

/-- The all-hidden-row energy calibration selects the mesh and budget for the
explicit determinant-derived radius, leaving only a scalar profile slack. -/
theorem exists_relativeBandReferenceTail_fiveGramMargin_explicitMargin
    {n r : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r)
    (delta eta : ℝ) (hdelta : 0 ≤ delta) (hdelta_lt_one : delta < 1)
    (hdelta_rank : 2 / (9 * (r : ℝ) + 2) ≤ delta) (heta : 0 ≤ eta)
    {d epsilon : ℝ} (hd : 0 ≤ d)
    (hdet : d ≤ (initializationOuterFeatureMatrixFiberFivePopulationReference n r).det)
    (hslack : ∀ _ _ : Fin 5, (n : ℝ) * 4 *
      initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta <
        relativeBandReferenceEntryRadius n d)
    (hepsilon : 0 ≤ epsilon) :
    ∃ N : ℕ, ∃ failureBudget : ℝ, 0 < N ∧ 0 < failureBudget ∧
      failureBudget ≤ 4 * (n : ℝ) * (r : ℝ) ∧
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (finiteFiveGramQuadraticMarginBadEvent
          (initializationOuterFeatureMatrixFiberFiveNormalizedRowGramMatrix (n := n) (r := r))
          (relativeBandReferenceQuadraticMargin n d / 2) epsilon) ≤
        50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n r delta eta + failureBudget / 2) := by
  let rho : Matrix (Fin 5) (Fin 5) ℝ := fun _ _ ↦ relativeBandReferenceEntryRadius n d
  obtain ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, hbudget⟩ :=
    exists_relativeBandReferenceTail_hiddenEnergyCalibrated_meshBudget hn hr
      (initializationOuterFeatureMatrixFiberGaussianChordRelativeBandProfileMeshDeviation
        n delta eta)
      rho (by simpa only [rho] using hslack)
  refine ⟨N, failureBudget, hN, hfailureBudget, hfailureBudget_le, ?_⟩
  have htail := relativeBandReferenceTail_fiveGramMargin_measureReal_le_explicitMargin
    k hn hr hN delta eta (initializationAllHiddenWeightRowEnergyThreshold n r failureBudget)
    hdelta hdelta_lt_one hdelta_rank heta
    (initializationAllHiddenWeight_rowEnergyThreshold_nonneg n r hn (Nat.ne_of_gt hr)
      hfailureBudget hfailureBudget_le)
    hd hdet (by simpa only [rho] using hbudget) hepsilon
  calc
    _ ≤ 50 * Real.exp (-epsilon ^ 2 /
          (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance (-1) 1)) +
          (((N + 1 : ℕ) : ℝ) ^ 2 *
            initializationOuterFeatureMatrixFiberGaussianChordRelativeBandReferenceTailRankCharge
              n r delta eta + 2 * (r : ℝ) * (n : ℝ) * Real.exp
                (-(3 * initializationAllHiddenWeightRowEnergyThreshold n r failureBudget / 2))) :=
        htail
    _ = _ := by
      rw [initializationAllHiddenWeight_rowEnergyTail_charge_eq_half_failureBudget
        n r hn (Nat.ne_of_gt hr) hfailureBudget]

end

end MMNNTrain
