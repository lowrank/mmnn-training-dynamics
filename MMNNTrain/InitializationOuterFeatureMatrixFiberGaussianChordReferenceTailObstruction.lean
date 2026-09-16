import MMNNTrain.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTail

/-!
The unavoidable coarseness of the current reference-tail high-charge.

The fixed-pair reference-tail route bounds an upper chord event by its mean
after the energy level is inverted.  When the deviation is required to lie
strictly below the positive reference, that particular high-charge is already
larger than one half.  Thus choosing mesh parameters alone cannot make the
displayed finite-grid union budget subunit; a sharper conditional fluctuation
estimate is required.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The high-tail component used in the current reference-centered fixed-pair
charge is strictly larger than one half whenever the allowed deviation lies
below the positive reference. -/
theorem initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTail_highCharge_gt_half
    {n r : ℕ} (k : Fin n) (hr : 0 < r) (x y profileEpsilon deviation : ℝ)
    (hprofileEpsilon : 0 ≤ profileEpsilon) (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : deviation <
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y) :
    1 / 2 <
      2 * Real.exp ((outerWeightVariance r : ℝ) *
        initializationOuterFeatureMatrixFiberGaussianChordEnergyThresholdOfLevel r
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y +
            deviation) / 2) *
        (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y +
          initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y
            profileEpsilon) := by
  let R := initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y
  let D := initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius n r x y
    profileEpsilon
  let level := R + deviation
  let threshold := initializationOuterFeatureMatrixFiberGaussianChordEnergyThresholdOfLevel r level
  let a : ℝ := outerWeightVariance r
  let E := Real.exp (a * threshold / 2)
  change 1 / 2 < 2 * E * (R + D)
  have hfactor : initializationUniformFixedBlockGaussianChordProfileFactor n r
      (initializationUniformFixedBlockHiddenChordProfileMean n r x y + profileEpsilon) ≤
      initializationUniformFixedBlockGaussianChordProfileFactor n r
        (initializationUniformFixedBlockHiddenChordProfileMean n r x y - profileEpsilon) := by
    apply initializationUniformFixedBlockGaussianChordProfileFactor_antitone n r
    linarith [hprofileEpsilon]
  have hD : 0 ≤ D := by
    dsimp only [D, initializationUniformFixedBlockGaussianChordProfileReferenceTailRadius]
    apply add_nonneg
    · exact sub_nonneg.mpr hfactor
    · positivity
  have hR : 0 < R := by
    dsimp only [R]
    exact initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel_pos k x y
  have hlevel : 0 < level := by
    dsimp only [level]
    linarith
  have hlevel_eq : uniformFixedBlockGaussianChordHighTailLevel r threshold = level := by
    dsimp only [threshold]
    exact uniformFixedBlockGaussianChordHighTailLevel_energyThresholdOfLevel r hr level hlevel
  have hproduct : level * E = 1 / 2 := by
    change level * Real.exp (a * threshold / 2) = 1 / 2
    rw [← hlevel_eq]
    unfold uniformFixedBlockGaussianChordHighTailLevel
    change (Real.exp (-(a * threshold / 2)) / 2) *
        Real.exp (a * threshold / 2) = 1 / 2
    rw [show (Real.exp (-(a * threshold / 2)) / 2) *
        Real.exp (a * threshold / 2) =
        (Real.exp (-(a * threshold / 2)) * Real.exp (a * threshold / 2)) / 2 by ring]
    rw [← Real.exp_add]
    norm_num
  have hE : 0 < E := by
    exact Real.exp_pos _
  have hlevel_lt_twoR : level < 2 * R := by
    dsimp only [level]
    linarith
  have hbase : 1 / 2 < 2 * E * R := by
    calc
      1 / 2 = E * level := by rw [mul_comm E level, hproduct]
      _ < E * (2 * R) := mul_lt_mul_of_pos_left hlevel_lt_twoR hE
      _ = 2 * E * R := by ring
  have hhigh : 2 * E * R ≤ 2 * E * (R + D) := by
    nlinarith
  exact hbase.trans_le hhigh

end

end MMNNTrain
