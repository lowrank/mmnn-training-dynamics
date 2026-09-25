import MMNNTrain.InitializationPointKernelTruncatedMeanPositiveWitness
import MMNNTrain.InitializationOuterFeatureMatrixAnchorContinuity
import MMNNTrain.InitializationRawSupport
import MMNNTrain.InnerKernelRegularity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuity of fixed-fiber point-score complete-row coefficients

The literal source integral is continuous as one complete outer phase/weight
row varies, with the common environment and inner kernel fixed. This is the
topological input for converting one nonsingular retained-row witness into a
positive-measure row event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem ae_mem_unitInterval_pointScoreFiberRow :
    ∀ᵐ y ∂normalizedIntervalMeasure, y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
    (1 / 2 : ENNReal)

/-- The raw sample obtained by reassembling one complete constant row into a
fixed common environment varies continuously with that row. -/
theorem continuous_outerFeatureMatrixConstantRowReassembly
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) :
    Continuous (fun p : ℝ × (Fin r → ℝ) ↦
      outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)) := by
  exact (continuous_uncurry_outerFeatureMatrixReassembly n r).comp
    (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id))

set_option maxHeartbeats 800000 in
/-- One literal fixed-fiber point-score linear coefficient is continuous in
the complete outer phase/weight row. -/
theorem continuous_outerFeatureMatrixFiberPointScoreLinearCoefficient_row
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (k : Fin n) :
    Continuous (fun p : ℝ × (Fin r → ℝ) ↦
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed x i k p) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let env : (ℝ × (Fin r → ℝ)) → NonAmplitudeEnvironment n r := fun p ↦
    nonAmplitudeEnvironmentTuple n r
      (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))
  have henv : Continuous env :=
    (continuous_nonAmplitudeEnvironmentTuple n r).comp
      (continuous_outerFeatureMatrixConstantRowReassembly e)
  have hres : Continuous (fun py : (ℝ × (Fin r → ℝ)) × ℝ ↦
      initialResidualOffset (env py.1) target py.2) := by
    have hbias : Continuous (fun p : ℝ × (Fin r → ℝ) ↦
        initialOutputBiasFromEnvironment (env p)) := by
      unfold initialOutputBiasFromEnvironment
      fun_prop
    unfold initialResidualOffset
    exact (hbias.comp continuous_fst).sub (htarget.comp continuous_snd)
  have hresponse : Continuous (fun py : (ℝ × (Fin r → ℝ)) × ℝ ↦
      initialHiddenResponseFeature (env py.1) k i py.2) :=
    (continuous_uncurry_initialHiddenResponseFeature k i).comp
      ((henv.comp continuous_fst).prodMk continuous_snd)
  have hkernel : Continuous (fun py : (ℝ × (Fin r → ℝ)) × ℝ ↦
      innerKernel fixed x py.2) :=
    (continuous_innerKernel_right fixed x).comp continuous_snd
  have hjoint : Continuous (fun py : (ℝ × (Fin r → ℝ)) × ℝ ↦
      initialResidualOffset (env py.1) target py.2 *
        initialHiddenResponseFeature (env py.1) k i py.2 *
          innerKernel fixed x py.2) :=
    (hres.mul hresponse).mul hkernel
  have hrestricted : Continuous (fun p : ℝ × (Fin r → ℝ) ↦
      ∫ y in Set.Icc (-1 : ℝ) 1,
        initialResidualOffset (env p) target y *
          initialHiddenResponseFeature (env p) k i y * innerKernel fixed x y
          ∂normalizedIntervalMeasure) :=
    continuous_parametric_integral_of_continuous hjoint isCompact_Icc
  have hrestrict_eq (p : ℝ × (Fin r → ℝ)) :
      (∫ y in Set.Icc (-1 : ℝ) 1,
        initialResidualOffset (env p) target y *
          initialHiddenResponseFeature (env p) k i y * innerKernel fixed x y
          ∂normalizedIntervalMeasure) =
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed x i k p := by
    change (∫ y in Set.Icc (-1 : ℝ) 1,
      initialResidualOffset (env p) target y *
        initialHiddenResponseFeature (env p) k i y * innerKernel fixed x y
        ∂normalizedIntervalMeasure) =
      ∫ y, initialResidualOffset (env p) target y *
        initialHiddenResponseFeature (env p) k i y * innerKernel fixed x y
        ∂normalizedIntervalMeasure
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [ae_mem_unitInterval_pointScoreFiberRow] with y hy
    simp [hy]
  exact hrestricted.congr hrestrict_eq

/-- The untruncated point-score coefficient matrix is continuous in the
complete outer-row array on a fixed common-environment fiber. -/
theorem continuous_outerFeatureMatrixFiberPointScoreLinearizationMatrix_rows
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) :
    Continuous (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
        e target fixed x a rows) := by
  apply continuous_matrix
  intro i k
  change Continuous (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
    (Real.sqrt (n : ℝ))⁻¹ *
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed (x i) (a i) k (rows k))
  exact continuous_const.mul
    ((continuous_outerFeatureMatrixFiberPointScoreLinearCoefficient_row
      e target htarget fixed (x i) (a i) k).comp (continuous_apply k))

/-- The untruncated point-score row Gram and its determinant are continuous
in all complete outer rows, for a fixed common environment. -/
theorem continuous_outerFeatureMatrixFiberPointScoreRowGram_det_rows
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r) :
    Continuous (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
      (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows).det) := by
  have hmatrix := continuous_outerFeatureMatrixFiberPointScoreLinearizationMatrix_rows
    e target htarget fixed x a
  exact (hmatrix.matrix_mul hmatrix.matrix_transpose).matrix_det

/-- On an array whose every complete row survives the weight cap, the
truncated point-score matrix is the literal untruncated row Gram. -/
theorem outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix_eq_rowGram_of_good
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (hgood : ∀ k, rows k ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W) :
    outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix e target fixed x a W rows =
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows := by
  ext i j
  rw [outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram_apply_eq_sum]
  simp only [outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix,
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum]
  apply Finset.sum_congr rfl
  intro k _
  simp [outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand,
    Set.indicator_of_mem (hgood k),
    outerFeatureMatrixFiberPointScoreGramEntrySummand,
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix,
    outerFeatureMatrixConstantRows]

/-- One strictly retained nonsingular configuration in the exact fiber
law's support gives a positive determinant for its truncated mean. -/
theorem det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_supportedRow
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (rows₀ : Fin n → ℝ × (Fin r → ℝ))
    (hsupport : rows₀ ∈ (outerFeatureMatrixFiberRowMeasure n r).support)
    (hstrict : ∀ k i, |(rows₀ k).2 i| < W)
    (hdet : 0 <
      (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows₀).det) :
    0 < (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
      e target fixed x a W).det := by
  let U : Set (Fin n → ℝ × (Fin r → ℝ)) :=
    {rows | ∀ k i, |(rows k).2 i| < W}
  have hUeq : U = ⋂ (ki : Fin n × Fin r),
      {rows : Fin n → ℝ × (Fin r → ℝ) | |(rows ki.1).2 ki.2| < W} := by
    ext rows
    simp only [U, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h ki
      exact h ki.1 ki.2
    · intro h k i
      exact h (k, i)
  have hUopen : IsOpen U := by
    rw [hUeq]
    apply isOpen_iInter_of_finite
    intro ki
    have hcoord : Continuous (fun rows : Fin n → ℝ × (Fin r → ℝ) ↦
        (rows ki.1).2 ki.2) :=
      (continuous_apply ki.2).comp (continuous_snd.comp (continuous_apply ki.1))
    exact isOpen_lt (continuous_abs.comp hcoord) continuous_const
  let V : Set (Fin n → ℝ × (Fin r → ℝ)) :=
    {rows | 0 <
      (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows).det}
  have hVopen : IsOpen V :=
    isOpen_lt continuous_const
      (continuous_outerFeatureMatrixFiberPointScoreRowGram_det_rows
        e target htarget fixed x a)
  have hmem : rows₀ ∈ U ∩ V := ⟨hstrict, hdet⟩
  have hpositive : 0 < (outerFeatureMatrixFiberRowMeasure n r) (U ∩ V) :=
    (Measure.mem_support_iff_forall rows₀).mp hsupport (U ∩ V)
      ((hUopen.inter hVopen).mem_nhds hmem)
  apply det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_rowWitness
    hn e target htarget.measurable fixed x a R W hresidual hW (U ∩ V) hpositive
  intro rows hrows
  have hgood (k : Fin n) :
      rows k ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W := by
    rw [outerFeatureMatrixFiberOuterWeightRowGoodSet, Set.mem_compl_iff]
    intro hbad
    obtain ⟨i, hi⟩ :=
      (mem_outerFeatureMatrixFiberOuterWeightRowBadSet_iff r W (rows k)).mp hbad
    exact (not_le.mpr (hrows.1 k i)) hi
  rw [outerFeatureMatrixFiberPointScoreTruncatedRowSumMatrix_eq_rowGram_of_good
    e target fixed x a W rows hgood]
  exact hrows.2

/-- The finite product law of complete outer rows supports every row array
whose phase coordinates lie in the interior of their uniform laws. -/
theorem mem_support_outerFeatureMatrixFiberRowMeasure_of_interiorPhase
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (rows : Fin n → ℝ × (Fin r → ℝ))
    (hphase : ∀ k, (rows k).1 ∈ Set.Ioo (-Real.pi) Real.pi) :
    rows ∈ (outerFeatureMatrixFiberRowMeasure n r).support := by
  unfold outerFeatureMatrixFiberRowMeasure
  apply mem_support_pi_of_mem_support
  intro k
  let e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ := fun _ ↦ 0
  let z := outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows (rows k))
  have hz : z ∈ (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).support := by
    apply mem_support_initializationProbabilitySpace hn hr
    · intro j
      change (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1
      norm_num
    · intro j
      change (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1
      norm_num
    · intro j
      change (rows k).1 ∈ Set.Ioo (-Real.pi) Real.pi
      exact hphase k
  have hcont : Continuous (initializationOuterFeatureRowPair n r k) := by
    unfold initializationOuterFeatureRowPair
    exact (continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)
  have hmap := mem_support_map_of_mem_support hcont hz
  have hvalue : initializationOuterFeatureRowPair n r k z = rows k := by
    change initializationOuterFeatureMatrix n r z k = rows k
    rw [initializationOuterFeatureMatrix_outerFeatureMatrixReassembly]
    rfl
  simpa only [hvalue] using hmap

/-- An interior-phase nonsingular retained configuration gives a strictly
positive exact truncated fiber-mean determinant. -/
theorem det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_interiorRow
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (fixed : FixedParameters n r) (x : Fin 5 → ℝ) (a : Fin 5 → Fin r)
    (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (rows₀ : Fin n → ℝ × (Fin r → ℝ))
    (hphase : ∀ k, (rows₀ k).1 ∈ Set.Ioo (-Real.pi) Real.pi)
    (hstrict : ∀ k i, |(rows₀ k).2 i| < W)
    (hdet : 0 <
      (outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows₀).det) :
    0 < (outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix
      e target fixed x a W).det :=
  det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_supportedRow
    hn e target htarget fixed x a R W hresidual hW rows₀
    (mem_support_outerFeatureMatrixFiberRowMeasure_of_interiorPhase hn hr rows₀ hphase)
    hstrict hdet

#print axioms continuous_outerFeatureMatrixFiberPointScoreLinearCoefficient_row
#print axioms continuous_outerFeatureMatrixFiberPointScoreRowGram_det_rows
#print axioms det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_supportedRow
#print axioms det_pos_outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix_of_interiorRow

end

end MMNNTrain
