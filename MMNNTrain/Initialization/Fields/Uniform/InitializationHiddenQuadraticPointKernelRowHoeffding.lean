import MMNNTrain.Scaffold.Probability.Concentration.FiniteEmpiricalMeanHoeffding
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPointKernelRowFactorization
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberOuterWeightTruncationTail

/-!
Conditional entrywise Hoeffding concentration for the literal point-kernel
hidden-score row Gram.

After the common non-outer-feature environment is fixed, every linear-score
coefficient depends on one complete outer phase/weight row.  The residual
offset is fixed by that environment, while the outer weights are truncated at
an explicit cap.  This gives entrywise concentration around the exact
truncated fiber mean.  It does not give a determinant lower tail, a population
margin, or a probability estimate for the common residual envelope.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The residual offset determined by a common outer-feature-fiber
environment.  The zero row is only a canonical reassembly device: the
residual uses the output bias and hence is independent of that row. -/
def outerFeatureMatrixFiberInitialResidualOffset
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (y : ℝ) : ℝ :=
  initialResidualOffset
    (nonAmplitudeEnvironmentTuple n r
      (outerFeatureMatrixReassembly n r e
        (outerFeatureMatrixConstantRows (0 : ℝ × (Fin r → ℝ))))) target y

/-- Reassembling any complete outer row leaves the fiber residual unchanged. -/
theorem initialResidualOffset_outerFeatureMatrixReassembly_eq_fiberResidual
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (p : ℝ × (Fin r → ℝ)) (target : ℝ → ℝ) (y : ℝ) :
    initialResidualOffset
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) target y =
      outerFeatureMatrixFiberInitialResidualOffset e target y := by
  rfl

/-- Membership in the retained outer-weight row set bounds each coordinate. -/
theorem abs_outerWeight_le_of_mem_outerFeatureMatrixFiberOuterWeightRowGoodSet
    {r : ℕ} (W : ℝ) (p : ℝ × (Fin r → ℝ)) (i : Fin r)
    (hp : p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W) :
    |p.2 i| ≤ W := by
  by_contra hnot
  have hle : W ≤ |p.2 i| := (lt_of_not_ge hnot).le
  have hnotBad : p ∉ outerFeatureMatrixFiberOuterWeightRowBadSet r W := by
    simpa only [outerFeatureMatrixFiberOuterWeightRowGoodSet, Set.mem_compl_iff] using hp
  exact hnotBad (Set.mem_iUnion_of_mem i hle)

/-- The squared product envelope for one normalized hidden-score row-Gram
summand after a residual cap `R` and an outer-weight cap `W`. -/
def outerFeatureMatrixFiberPointScoreGramEntryEnvelope
    (n : ℕ) (R W : ℝ) : ℝ :=
  ((Real.sqrt (n : ℝ))⁻¹ * (2 * R * W)) ^ 2

/-- The row-Gram entry envelope is nonnegative. -/
theorem outerFeatureMatrixFiberPointScoreGramEntryEnvelope_nonneg
    (n : ℕ) (R W : ℝ) :
    0 ≤ outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W :=
  sq_nonneg _

private theorem abs_initialHiddenResponseFeature_le_abs_initialOuterWeight_for_rowHoeffding
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r) (y : ℝ) :
    |initialHiddenResponseFeature e k i y| ≤ |initialOuterWeightFromEnvironment e k i| := by
  unfold initialHiddenResponseFeature
  rw [abs_mul]
  calc
    |Real.cos (initialOuterPhaseFromEnvironment e k y)| *
        |initialOuterWeightFromEnvironment e k i| ≤
        1 * |initialOuterWeightFromEnvironment e k i| :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = |initialOuterWeightFromEnvironment e k i| := by ring

/-- On a fixed common-environment fiber, a retained complete outer row gives
the deterministic point-kernel linear-score envelope `2 R W`. -/
theorem abs_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient_le_of_outerWeight
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (hp : p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W) :
    |outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
      e target fixed x i k p| ≤ 2 * R * W := by
  have hR : 0 ≤ R := (abs_nonneg (outerFeatureMatrixFiberInitialResidualOffset e target 0)).trans
    (hresidual 0)
  have hresidual' (y : ℝ) :
      |initialResidualOffset
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) target y| ≤
        R := by
    rw [initialResidualOffset_outerFeatureMatrixReassembly_eq_fiberResidual e p target y]
    exact hresidual y
  have hresponse (y : ℝ) :
      |initialHiddenResponseFeature
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) k i y| ≤
        W := by
    calc
      |initialHiddenResponseFeature
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) k i y| ≤
          |initialOuterWeightFromEnvironment
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) k i| :=
        abs_initialHiddenResponseFeature_le_abs_initialOuterWeight_for_rowHoeffding _ _ _ _
      _ = |p.2 i| := by rfl
      _ ≤ W := abs_outerWeight_le_of_mem_outerFeatureMatrixFiberOuterWeightRowGoodSet W p i hp
  unfold outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
    initialHiddenKickScoreLinearCoefficient
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro y
  simp only [abs_mul]
  calc
    |initialResidualOffset
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) target y| *
        |initialHiddenResponseFeature
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) k i y| *
          |innerKernel fixed x y| =
        |initialResidualOffset
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) target y| *
          (|initialHiddenResponseFeature
            (nonAmplitudeEnvironmentTuple n r
              (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) k i y| *
            |innerKernel fixed x y|) := by ring
    _ ≤ R * (|initialHiddenResponseFeature
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) k i y| *
          |innerKernel fixed x y|) :=
      mul_le_mul_of_nonneg_right (hresidual' y)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ R * (W * |innerKernel fixed x y|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hresponse y) (abs_nonneg _)) hR
    _ ≤ R * (W * 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (abs_innerKernel_le_two fixed (Nat.pos_of_ne_zero hn) x y) hW) hR
    _ = 2 * R * W := by ring

/-- A normalized point-kernel linearization entry inherits the retained-row
coefficient envelope. -/
theorem abs_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix_apply_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (j : Fin 5) (k : Fin n) (p : ℝ × (Fin r → ℝ)) (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (hp : p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W) :
    |outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
      e target fixed x a (outerFeatureMatrixConstantRows p) j k| ≤
      (Real.sqrt (n : ℝ))⁻¹ * (2 * R * W) := by
  have hscale : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hcoefficient :
      |outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed (x j) (a j) k p| ≤ 2 * R * W :=
    abs_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient_le_of_outerWeight
      hn e target fixed (x j) (a j) k p R W hresidual hW hp
  unfold outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
  rw [abs_mul, abs_of_nonneg hscale]
  exact mul_le_mul_of_nonneg_left hcoefficient hscale

/-- One complete outer row's contribution to a point-kernel hidden-score
row-Gram entry. -/
def outerFeatureMatrixFiberPointScoreGramEntrySummand
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (i j : Fin 5) (k : Fin n) (p : ℝ × (Fin r → ℝ)) : ℝ :=
  outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
      e target fixed x a (outerFeatureMatrixConstantRows p) i k *
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
      e target fixed x a (outerFeatureMatrixConstantRows p) j k

/-- The literal row-Gram entry is the sum of its complete-row summands. -/
theorem outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram_apply_eq_sum_summand
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 5) :
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows i j =
      ∑ k, outerFeatureMatrixFiberPointScoreGramEntrySummand
        e target fixed x a i j k (rows k) := by
  rw [outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram_apply_eq_sum]
  rfl

/-- On the retained row set, the point-kernel row-Gram summand lies in its
explicit symmetric Hoeffding interval. -/
theorem abs_outerFeatureMatrixFiberPointScoreGramEntrySummand_le_envelope
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (i j : Fin 5) (k : Fin n) (p : ℝ × (Fin r → ℝ)) (R W : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (hp : p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W) :
    |outerFeatureMatrixFiberPointScoreGramEntrySummand
      e target fixed x a i j k p| ≤
      outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W := by
  let q : ℝ := (Real.sqrt (n : ℝ))⁻¹ * (2 * R * W)
  have hq : 0 ≤ q := by
    have hR : 0 ≤ R := (abs_nonneg (outerFeatureMatrixFiberInitialResidualOffset e target 0)).trans
      (hresidual 0)
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hR) hW)
  have hleft :
      |outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
        e target fixed x a (outerFeatureMatrixConstantRows p) i k| ≤ q := by
    dsimp [q]
    exact abs_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix_apply_le
      hn e target fixed x a i k p R W hresidual hW hp
  have hright :
      |outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
        e target fixed x a (outerFeatureMatrixConstantRows p) j k| ≤ q := by
    dsimp [q]
    exact abs_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix_apply_le
      hn e target fixed x a j k p R W hresidual hW hp
  have hproduct :
      |outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
        e target fixed x a (outerFeatureMatrixConstantRows p) i k| *
        |outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
          e target fixed x a (outerFeatureMatrixConstantRows p) j k| ≤ q * q :=
    mul_le_mul hleft hright (abs_nonneg _) hq
  unfold outerFeatureMatrixFiberPointScoreGramEntrySummand
    outerFeatureMatrixFiberPointScoreGramEntryEnvelope
  rw [abs_mul]
  simpa only [q, pow_two] using hproduct

/-- The untruncated row summand is measurable as a function of one complete
outer phase/weight row. -/
theorem measurable_outerFeatureMatrixFiberPointScoreGramEntrySummand
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (i j : Fin 5) (k : Fin n) (htarget : Measurable target) :
    Measurable (outerFeatureMatrixFiberPointScoreGramEntrySummand
      e target fixed x a i j k) := by
  unfold outerFeatureMatrixFiberPointScoreGramEntrySummand
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
  exact (measurable_const.mul
    (measurable_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
      e target fixed (x i) (a i) k htarget)).mul
    (measurable_const.mul
      (measurable_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed (x j) (a j) k htarget))

/-- The retained-row replacement of one point-kernel hidden-score row-Gram
summand. -/
def outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) : ℝ :=
  (outerFeatureMatrixFiberOuterWeightRowGoodSet r W).indicator
    (outerFeatureMatrixFiberPointScoreGramEntrySummand
      e target fixed x a i j k) p

/-- The complete-row sum of the retained point-kernel row-Gram summands. -/
def outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (i j : Fin 5) : ℝ :=
  ∑ k, outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
    e target fixed x a W i j k (rows k)

/-- The exact product-fiber mean of the retained point-kernel row-Gram
entry. -/
def outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) : ℝ :=
  ∫ rows,
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
      e target fixed x a W rows i j ∂outerFeatureMatrixFiberRowMeasure n r

/-- The centered retained point-kernel row-Gram entry on one common
environment fiber. -/
def
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (i j : Fin 5) : ℝ :=
  outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
      e target fixed x a W rows i j -
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
      e target fixed x a W i j

/-- A truncated point-kernel row-Gram summand is measurable. -/
theorem
    measurable_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) (k : Fin n) (htarget : Measurable target) :
    Measurable
      (outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
        e target fixed x a W i j k) := by
  unfold outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
  exact (measurable_outerFeatureMatrixFiberPointScoreGramEntrySummand
    e target fixed x a i j k htarget).indicator
    (measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W)

/-- Truncation puts every point-kernel row-Gram summand in the explicit
symmetric interval required by Hoeffding. -/
theorem outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated_mem_Icc
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) (R : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) :
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
      e target fixed x a W i j k p ∈
      Set.Icc (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
        (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W) := by
  by_cases hp : p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  · rw [outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand,
      Set.indicator_of_mem hp]
    exact abs_le.mp
      (abs_outerFeatureMatrixFiberPointScoreGramEntrySummand_le_envelope
        hn e target fixed x a i j k p R W hresidual hW hp)
  · rw [outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand,
      Set.indicator_of_notMem hp]
    have hnonneg :=
      outerFeatureMatrixFiberPointScoreGramEntryEnvelope_nonneg n R W
    exact ⟨by linarith, hnonneg⟩

/-- The truncated summands remain independent under the exact complete-row
product measure. -/
theorem iIndepFun_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) (htarget : Measurable target) :
    iIndepFun
      (fun k rows ↦
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
          e target fixed x a W i j k (rows k))
      (outerFeatureMatrixFiberRowMeasure n r) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  exact iIndepFun_pi
    (X := fun k p ↦
      outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
        e target fixed x a W i j k p)
    (fun k ↦
      (measurable_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
        e target fixed x a W i j k htarget).aemeasurable)

/-- The untruncated point-kernel row-Gram summand is jointly measurable in a
common environment and one complete outer phase/weight row. -/
theorem measurable_uncurry_outerFeatureMatrixFiberPointScoreGramEntrySummand
    {n r : ℕ}
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (i j : Fin 5) (k : Fin n) (htarget : Measurable target) :
    Measurable
      (fun q : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberPointScoreGramEntrySummand
          q.1 target fixed x a i j k q.2) := by
  unfold outerFeatureMatrixFiberPointScoreGramEntrySummand
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationMatrix
  exact (measurable_const.mul
    (measurable_uncurry_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
      target fixed (x i) (a i) k htarget)).mul
    (measurable_const.mul
      (measurable_uncurry_outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        target fixed (x j) (a j) k htarget))

/-- The outer-weight-truncated point-kernel row-Gram summand is jointly
measurable in its common environment and one complete outer row. -/
theorem measurable_uncurry_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
    {n r : ℕ}
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) (k : Fin n) (htarget : Measurable target) :
    Measurable
      (fun q : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
          q.1 target fixed x a W i j k q.2) := by
  let g : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) → ℝ :=
    fun q ↦ outerFeatureMatrixFiberPointScoreGramEntrySummand q.1 target fixed x a i j k q.2
  let good : Set (((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ))) :=
    Prod.snd ⁻¹' outerFeatureMatrixFiberOuterWeightRowGoodSet r W
  have hg : Measurable g :=
    measurable_uncurry_outerFeatureMatrixFiberPointScoreGramEntrySummand
      target fixed x a i j k htarget
  have hgood : MeasurableSet good :=
    (measurableSet_outerFeatureMatrixFiberOuterWeightRowGoodSet r W).preimage measurable_snd
  change Measurable (good.indicator g)
  exact hg.indicator hgood

/-- The retained point-kernel row-Gram sum is jointly measurable in the
common environment and complete outer-row array. -/
theorem measurable_uncurry_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
    {n r : ℕ}
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) (htarget : Measurable target) :
    Measurable
      (fun q : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
          q.1 target fixed x a W q.2 i j) := by
  unfold outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
  apply Finset.measurable_sum
  intro k _
  exact
    (measurable_uncurry_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
      target fixed x a W i j k htarget).comp
      (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))

/-- The exact retained-row fiber mean is measurable in the common
outer-feature-fiber environment. -/
theorem measurable_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
    {n r : ℕ}
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) (htarget : Measurable target) :
    Measurable (fun e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ ↦
      outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
        e target fixed x a W i j) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  unfold outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
  let hmeas :=
    measurable_uncurry_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
      target fixed x a W i j htarget
  exact hmeas.stronglyMeasurable.integral_prod_right'.measurable

/-- The centered retained entry is jointly measurable in the common
environment and complete outer-row array. -/
theorem
    measurable_uncurry_outerFeatureMatrixFiberPointScoreGramTruncatedCenteredDeviation
    {n r : ℕ}
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) (htarget : Measurable target) :
    Measurable
      (fun q : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (Fin n → ℝ × (Fin r → ℝ)) ↦
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation
          q.1 target fixed x a W q.2 i j) := by
  unfold outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation
  exact
    (measurable_uncurry_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
      target fixed x a W i j htarget).sub
      ((measurable_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
        target fixed x a W i j htarget).comp measurable_fst)

/-- The centered retained entry is the finite sum centered by its individual
complete-row expectations. -/
theorem
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation_eq_sum_centered
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5)
    (R : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (htarget : Measurable target) (rows : Fin n → ℝ × (Fin r → ℝ)) :
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation
        e target fixed x a W rows i j =
      ∑ k, (outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
          e target fixed x a W i j k (rows k) -
        (outerFeatureMatrixFiberRowMeasure n r)[fun rows ↦
          outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
            e target fixed x a W i j k (rows k)]) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsFiniteMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  have hintegrable (k : Fin n) :
      Integrable (fun rows ↦
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
          e target fixed x a W i j k (rows k))
        (outerFeatureMatrixFiberRowMeasure n r) := by
    refine Integrable.of_bound
      ((measurable_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
        e target fixed x a W i j k htarget).comp (measurable_pi_apply k)).aestronglyMeasurable
      (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W) ?_
    filter_upwards with rows
    rw [Real.norm_eq_abs]
    have hrow :=
      outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated_mem_Icc
        hn e target fixed x a W i j k (rows k) R hresidual hW
    exact abs_le.mpr hrow
  unfold
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedMean
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hintegrable k)]
  rw [← Finset.sum_sub_distrib]

/-- The upper conditional Hoeffding tail for one retained point-kernel
hidden-score row-Gram entry around its exact fiber mean. -/
theorem
    measureReal_outerFeatureMatrixFiberPointScoreTruncatedCentered_ge_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) (R : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (htarget : Measurable target) {ε : ℝ} (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows | ε ≤
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation
          e target fixed x a W rows i j} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
          (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  simpa only [outerFeatureMatrixFiberRowMeasure,
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation_eq_sum_centered
      hn e target fixed x a W i j R hresidual hW htarget] using
    measureReal_sum_centered_ge_le_of_iIndepFun_mem_Icc
      (Measure.pi fun k ↦
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))
      (fun k rows ↦
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
          e target fixed x a W i j k (rows k))
      (iIndepFun_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
        e target fixed x a W i j htarget)
      (fun k ↦
        ((measurable_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
          e target fixed x a W i j k htarget).comp (measurable_pi_apply k)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated_mem_Icc
          hn e target fixed x a W i j k (rows k) R hresidual hW) hε

/-- The lower conditional Hoeffding tail for one retained point-kernel
hidden-score row-Gram entry around its exact fiber mean. -/
theorem
    measureReal_outerFeatureMatrixFiberPointScoreTruncatedCentered_le_neg_le
    {n r : ℕ} (hn : n ≠ 0)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (i j : Fin 5) (R : ℝ)
    (hresidual : ∀ y, |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hW : 0 ≤ W) (htarget : Measurable target) {ε : ℝ} (hε : 0 ≤ ε) :
    (outerFeatureMatrixFiberRowMeasure n r).real
      {rows |
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation
          e target fixed x a W rows i j ≤ -ε} ≤
      Real.exp (-ε ^ 2 /
        (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
          (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
          (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W))) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  let _ : IsProbabilityMeasure (outerFeatureMatrixFiberRowMeasure n r) := by
    unfold outerFeatureMatrixFiberRowMeasure
    infer_instance
  simpa only [outerFeatureMatrixFiberRowMeasure,
    outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedCenteredDeviation_eq_sum_centered
      hn e target fixed x a W i j R hresidual hW htarget] using
    measureReal_sum_centered_le_neg_le_of_iIndepFun_mem_Icc
      (Measure.pi fun k ↦
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))
      (fun k rows ↦
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand
          e target fixed x a W i j k (rows k))
      (iIndepFun_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
        e target fixed x a W i j htarget)
      (fun k ↦
        ((measurable_outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated
          e target fixed x a W i j k htarget).comp (measurable_pi_apply k)).aemeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun rows ↦
        outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncated_mem_Icc
          hn e target fixed x a W i j k (rows k) R hresidual hW) hε

/-- Away from the explicit outer-weight failure union, the literal row-Gram
entry is exactly its retained-row sum. -/
theorem
    outerFeatureMatrixFiberPointScoreRowGram_eq_truncatedSum
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : Fin 5 → ℝ)
    (a : Fin 5 → Fin r) (W : ℝ) (rows : Fin n → ℝ × (Fin r → ℝ)) (i j : Fin 5)
    (hrows : rows ∉ outerFeatureMatrixFiberOuterWeightTruncationBadEvent (n := n) (r := r) W) :
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram
        e target fixed x a rows i j =
      outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
        e target fixed x a W rows i j := by
  rw [outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearizationRowGram_apply_eq_sum_summand]
  unfold outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedRowSum
  apply Finset.sum_congr rfl
  intro k _
  have hk : rows k ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W := by
    by_contra hnot
    apply hrows
    exact ⟨k, hnot⟩
  rw [outerFeatureMatrixFiberPointScoreGramEntryOuterWeightTruncatedSummand,
    Set.indicator_of_mem hk]

end

end MMNNTrain
