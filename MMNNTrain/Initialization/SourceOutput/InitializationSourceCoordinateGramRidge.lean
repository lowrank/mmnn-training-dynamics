import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceDirectTaylorBridge
import MMNNTrain.Initialization.Covariance.InitializationSourceGramMeasurability
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
The finite source-coordinate Gram is a genuine Gram matrix of concrete
normalized source columns.  Its positive ridge therefore has a measurable
total inverse, avoiding any measurable choice of a hard spectral cutoff.

This is deliberately the unprojected source-coordinate Gram.  It is not
identified here with the direct-Taylor Euclidean Gram, with the compressed
Hilbert Gram, or with an empirical covariance operator.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The `k`th normalized unprojected source column, assembled in the finite
output/response Hilbert direct sum. -/
noncomputable def sourceInitialAmplitudeCoordinateGramColumn {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    InitialAmplitudeL2HilbertField r :=
  ∑ q, shiftedLegendreHilbertSingleLinearMap q
    ((Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeDirectTaylorColumnL2 e q k)

/-- Evaluating an assembled source column at one output/response component
recovers its normalized `L²` column. -/
theorem sourceInitialAmplitudeCoordinateGramColumn_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) (q : Option (Fin r)) :
    sourceInitialAmplitudeCoordinateGramColumn e k q =
      (Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeDirectTaylorColumnL2 e q k := by
  unfold sourceInitialAmplitudeCoordinateGramColumn
  change (PiLp.projₗ (𝕜 := ℝ)
    (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q)
      (∑ q', shiftedLegendreHilbertSingleLinearMap q'
        ((Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeDirectTaylorColumnL2 e q' k)) = _
  rw [map_sum, Finset.sum_eq_single q]
  · rw [shiftedLegendreHilbertSingleLinearMap_apply]
    change PiLp.single
      (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q
        ((Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeDirectTaylorColumnL2 e q k) q = _
    rw [PiLp.single_eq_same]
  · intro q' _ hq'
    rw [shiftedLegendreHilbertSingleLinearMap_apply]
    change PiLp.single
      (β := fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) 2 q'
        ((Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeDirectTaylorColumnL2 e q' k) q = 0
    rw [PiLp.single_eq_of_ne 2 (Ne.symm hq')]
  · simp

/-- The assembled column is exactly the raw normalized source operator on a
standard coordinate vector. -/
theorem sourceInitialAmplitudeCoordinateGramColumn_eq_source_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    sourceInitialAmplitudeCoordinateGramColumn e k =
      sourceInitialAmplitudeL2HilbertContinuousLinearMap e (Pi.single k 1) := by
  apply PiLp.ext
  intro q
  rw [sourceInitialAmplitudeCoordinateGramColumn_apply,
    sourceInitialAmplitudeL2HilbertContinuousLinearMap_apply]
  cases q with
  | none =>
      change (Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeDirectTaylorColumnL2 e none k =
        initialAmplitudeL2HilbertLinearMap e
          ((Real.sqrt (n : ℝ))⁻¹ • Pi.single k 1) none
      rw [initialAmplitudeL2HilbertLinearMap_apply_none,
        map_smul]
      congr 1
      change outerFeatureL2
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k =
        ∑ l, Pi.single k 1 l • outerFeatureL2
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 l
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        simp [hl]
      · simp
  | some i =>
      change (Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeDirectTaylorColumnL2 e (some i) k =
        initialAmplitudeL2HilbertLinearMap e
          ((Real.sqrt (n : ℝ))⁻¹ • Pi.single k 1) (some i)
      rw [initialAmplitudeL2HilbertLinearMap_apply_some,
        map_smul]
      congr 1
      change initialHiddenResponseFeatureL2 e k i =
        ∑ l, Pi.single k 1 l • initialHiddenResponseFeatureL2 e l i
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        simp [hl]
      · simp

/-- The concrete Hilbert source column has the source-coordinate function as
its almost-everywhere representative. -/
theorem sourceInitialAmplitudeCoordinateGramColumn_coeFn_ae {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (k : Fin n) (q : Option (Fin r)) :
    sourceInitialAmplitudeCoordinateGramColumn e k q =ᵐ[normalizedIntervalMeasure]
      fun x => sourceInitialAmplitudeCoordinateFunction e q k x := by
  rw [sourceInitialAmplitudeCoordinateGramColumn_apply]
  cases q with
  | none =>
      change ((Real.sqrt (n : ℝ))⁻¹ • outerFeatureL2
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k) =ᵐ[_]
          fun x => (Real.sqrt (n : ℝ))⁻¹ * initialOuterFeatureFromEnvironment e k x
      filter_upwards [Lp.coeFn_smul (Real.sqrt (n : ℝ))⁻¹
        (outerFeatureL2 (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k),
        outerFeatureL2_coeFn_ae
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k] with x hsmul hfeature
      rw [hsmul]
      change (Real.sqrt (n : ℝ))⁻¹ *
          (outerFeatureL2 (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k : ℝ → ℝ) x = _
      rw [hfeature,
        ← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
          (nonAmplitudeEnvironmentLift n r e) k x,
        nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  | some i =>
      change ((Real.sqrt (n : ℝ))⁻¹ • initialHiddenResponseFeatureL2 e k i) =ᵐ[_]
        fun x => (Real.sqrt (n : ℝ))⁻¹ * initialHiddenResponseFeature e k i x
      filter_upwards [Lp.coeFn_smul (Real.sqrt (n : ℝ))⁻¹
        (initialHiddenResponseFeatureL2 e k i),
        initialHiddenResponseFeatureL2_coeFn_ae e k i] with x hsmul hfeature
      rw [hsmul]
      change (Real.sqrt (n : ℝ))⁻¹ *
          (initialHiddenResponseFeatureL2 e k i : ℝ → ℝ) x = _
      rw [hfeature]

/-- The measurable finite source-coordinate matrix is exactly the Hilbert
Gram matrix of the normalized unprojected source columns. -/
theorem sourceInitialAmplitudeCoordinateGram_eq_gram {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    sourceInitialAmplitudeCoordinateGram e =
      Matrix.gram ℝ (sourceInitialAmplitudeCoordinateGramColumn e) := by
  ext k l
  rw [Matrix.gram_apply, PiLp.inner_apply]
  unfold sourceInitialAmplitudeCoordinateGram
  apply Finset.sum_congr rfl
  intro q hq
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sourceInitialAmplitudeCoordinateGramColumn_coeFn_ae e k q,
    sourceInitialAmplitudeCoordinateGramColumn_coeFn_ae e l q] with x hk hl
  rw [hk, hl, Real.inner_apply]

/-- The measurable unprojected source-coordinate Gram with a scalar ridge. -/
def sourceInitialAmplitudeCoordinateGramRidge {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (mu : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  sourceInitialAmplitudeCoordinateGram e + mu • 1

/-- A positive scalar ridge makes the concrete source-coordinate Gram
positive definite. -/
theorem sourceInitialAmplitudeCoordinateGramRidge_posDef {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) {mu : ℝ} (hmu : 0 < mu) :
    Matrix.PosDef (sourceInitialAmplitudeCoordinateGramRidge e mu) := by
  unfold sourceInitialAmplitudeCoordinateGramRidge
  rw [sourceInitialAmplitudeCoordinateGram_eq_gram]
  exact Matrix.PosDef.posSemidef_add
    (Matrix.posSemidef_gram ℝ (sourceInitialAmplitudeCoordinateGramColumn e))
    (Matrix.PosDef.one.smul hmu)

/-- The positive source-coordinate ridge has nonzero determinant. -/
theorem isUnit_det_sourceInitialAmplitudeCoordinateGramRidge {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) {mu : ℝ} (hmu : 0 < mu) :
    IsUnit (sourceInitialAmplitudeCoordinateGramRidge e mu).det :=
  (isUnit_iff_ne_zero).mpr <|
    ne_of_gt (Matrix.PosDef.det_pos
      (sourceInitialAmplitudeCoordinateGramRidge_posDef e hmu))

/-- Finite real matrix inversion is measurable, including at singular
matrices where the total inverse is defined to be zero. -/
private theorem measurable_matrix_inv {m : Type*} [Fintype m] [DecidableEq m] :
    Measurable (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) := by
  rw [show (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) =
      fun A => Ring.inverse A.det • A.adjugate by
        funext A
        exact Matrix.inv_def A]
  simp only [Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.measurable.inv).smul
    continuous_id.matrix_adjugate.measurable

/-- The positive-ridge source-coordinate matrix is measurable in the
complementary initialization environment. -/
theorem measurable_sourceInitialAmplitudeCoordinateGramRidge_asFunction
    {n r : ℕ} (mu : ℝ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      sourceInitialAmplitudeCoordinateGramRidge e mu) := by
  unfold sourceInitialAmplitudeCoordinateGramRidge
  exact (measurable_sourceInitialAmplitudeCoordinateGram_asFunction (n := n) (r := r)).add
    measurable_const

/-- The total-inverse action of the positive source-coordinate ridge. -/
def sourceInitialAmplitudeCoordinateGramRidgeApply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (mu : ℝ) (xi : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ l,
    (sourceInitialAmplitudeCoordinateGramRidge e mu)⁻¹ k l * xi l

/-- At positive ridge, the measurable inverse action solves its finite
source-coordinate linear system exactly. -/
theorem sourceInitialAmplitudeCoordinateGramRidge_mulVec_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) {mu : ℝ} (hmu : 0 < mu)
    (xi : Fin n → ℝ) :
    (sourceInitialAmplitudeCoordinateGramRidge e mu).mulVec
      (sourceInitialAmplitudeCoordinateGramRidgeApply e mu xi) = xi := by
  change (sourceInitialAmplitudeCoordinateGramRidge e mu).mulVec
    (((sourceInitialAmplitudeCoordinateGramRidge e mu)⁻¹).mulVec xi) = xi
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _
      (isUnit_det_sourceInitialAmplitudeCoordinateGramRidge e hmu),
    Matrix.one_mulVec]

/-- The regularized source-coordinate inverse action is jointly measurable
in the complementary environment and the finite amplitude input. -/
theorem measurable_uncurry_sourceInitialAmplitudeCoordinateGramRidgeApply
    {n r : ℕ} (mu : ℝ) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × (Fin n → ℝ) =>
      sourceInitialAmplitudeCoordinateGramRidgeApply ex.1 mu ex.2) := by
  unfold sourceInitialAmplitudeCoordinateGramRidgeApply
  refine measurable_pi_lambda _ ?_
  intro k
  apply Finset.measurable_sum
  intro l hl
  exact
    (((measurable_matrix_inv (m := Fin n)).comp
      ((measurable_sourceInitialAmplitudeCoordinateGramRidge_asFunction
        (n := n) (r := r) mu).comp measurable_fst)).eval_matrix
      (i := k) (j := l)).mul
      ((measurable_pi_apply l).comp measurable_snd)

end

end MMNNTrain
