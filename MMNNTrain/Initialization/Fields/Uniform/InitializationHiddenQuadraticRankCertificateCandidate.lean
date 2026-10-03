import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticSmallBallBridge
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix

/-!
The literal finite-dimensional candidate behind the hidden quadratic
five-score small-ball interface.

For fixed continuous target and test sections, this file constructs the
actual linear coefficient map of the exact first hidden kick and its exact
quadratic remainder.  It proves their joint measurability, the exact split,
and the finite row-Gram rank reduction.  It deliberately does not claim a
positive *uniform* fifth singular-value margin or a probability bound for the
quadratic remainder: those are the remaining analytic estimates needed to
instantiate `HasSourceInitialHiddenKickQuadraticFiveRankCertificateOn`.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The literal `5 × n` matrix of coefficients of the standardized Gaussian
amplitude in the five exact hidden-kick scores. -/
def sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) : Matrix (Fin 5) (Fin n) ℝ :=
  fun j l ↦ (Real.sqrt (n : ℝ))⁻¹ *
    initialHiddenKickScoreLinearCoefficient e target (v j) (a j) l

/-- The actual continuous linear part of the five exact source scores in
standardized-amplitude coordinates. -/
noncomputable def sourceInitialHiddenKickQuadraticLiteralLinearization
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.equiv (Fin 5) ℝ).symm.toLinearMap.comp
      ((Matrix.toLin'
        (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e)).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap))

/-- Coordinate formula for the literal standardized linearization. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearization_apply
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) (j : Fin 5) :
    sourceInitialHiddenKickQuadraticLiteralLinearization target v a e xi j =
      ∑ l, (Real.sqrt (n : ℝ))⁻¹ *
        initialHiddenKickScoreLinearCoefficient e target (v j) (a j) l *
          (EuclideanSpace.equiv (Fin n) ℝ xi) l := by
  change (Matrix.toLin'
    (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e)
    ((EuclideanSpace.equiv (Fin n) ℝ) xi)) j = _
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec, sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix]
  apply Finset.sum_congr rfl
  intro l _
  rfl

/-- The genuine quadratic piece of the five exact source scores, in the same
Euclidean codomain as the literal linearization. -/
noncomputable def sourceInitialHiddenKickQuadraticLiteralRemainder
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) :
    EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm fun j ↦
    ∑ k, ∑ l,
      ((Real.sqrt (n : ℝ))⁻¹ * xi k) * ((Real.sqrt (n : ℝ))⁻¹ * xi l) *
        initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l

/-- Coordinate formula for the literal quadratic remainder. -/
theorem sourceInitialHiddenKickQuadraticLiteralRemainder_apply
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) (j : Fin 5) :
    sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j =
      ∑ k, ∑ l,
        ((Real.sqrt (n : ℝ))⁻¹ * xi k) * ((Real.sqrt (n : ℝ))⁻¹ * xi l) *
          initialHiddenKickScoreQuadraticCoefficient e (v j) (a j) k l := by
  rfl

/-- The exact nonlinear source score is the literal coefficient
linearization plus the literal degree-two remainder. -/
theorem sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_eq_literalLinearization_add
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j)) :
    sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a e xi =
      sourceInitialHiddenKickQuadraticLiteralLinearization target v a e xi +
        sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi := by
  ext j
  change sourceInitialHiddenKickQuadraticScoreFamily target v a e xi j =
    sourceInitialHiddenKickQuadraticLiteralLinearization target v a e xi j +
      sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi j
  rw [sourceInitialHiddenKickQuadraticLiteralLinearization_apply,
    sourceInitialHiddenKickQuadraticLiteralRemainder_apply,
    sourceInitialHiddenKickQuadraticScoreFamily_apply_eq_linear_add_quadratic_of_continuous
      target v a e xi j htarget hv]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The literal linear score coefficient is measurable in the exposed
environment whenever the target and test section are measurable. -/
theorem measurable_initialHiddenKickScoreLinearCoefficient
    {n r : ℕ} (target v : ℝ → ℝ) (i : Fin r) (l : Fin n)
    (htarget : Measurable target) (hv : Measurable v) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      initialHiddenKickScoreLinearCoefficient e target v i l) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  unfold initialHiddenKickScoreLinearCoefficient
  have hoffset : Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      initialResidualOffset ex.1 target ex.2) := by
    unfold initialResidualOffset
    exact (measurable_initialOutputBiasFromEnvironment.comp measurable_fst).sub
      (htarget.comp measurable_snd)
  have hintegrand : Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      initialResidualOffset ex.1 target ex.2 * initialHiddenResponseFeature ex.1 l i ex.2 *
        v ex.2) :=
    (hoffset.mul (measurable_uncurry_initialHiddenResponseFeature l i)).mul
      (hv.comp measurable_snd)
  exact hintegrand.stronglyMeasurable.integral_prod_right'.measurable

/-- The literal quadratic score coefficient is measurable in the exposed
environment whenever its test section is measurable. -/
theorem measurable_initialHiddenKickScoreQuadraticCoefficient
    {n r : ℕ} (v : ℝ → ℝ) (i : Fin r) (k l : Fin n) (hv : Measurable v) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      initialHiddenKickScoreQuadraticCoefficient e v i k l) := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  unfold initialHiddenKickScoreQuadraticCoefficient
  have hintegrand : Measurable (fun ex : NonAmplitudeEnvironment n r × ℝ ↦
      initialOuterFeatureFromEnvironment ex.1 k ex.2 *
        initialHiddenResponseFeature ex.1 l i ex.2 * v ex.2) :=
    (measurable_uncurry_initialOuterFeatureFromEnvironment k).mul
      (measurable_uncurry_initialHiddenResponseFeature l i) |>.mul
        (hv.comp measurable_snd)
  exact hintegrand.stronglyMeasurable.integral_prod_right'.measurable

/-- The literal coefficient matrix is a measurable finite tuple of its
parameterized integral entries. -/
theorem measurable_sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix_asFunction
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Measurable target) (hv : ∀ j, Measurable (v j)) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e) := by
  refine measurable_pi_lambda _ fun j ↦ measurable_pi_lambda _ fun l ↦ ?_
  unfold sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix
  exact measurable_const.mul
    (measurable_initialHiddenKickScoreLinearCoefficient target (v j) (a j) l htarget (hv j))

/-- The actual coefficient linearization is jointly measurable in the
exposed environment and standardized amplitude. -/
theorem measurable_uncurry_sourceInitialHiddenKickQuadraticLiteralLinearization
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Measurable target) (hv : ∀ j, Measurable (v j)) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialHiddenKickQuadraticLiteralLinearization target v a ex.1 ex.2) := by
  have hcoordinate (l : Fin n) :
      Measurable (fun xi : InitialAmplitudeEuclideanSpace n ↦ xi l) := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) l).measurable
  apply (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
  refine measurable_pi_lambda _ ?_
  intro j
  change Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    ∑ l, (Real.sqrt (n : ℝ))⁻¹ *
      initialHiddenKickScoreLinearCoefficient ex.1 target (v j) (a j) l * ex.2 l)
  apply Finset.measurable_sum
  intro l _
  exact (measurable_const.mul
    ((measurable_initialHiddenKickScoreLinearCoefficient target (v j) (a j) l htarget
      (hv j)).comp measurable_fst)).mul ((hcoordinate l).comp measurable_snd)

/-- The literal quadratic remainder is jointly measurable in the exposed
environment and standardized amplitude. -/
theorem measurable_uncurry_sourceInitialHiddenKickQuadraticLiteralRemainder
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (hv : ∀ j, Measurable (v j)) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialHiddenKickQuadraticLiteralRemainder target v a ex.1 ex.2) := by
  have hcoordinate (l : Fin n) :
      Measurable (fun xi : InitialAmplitudeEuclideanSpace n ↦ xi l) := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) l).measurable
  apply (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
  refine measurable_pi_lambda _ ?_
  intro j
  change Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
    ∑ k, ∑ l,
      ((Real.sqrt (n : ℝ))⁻¹ * ex.2 k) * ((Real.sqrt (n : ℝ))⁻¹ * ex.2 l) *
        initialHiddenKickScoreQuadraticCoefficient ex.1 (v j) (a j) k l)
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro l _
  exact ((measurable_const.mul ((hcoordinate k).comp measurable_snd)).mul
    (measurable_const.mul ((hcoordinate l).comp measurable_snd))).mul
      ((measurable_initialHiddenKickScoreQuadraticCoefficient (v j) (a j) k l
        (hv j)).comp measurable_fst)

/-- Continuous target and test sections make the literal quadratic five-score
field jointly measurable, discharging the conditional-law premise in the
small-ball bridge. -/
theorem measurable_uncurry_sourceInitialHiddenKickQuadraticScoreFamily
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j)) :
    Measurable (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialHiddenKickQuadraticScoreFamily target v a ex.1 ex.2) := by
  have hlinear := measurable_uncurry_sourceInitialHiddenKickQuadraticLiteralLinearization
    (n := n) (r := r) target v a htarget.measurable fun j ↦ (hv j).measurable
  have hremainder := measurable_uncurry_sourceInitialHiddenKickQuadraticLiteralRemainder
    (n := n) (r := r) target v a fun j ↦ (hv j).measurable
  have hsplit : (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a ex.1 ex.2) =
      fun ex ↦ sourceInitialHiddenKickQuadraticLiteralLinearization target v a ex.1 ex.2 +
        sourceInitialHiddenKickQuadraticLiteralRemainder target v a ex.1 ex.2 := by
    funext ex
    exact sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_eq_literalLinearization_add
      target v a ex.1 ex.2 htarget hv
  have hEuclidean : Measurable (fun ex : NonAmplitudeEnvironment n r ×
      InitialAmplitudeEuclideanSpace n ↦
      sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a ex.1 ex.2) := by
    rw [hsplit]
    exact hlinear.add hremainder
  have hcoordinates :=
    (EuclideanSpace.equiv (Fin 5) ℝ).toContinuousLinearMap.continuous.measurable.comp hEuclidean
  rw [show (fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialHiddenKickQuadraticScoreFamily target v a ex.1 ex.2) =
      fun ex ↦ (EuclideanSpace.equiv (Fin 5) ℝ)
        (sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a ex.1 ex.2) by
    funext ex
    exact (EuclideanSpace.equiv (Fin 5) ℝ).apply_symm_apply
      (sourceInitialHiddenKickQuadraticScoreFamily target v a ex.1 ex.2)]
  change Measurable ((EuclideanSpace.equiv (Fin 5) ℝ) ∘
    fun ex : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n ↦
      sourceInitialHiddenKickQuadraticScoreFamilyEuclidean target v a ex.1 ex.2)
  exact hcoordinates

/-- The finite row Gram of the literal coefficient matrix. -/
def sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) : Matrix (Fin 5) (Fin 5) ℝ :=
  sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e *
    (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e).transpose

/-- The literal row Gram is by definition the product of the coefficient
matrix and its transpose. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_eq_matrix_mul_transpose
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) :
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e =
      sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e *
        (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e).transpose :=
  rfl

/-- Positivity of the literal row-Gram determinant gives maximal row rank
for the actual five-score coefficient matrix. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix_rank_eq_five_of_rowGram_det_pos
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r)
    (hdet : 0 < (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det) :
    (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e).rank = 5 := by
  have hne : (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det ≠ 0 :=
    ne_of_gt hdet
  have hgramrank :
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).rank = 5 := by
    simpa using Matrix.rank_of_det_ne_zero hne
  rw [sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_eq_matrix_mul_transpose,
    Matrix.rank_self_mul_transpose] at hgramrank
  exact hgramrank

/-- A positive literal row-Gram determinant makes the actual standardized
linearization onto its five-dimensional Euclidean target. -/
theorem surjective_sourceInitialHiddenKickQuadraticLiteralLinearization_of_rowGram_det_pos
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r)
    (hdet : 0 < (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det) :
    Function.Surjective (sourceInitialHiddenKickQuadraticLiteralLinearization target v a e) := by
  let C : Matrix (Fin 5) (Fin n) ℝ :=
    sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e
  have hrank : C.rank = 5 := by
    simpa only [C] using
      sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix_rank_eq_five_of_rowGram_det_pos
        target v a e hdet
  have htop : LinearMap.range (Matrix.toLin' C) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.toLin'_apply', Module.finrank_fin_fun]
    exact hrank
  have hsurj : Function.Surjective (Matrix.toLin' C) := LinearMap.range_eq_top.mp htop
  intro y
  obtain ⟨x, hx⟩ := hsurj ((EuclideanSpace.equiv (Fin 5) ℝ) y)
  refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm x, ?_⟩
  change (EuclideanSpace.equiv (Fin 5) ℝ).symm ((Matrix.toLin' C) x) = y
  rw [hx, (EuclideanSpace.equiv (Fin 5) ℝ).symm_apply_apply]

/-- A positive literal row-Gram determinant supplies pointwise positivity of
the fifth singular value of the covariance-scaled actual linearization.  It
does not supply a positive margin uniform in the environment. -/
theorem
    scaledLiteralLinearization_singularValue_four_pos_of_rowGram_det_pos
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r)
    (hdet : 0 < (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det) :
    0 < LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap) 4 := by
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range]
  have hsurj : Function.Surjective
      ((Real.sqrt (1 / 3 : ℝ) •
        sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap) := by
    have hscale : Real.sqrt (1 / 3 : ℝ) ≠ 0 := ne_of_gt (by positivity)
    intro y
    obtain ⟨x, hx⟩ :=
      surjective_sourceInitialHiddenKickQuadraticLiteralLinearization_of_rowGram_det_pos
        target v a e hdet y
    refine ⟨(Real.sqrt (1 / 3 : ℝ))⁻¹ • x, ?_⟩
    change Real.sqrt (1 / 3 : ℝ) •
      sourceInitialHiddenKickQuadraticLiteralLinearization target v a e
        ((Real.sqrt (1 / 3 : ℝ))⁻¹ • x) = y
    rw [map_smul, smul_smul, mul_inv_cancel₀ hscale, one_smul, hx]
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin]
  norm_num

/-- Each row-Gram entry of the literal coefficient matrix is measurable in
the exposed environment. -/
theorem measurable_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_apply
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Measurable target) (hv : ∀ j, Measurable (v j)) (i j : Fin 5) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e i j) := by
  unfold sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix]
  apply Finset.measurable_sum
  intro k _
  exact (measurable_const.mul
    (measurable_initialHiddenKickScoreLinearCoefficient target (v i) (a i) k htarget
      (hv i))).mul
    (measurable_const.mul
      (measurable_initialHiddenKickScoreLinearCoefficient target (v j) (a j) k htarget
        (hv j)))

/-- A measurable finite determinant event on which the literal coefficient
matrix has a specified row-Gram threshold. -/
def sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r) (delta : ℝ) :
    Set (NonAmplitudeEnvironment n r) :=
  {e | delta ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det}

/-- The literal row-Gram determinant is measurable in the exposed
environment. -/
theorem measurable_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_det
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Measurable target) (hv : ∀ j, Measurable (v j)) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det) := by
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro sigma _
  exact measurable_const.mul <|
    Finset.measurable_prod _ fun i _ ↦
      measurable_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_apply
        target v a htarget hv (sigma i) i

/-- Every fixed determinant threshold event for the literal linearization is
measurable.  Establishing a threshold with useful probability remains an
analytic finite-rank problem. -/
theorem measurableSet_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r) (delta : ℝ)
    (htarget : Measurable target) (hv : ∀ j, Measurable (v j)) :
    MeasurableSet
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent
        (n := n) (r := r) target v a delta) := by
  unfold sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent
  exact measurableSet_le measurable_const
    (measurable_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_det
      target v a htarget hv)

/-- The literal coefficient map instantiates the structural part of the
rank-five certificate as soon as separate analytic estimates supply a
uniform fifth singular-value margin and a quadratic-remainder tail. -/
noncomputable def hasSourceInitialHiddenKickQuadraticFiveRankCertificateOn_of_literalLinearization
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta : ℝ)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (good : NonAmplitudeEnvironment n r → Set (InitialAmplitudeEuclideanSpace n))
    (hremainder_bound : ∀ e ∈ E, ∀ xi ∈ good e,
      ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤ delta)
    (hgood_compl_measure_le : ∀ e ∈ E,
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        {z | initializationStandardizedOutputAmplitudeEuclideanVector n r z ∈ (good e)ᶜ} ≤
        ENNReal.ofReal eta)
    (hfifth_singular : ∀ e ∈ E, sigma ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap) 4) :
    HasSourceInitialHiddenKickQuadraticFiveRankCertificateOn n r target v a E sigma delta eta := by
  refine
    { linear := sourceInitialHiddenKickQuadraticLiteralLinearization target v a
      remainder := sourceInitialHiddenKickQuadraticLiteralRemainder target v a
      good := good
      split := ?_
      remainder_bound := hremainder_bound
      good_compl_measure_le := hgood_compl_measure_le
      fifth_singular := hfifth_singular }
  intro e he xi
  exact sourceInitialHiddenKickQuadraticScoreFamilyEuclidean_eq_literalLinearization_add
    target v a e xi htarget hv

end

end MMNNTrain
