import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickActualFeatureMap
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickStrictReferenceCovarianceMargin
import MMNNTrain.Model.Operators.EmpiricalPopulationRidgeOrder
import MMNNTrain.Model.Operators.FiniteRankCovarianceRidgeEnergy
import MMNNTrain.Model.Operators.PositiveRidgeFiniteRankBridge
import MMNNTrain.Initialization.EntryKick.PopulationGaussian.InitializationPostKickPopulationGaussianConcreteTargetParametrixCalibration

/-!
The exact ridge comparison from a strict frozen reference to the literal
post-first-kick covariance.

The shell covariance comparison already present in a strict-reference
condition is enough to order the two positive ridge resolvents.  Thus a
target reconstruction for the reference covariance transfers directly to the
actual post-kick covariance.  This is deterministic finite-rank algebra: it
does not construct the required frozen-high target parametrix or estimate its
failure probability.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The finite source feature map selected by a strict-reference condition at
one literal initialization sample. -/
noncomputable def initializationPostFirstKickStrictReferenceFeatureMapAt
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  condition.referenceFeatureMap (nonAmplitudeEnvironmentTuple n r z)
    ((sourceActualCompressionStrictHighProjectionMatrix (M := M)
      (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z))

/-- Its finite-source covariance is the reference covariance previously
selected at that sample. -/
theorem finiteSourceFeatureCovariance_initializationPostFirstKickStrictReferenceFeatureMapAt
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (z : InitializationCoordinate n r → ℝ) :
    finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z) =
      initializationPostFirstKickStrictReferenceCovarianceAt condition z :=
  rfl

/-- On its stated shell, the literal post-kick and selected finite-source
covariances have the exact error bound furnished by the condition. -/
theorem InitializationPostFirstKickStrictReferenceCondition.covarianceApproximation_featureMapAt
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell) :
    ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) -
      finiteSourceFeatureCovariance
        (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)‖ ≤
      covarianceError := by
  rw [finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
    target hn]
  exact condition.covarianceApproximation_on hz

/-- The concrete hard-cutoff population parametrix reconstructs every target
direction through the selected strict-reference covariance, provided the
literal finite covariance is close to the population operator.  The remainder
records separately the population defect, the finite-to-population action
error on the parametrix, and the strict-reference covariance error.  This is a
target-space reconstruction, not yet a reconstruction of the full first-step
residual. -/
theorem InitializationPostFirstKickStrictReferenceCondition.targetParametrix_reconstruction
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hr : r ≠ 0) (expansion : ℝ)
    {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale) (hd : 0 ≤ d)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (populationError : ℝ)
    (hpopulationError : ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤
          populationError)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ∃ h remainder : Lp ℝ 2 normalizedIntervalMeasure,
      f = initializationPostFirstKickStrictReferenceCovarianceAt condition z h + remainder ∧
      ‖h‖ ≤ target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
          hr expansion hlower hupper hscale hd hzLower hzUpper * ‖f‖ ∧
      ‖remainder‖ ≤
        (target.initializationPostFirstKickTargetHardCutoffDefectConstant
            hr expansion hlower hupper hscale hd hzLower hzUpper +
          (populationError + covarianceError) *
            target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
              hr expansion hlower hupper hscale hd hzLower hzUpper) * ‖f‖ := by
  let population := postKickPopulationGaussianCovarianceOperator hr
    (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)
  let actual := finiteSourceFeatureCovariance
    (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z)
  let reference := initializationPostFirstKickStrictReferenceCovarianceAt condition z
  let Q := target.initializationPostFirstKickTargetHardCutoffParametrixOperator
    hr expansion hlower hupper hscale hd hzLower hzUpper
  let ε := target.initializationPostFirstKickTargetHardCutoffDefectConstant
    hr expansion hlower hupper hscale hd hzLower hzUpper
  let B := target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
    hr expansion hlower hupper hscale hd hzLower hzUpper
  let h := Q f
  let remainder := f - reference h
  have hpopErr : 0 ≤ populationError := (norm_nonneg _).trans hpopulationError
  have hcovErr : 0 ≤ covarianceError := by
    have h := condition.covarianceApproximation_featureMapAt hn hz
    exact (norm_nonneg _).trans h
  have hactualRef : ‖actual - reference‖ ≤ covarianceError := by
    simpa only [actual, reference,
      finiteSourceFeatureCovariance_initializationPostFirstKickOutputFeatureEuclideanSynthesis
        target hn,
      finiteSourceFeatureCovariance_initializationPostFirstKickStrictReferenceFeatureMapAt]
        using condition.covarianceApproximation_featureMapAt hn hz
  have hpop : ‖actual - population‖ ≤ populationError := by
    simpa only [actual, population] using hpopulationError
  have hparamNorm : ‖h‖ ≤ B * ‖f‖ := by
    simpa only [h, Q, B] using
      target.norm_initializationPostFirstKick_targetHardCutoffParametrix_le
        hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy f hf
  have hdefect : ‖f - population h‖ ≤ ε * ‖f‖ := by
    rcases target.exists_centeredTargetL2Synthesis_eq_of_mem hf with ⟨a, b, hab⟩
    subst f
    dsimp only [h, Q, population]
    rw [target.initializationPostFirstKickTargetHardCutoffParametrixOperator_synthesis
      hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy.ne']
    rw [← target.affineTargetL2_sub_cosine_synthesis]
    rw [← initializationPostFirstKickAffineTargetHardCutoffDefectL2_eq_operatorDefect
      hr target expansion hlower hupper hscale hd hzLower hzUpper]
    simpa only [ε, target.affineTargetL2_sub_cosine_synthesis] using
      target.norm_initializationPostFirstKick_targetHardCutoffDefect_le
        hr expansion hlower hupper hscale hd hzLower hzUpper hcenteredEnergy
        (a := a) (b := b)
  have hpopAction : ‖(population - actual) h‖ ≤ populationError * ‖h‖ := by
    calc
      ‖(population - actual) h‖ ≤ ‖population - actual‖ * ‖h‖ :=
        (population - actual).le_opNorm h
      _ = ‖actual - population‖ * ‖h‖ := by rw [norm_sub_rev]
      _ ≤ populationError * ‖h‖ :=
        mul_le_mul_of_nonneg_right hpop (norm_nonneg _)
  have hrefAction : ‖(actual - reference) h‖ ≤ covarianceError * ‖h‖ := by
    calc
      ‖(actual - reference) h‖ ≤ ‖actual - reference‖ * ‖h‖ :=
        (actual - reference).le_opNorm h
      _ ≤ covarianceError * ‖h‖ :=
        mul_le_mul_of_nonneg_right hactualRef (norm_nonneg _)
  refine ⟨h, remainder, ?_, ?_, ?_⟩
  · dsimp only [remainder, h, reference]
    abel
  · exact hparamNorm
  · have hdecomp : remainder = (f - population h) + (population - actual) h +
        (actual - reference) h := by
      dsimp only [remainder]
      simp only [sub_apply]
      abel
    rw [hdecomp]
    calc
      ‖(f - population h) + (population - actual) h + (actual - reference) h‖ ≤
          ‖(f - population h) + (population - actual) h‖ + ‖(actual - reference) h‖ :=
        norm_add_le _ _
      _ ≤ ‖f - population h‖ + ‖(population - actual) h‖ +
          ‖(actual - reference) h‖ := by
        nlinarith [norm_add_le (f - population h) ((population - actual) h)]
      _ ≤ ε * ‖f‖ + populationError * ‖h‖ + covarianceError * ‖h‖ := by
        nlinarith [hdefect, hpopAction, hrefAction]
      _ ≤ ε * ‖f‖ + populationError * (B * ‖f‖) +
          covarianceError * (B * ‖f‖) := by
        nlinarith [mul_le_mul_of_nonneg_left hparamNorm hpopErr,
          mul_le_mul_of_nonneg_left hparamNorm hcovErr]
      _ = (ε + (populationError + covarianceError) * B) * ‖f‖ := by ring

/-- A strict-reference covariance comparison of size at most `mu / 2`
orders the literal post-kick ridge resolvent by the half-ridge resolvent of
the selected reference feature map. -/
theorem InitializationPostFirstKickStrictReferenceCondition.outputRidgeResolvent_quadratic_le_referenceHalf
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ
        (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu f) f ≤
      inner ℝ
        (finiteRankCovarianceResolvent
          (initializationPostFirstKickStrictReferenceFeatureMapAt condition z)
          (mu / 2) (by linarith) f) f := by
  let actual := initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
  let reference := initializationPostFirstKickStrictReferenceFeatureMapAt condition z
  have hhalf : 0 < mu / 2 := by linarith
  have herror : ‖finiteSourceFeatureCovariance actual -
      finiteSourceFeatureCovariance reference‖ ≤ covarianceError := by
    simpa only [actual, reference] using
      condition.covarianceApproximation_featureMapAt hn hz
  change inner ℝ (finiteRankCovarianceResolvent actual mu hmu f) f ≤
    inner ℝ (finiteRankCovarianceResolvent reference (mu / 2) hhalf f) f
  apply empirical_resolvent_quadratic_order_of_shift_order
    (finiteRankCovarianceShift reference (mu / 2))
    (finiteRankCovarianceShift actual mu)
    (finiteRankCovarianceResolvent reference (mu / 2) hhalf)
    (finiteRankCovarianceResolvent actual mu hmu)
  · exact finiteRankCovarianceShift_isSelfAdjoint reference (mu / 2)
  · intro u
    exact (mul_nonneg hhalf.le (sq_nonneg _)).trans
      (finiteRankCovarianceShift_quadratic_lower reference (mu / 2) u)
  · intro u
    simpa only [finiteRankCovarianceShift, finiteSourceFeatureCovariance, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] using
      quadratic_ridge_shift_order_of_opNorm_sub_le
        (finiteSourceFeatureCovariance actual) (finiteSourceFeatureCovariance reference)
        herror hsmall u
  · exact finiteRankCovarianceShift_mul_resolvent reference hhalf
  · exact finiteRankCovarianceShift_mul_resolvent actual hmu

/-- A concrete target reconstruction by the selected strict reference bounds
the literal post-kick ridge energy.  The reconstruction is exactly the
remaining population-parametrix input from the manuscript. -/
theorem InitializationPostFirstKickStrictReferenceCondition.outputRidgeResolvent_quadratic_le_of_reference_reconstruction
    {n r : ℕ} {shell : Set (InitializationCoordinate n r → ℝ)}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      (n := n) (r := r)
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hsmall : covarianceError ≤ mu / 2)
    (v h remainder : Lp ℝ 2 normalizedIntervalMeasure)
    (hreconstruct : v = initializationPostFirstKickStrictReferenceCovarianceAt condition z h +
      remainder) :
    mu * inner ℝ
        (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu v)
        v ≤ 2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := by
  let reference := initializationPostFirstKickStrictReferenceFeatureMapAt condition z
  have hhalf : 0 < mu / 2 := by linarith
  have hreconstruct' : v = reference (ContinuousLinearMap.adjoint reference h) + remainder := by
    simpa only [reference, initializationPostFirstKickStrictReferenceFeatureMapAt,
      initializationPostFirstKickStrictReferenceCovarianceAt,
      finiteSourceFeatureCovariance, ContinuousLinearMap.comp_apply] using hreconstruct
  calc
    mu * inner ℝ
        (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu v)
        v ≤ mu * inner ℝ (finiteRankCovarianceResolvent reference (mu / 2) hhalf v) v := by
      exact mul_le_mul_of_nonneg_left
        (condition.outputRidgeResolvent_quadratic_le_referenceHalf hn hz hsmall v) hmu.le
    _ ≤ 2 * mu * ‖h‖ * (‖v‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 :=
      finiteRankCovarianceHalfRidgeResolvent_quadratic_le_of_reconstruction
        reference hmu v h remainder hreconstruct'

/-- The concrete population parametrix bounds the literal post-kick ridge
energy on the target subspace.  This is the deterministic target-ridge part
of the entry argument; applying it to the full post-kick residual still
requires control of the adaptive field and update terms. -/
theorem
    InitializationPostFirstKickStrictReferenceCondition.outputRidgeQuadratic_le_targetParametrix
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hr : r ≠ 0) (expansion : ℝ)
    {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale) (hd : 0 ≤ d)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (populationError : ℝ)
    (hpopulationError : ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤
          populationError)
    (hsmall : covarianceError ≤ mu / 2)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    mu * inner ℝ
        (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu f)
        f ≤
      2 * mu *
          (target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
            hr expansion hlower hupper hscale hd hzLower hzUpper * ‖f‖) *
          ((1 + (target.initializationPostFirstKickTargetHardCutoffDefectConstant
              hr expansion hlower hupper hscale hd hzLower hzUpper +
            (populationError + covarianceError) *
              target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
                hr expansion hlower hupper hscale hd hzLower hzUpper)) * ‖f‖) +
        4 * ((target.initializationPostFirstKickTargetHardCutoffDefectConstant
              hr expansion hlower hupper hscale hd hzLower hzUpper +
            (populationError + covarianceError) *
              target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
                hr expansion hlower hupper hscale hd hzLower hzUpper) * ‖f‖) ^ 2 := by
  let ε := target.initializationPostFirstKickTargetHardCutoffDefectConstant
    hr expansion hlower hupper hscale hd hzLower hzUpper
  let B := target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
    hr expansion hlower hupper hscale hd hzLower hzUpper
  let E := ε + (populationError + covarianceError) * B
  have hB : 0 ≤ B := by
    dsimp only [B,
      RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffParametrixNormConstant]
    positivity
  have hε : 0 ≤ ε := by
    dsimp only [ε, RealTrigPolynomial.initializationPostFirstKickTargetHardCutoffDefectConstant]
    positivity
  have hpopErr : 0 ≤ populationError := (norm_nonneg _).trans hpopulationError
  have hcovErr : 0 ≤ covarianceError := by
    have h := condition.covarianceApproximation_featureMapAt hn hz
    exact (norm_nonneg _).trans h
  have hE : 0 ≤ E := by
    dsimp only [E]
    positivity
  obtain ⟨h, remainder, hreconstruct, hnorm, hrem⟩ :=
    condition.targetParametrix_reconstruction hn hr expansion hlower hupper hscale hd hz
      hzLower hzUpper hcenteredEnergy populationError hpopulationError f hf
  have hremBound : ‖remainder‖ ≤ E * ‖f‖ := by
    simpa only [E, ε, B] using hrem
  have hsum : ‖f‖ + ‖remainder‖ ≤ (1 + E) * ‖f‖ := by
    calc
      ‖f‖ + ‖remainder‖ ≤ ‖f‖ + E * ‖f‖ := add_le_add_right hremBound _
      _ = (1 + E) * ‖f‖ := by ring
  have hproduct : ‖h‖ * (‖f‖ + ‖remainder‖) ≤
      (B * ‖f‖) * ((1 + E) * ‖f‖) := by
    calc
      ‖h‖ * (‖f‖ + ‖remainder‖) ≤
          (B * ‖f‖) * (‖f‖ + ‖remainder‖) :=
        mul_le_mul_of_nonneg_right hnorm (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (B * ‖f‖) * ((1 + E) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hB (norm_nonneg _))
  have hfirst : 2 * mu * ‖h‖ * (‖f‖ + ‖remainder‖) ≤
      2 * mu * (B * ‖f‖) * ((1 + E) * ‖f‖) := by
    calc
      2 * mu * ‖h‖ * (‖f‖ + ‖remainder‖) =
          (2 * mu) * (‖h‖ * (‖f‖ + ‖remainder‖)) := by ring
      _ ≤ (2 * mu) * ((B * ‖f‖) * ((1 + E) * ‖f‖)) :=
        mul_le_mul_of_nonneg_left hproduct (by positivity)
      _ = 2 * mu * (B * ‖f‖) * ((1 + E) * ‖f‖) := by ring
  have hremSq : ‖remainder‖ ^ 2 ≤ (E * ‖f‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hE (norm_nonneg _))).mpr hremBound
  have hbound := condition.outputRidgeResolvent_quadratic_le_of_reference_reconstruction
    hn hz hsmall f h remainder hreconstruct
  calc
    mu * inner ℝ
        (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu f)
        f ≤ 2 * mu * ‖h‖ * (‖f‖ + ‖remainder‖) + 4 * ‖remainder‖ ^ 2 := hbound
    _ ≤ 2 * mu * (B * ‖f‖) * ((1 + E) * ‖f‖) + 4 * (E * ‖f‖) ^ 2 := by
      exact add_le_add hfirst (mul_le_mul_of_nonneg_left hremSq (by norm_num))
    _ = _ := by dsimp only [E, ε, B]

/-- The target-parametrix ridge estimate also bounds the squared rational
low-filter norm, via the standard finite-rank ridge functional calculus. -/
theorem
    InitializationPostFirstKickStrictReferenceCondition.outputRidgeLowFilter_sq_le_targetParametrix
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (hr : r ≠ 0) (expansion : ℝ)
    {lower upper scale d : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (hscale : 0 < scale) (hd : 0 ≤ d)
    {z : InitializationCoordinate n r → ℝ} (hz : z ∈ shell)
    (hzLower : z ∈ initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
      n r target expansion lower)
    (hzUpper : z ∈ initializationPostFirstKickCompactifiedChordUniformNormUpperEvent
      n r target expansion upper)
    (hcenteredEnergy : 0 < target.centeredTargetL2Energy)
    (populationError : ℝ)
    (hpopulationError : ‖finiteSourceFeatureCovariance
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) -
      postKickPopulationGaussianCovarianceOperator hr
        (initializationPostFirstKickHiddenCurveContinuousMap target expansion z)‖ ≤
          populationError)
    (hsmall : covarianceError ≤ mu / 2)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    ‖finiteRankCovarianceRidgeLowFilter
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) hmu f‖ ^ 2 ≤
      2 * mu *
          (target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
            hr expansion hlower hupper hscale hd hzLower hzUpper * ‖f‖) *
          ((1 + (target.initializationPostFirstKickTargetHardCutoffDefectConstant
              hr expansion hlower hupper hscale hd hzLower hzUpper +
            (populationError + covarianceError) *
              target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
                hr expansion hlower hupper hscale hd hzLower hzUpper)) * ‖f‖) +
        4 * ((target.initializationPostFirstKickTargetHardCutoffDefectConstant
              hr expansion hlower hupper hscale hd hzLower hzUpper +
            (populationError + covarianceError) *
              target.initializationPostFirstKickTargetHardCutoffParametrixNormConstant
                hr expansion hlower hupper hscale hd hzLower hzUpper) * ‖f‖) ^ 2 := by
  calc
    ‖finiteRankCovarianceRidgeLowFilter
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) hmu f‖ ^ 2 ≤
        mu * inner ℝ
          (initializationPostFirstKickOutputFeatureCovarianceRidgeResolvent target eta z mu hmu f)
          f :=
      sq_norm_finiteRankCovarianceRidgeLowFilter_le_resolvent_quadratic
        (initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z) hmu f
    _ ≤ _ :=
      condition.outputRidgeQuadratic_le_targetParametrix
        hn hr expansion hlower hupper hscale hd hz hzLower hzUpper hcenteredEnergy
        populationError hpopulationError hsmall f hf

end

end MMNNTrain
