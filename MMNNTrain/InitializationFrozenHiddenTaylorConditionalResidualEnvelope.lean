import MMNNTrain.InitializationFrozenHiddenTaylorConditionalResidualSectionFiveGram
import MMNNTrain.InitializationSourceOutputSecondMoment

/-!
An economical residual envelope on one frozen amplitude fibre.

The affine frozen residual section has a finite normalized sine synthesis as
its amplitude-linear part.  Its Hilbert--Schmidt mass is bounded directly by
the section envelope, so a second-moment Markov estimate supplies the required
conditional upper tail without coordinatewise amplitude truncation.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The coordinate second moment needed for a generic frozen finite-rank
Gaussian synthesis. -/
private theorem initialization_standardizedOutputAmplitude_integral_mul_generic
    (n r : ℕ) (hn : n ≠ 0) (k l : Fin n) :
    ∫ z, initializationStandardizedOutputAmplitudeVector n r z k *
        initializationStandardizedOutputAmplitudeVector n r z l
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      if k = l then (1 / 3 : ℝ) else 0 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun i z ↦ initializationStandardizedOutputAmplitudeVector n r z i
  have hX (i : Fin n) : MemLp (X i) 2 μ :=
    (initialization_standardizedOutputAmplitude_hasLaw n r hn i).hasGaussianLaw.memLp_two
  by_cases hkl : k = l
  · subst l
    rw [if_pos rfl, ← variance_of_integral_eq_zero
      (initialization_standardizedOutputAmplitude_hasLaw n r hn k).aemeasurable]
    · rw [(initialization_standardizedOutputAmplitude_hasLaw n r hn k).variance_eq,
        variance_id_gaussianReal]
      norm_num
    · simpa only [X, μ] using initialization_standardizedOutputAmplitude_mean n r hn k
  · rw [if_neg hkl]
    have hcov : cov[X k, X l; μ] = 0 :=
      (initialization_standardizedOutputAmplitude_iIndepFun n r).indepFun hkl |>.covariance_eq_zero
        (hX k) (hX l)
    rw [covariance_eq_sub (hX k) (hX l)] at hcov
    simpa only [X, μ, initialization_standardizedOutputAmplitude_mean] using hcov

/-- The exact second moment of a finite-dimensional Gaussian input through an
arbitrary continuous linear map. -/
theorem integral_norm_sq_continuousLinearMap_standardizedOutputAmplitude_eq
    {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hn : n ≠ 0) (T : InitialAmplitudeEuclideanSpace n →L[ℝ] F) :
    ∫ z, ‖T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2
      ∂(initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) =
      (1 / 3 : ℝ) * ∑ k : Fin n, ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X : Fin n → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun k z ↦ initializationStandardizedOutputAmplitudeVector n r z k
  let ξ : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  let f : Fin n → F := fun k ↦ T (EuclideanSpace.basisFun (Fin n) ℝ k)
  have hX (k : Fin n) : MemLp (X k) 2 μ :=
    (initialization_standardizedOutputAmplitude_hasLaw n r hn k).hasGaussianLaw.memLp_two
  have hrepresentation (z : InitializationCoordinate n r → ℝ) :
      T (ξ z) = ∑ k : Fin n, X k z • f k := by
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (ξ z)]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, X, ξ, f]
  have hnormsq (z : InitializationCoordinate n r → ℝ) :
      ‖T (ξ z)‖ ^ 2 = ∑ k : Fin n, ∑ l : Fin n,
        (X k z * X l z) * inner ℝ (f k) (f l) := by
    rw [hrepresentation, ← real_inner_self_eq_norm_sq]
    simp only [inner_sum_left, inner_sum_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  calc
    ∫ z, ‖T (ξ z)‖ ^ 2 ∂μ =
        ∫ z, ∑ k : Fin n, ∑ l : Fin n,
          (X k z * X l z) * inner ℝ (f k) (f l) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            exact hnormsq z
    _ = ∑ k : Fin n, ∑ l : Fin n,
        (∫ z, X k z * X l z ∂μ) * inner ℝ (f k) (f l) := by
          rw [integral_finsetSum Finset.univ]
          · apply Finset.sum_congr rfl
            intro k _
            rw [integral_finsetSum Finset.univ]
            · apply Finset.sum_congr rfl
              intro l _
              rw [integral_mul_const]
            · intro l _
              exact (hX k).integrable_mul (hX l) |>.mul_const _
          · intro k _
            exact Integrable.finset_sum fun l _ ↦
              (hX k).integrable_mul (hX l) |>.mul_const _
    _ = ∑ k : Fin n, (1 / 3 : ℝ) * inner ℝ (f k) (f k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_eq_single k]
          · rw [initialization_standardizedOutputAmplitude_integral_mul_generic n r hn k k]
            simp
          · intro l _ hne
            rw [initialization_standardizedOutputAmplitude_integral_mul_generic n r hn k l,
              if_neg hne]
            ring
          · simp
    _ = (1 / 3 : ℝ) * ∑ k : Fin n, ‖f k‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [real_inner_self_eq_norm_sq]
    _ = (1 / 3 : ℝ) * ∑ k : Fin n,
        ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 := by rfl

/-- A Hilbert--Schmidt bound gives the corresponding Markov tail under the
exact standardized amplitude law. -/
theorem measureReal_norm_continuousLinearMap_standardizedOutputAmplitude_ge_le
    {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (hn : n ≠ 0) (T : InitialAmplitudeEuclideanSpace n →L[ℝ] F) {S radius : ℝ}
    (hS : ∑ k : Fin n, ‖T (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ S)
    (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤ ‖T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤
      ((1 / 3 : ℝ) * S) / radius ^ 2 := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let energy : (InitializationCoordinate n r → ℝ) → ℝ := fun z ↦
    ‖T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ^ 2
  have henergy_nonneg : 0 ≤ᵐ[μ] energy :=
    Filter.Eventually.of_forall fun z ↦ sq_nonneg _
  have hGaussian : HasGaussianLaw
      (fun z ↦ T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) μ :=
    (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun T
  have henergy_integrable : Integrable energy μ := by
    simpa only [energy, μ] using
      (memLp_two_iff_integrable_sq_norm hGaussian.aemeasurable).mp hGaussian.memLp_two
  have hmoment : ∫ z, energy z ∂μ ≤ (1 / 3 : ℝ) * S := by
    rw [integral_norm_sq_continuousLinearMap_standardizedOutputAmplitude_eq hn]
    exact mul_le_mul_of_nonneg_left hS (by norm_num)
  have hmarkov : radius ^ 2 * μ.real {z | radius ^ 2 ≤ energy z} ≤ (1 / 3 : ℝ) * S := by
    calc
      radius ^ 2 * μ.real {z | radius ^ 2 ≤ energy z} ≤ ∫ z, energy z ∂μ :=
        mul_meas_ge_le_integral_of_nonneg henergy_nonneg henergy_integrable (radius ^ 2)
      _ ≤ (1 / 3 : ℝ) * S := hmoment
  have hsubset : {z | radius ≤
      ‖T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ⊆
      {z | radius ^ 2 ≤ energy z} := by
    intro z hz
    exact (sq_le_sq₀ hradius.le (norm_nonneg _)).mpr hz
  calc
    μ.real {z | radius ≤
      ‖T (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤
        μ.real {z | radius ^ 2 ≤ energy z} := measureReal_mono hsubset
    _ ≤ ((1 / 3 : ℝ) * S) / radius ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hradius)]
      simpa [mul_comm] using hmarkov

/-- A uniformly bounded section bounds the Hilbert--Schmidt mass of the
frozen residual's amplitude-linear synthesis. -/
theorem sum_norm_sq_frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap_basisFun_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v : ℝ → ℝ) (hv : Continuous v) {sectionCap : ℝ} (hsectionCap : 0 ≤ sectionCap)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ sectionCap) :
    ∑ k : Fin n,
      ‖frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
        (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤ sectionCap ^ 2 := by
  have hn_real : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hscale : ‖(Real.sqrt (n : ℝ))⁻¹‖ ^ 2 = (n : ℝ)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.2 hn_real)),
      inv_pow, Real.sq_sqrt hn_real.le]
  calc
    ∑ k : Fin n,
        ‖frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
          (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 =
        ∑ k : Fin n, (n : ℝ)⁻¹ *
          ‖frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [frozenResidualAmplitudeMap_basisFun, norm_smul, mul_pow, hscale]
    _ ≤ ∑ _k : Fin n, (n : ℝ)⁻¹ * sectionCap ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) hsectionCap).mpr
          (frozenHiddenTaylorConditionalSineSectionL2_norm_le_of_bound n r M e v hv
            hsectionCap hsection k)) (by positivity)
    _ = sectionCap ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- The frozen residual pointwise bound only needs the target cap on the
normalized source interval. -/
theorem abs_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual_le_of_bounds_on_Icc
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) {biasCap targetCap amplitudeCap : ℝ}
    (hbiasCap : 0 ≤ biasCap) (htargetCap : 0 ≤ targetCap) (hamplitudeCap : 0 ≤ amplitudeCap)
    (hbias : |outerWeightMatrixEnvironmentOutputBias n r e| ≤ biasCap)
    (htarget : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |target x| ≤ targetCap)
    (hamplitude : ∀ k, |outerWeightMatrixEnvironmentOutputAmplitude n r e k| ≤ amplitudeCap)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x| ≤
      biasCap + targetCap + (n : ℝ) * amplitudeCap := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
  calc
    |outerWeightMatrixEnvironmentOutputBias n r e - target x +
        ∑ k, outerWeightMatrixEnvironmentOutputAmplitude n r e k *
          outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| ≤
        |outerWeightMatrixEnvironmentOutputBias n r e - target x| +
          |∑ k, outerWeightMatrixEnvironmentOutputAmplitude n r e k *
            outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| :=
      abs_add_le _ _
    _ ≤ (|outerWeightMatrixEnvironmentOutputBias n r e| + |target x|) +
          ∑ k, |outerWeightMatrixEnvironmentOutputAmplitude n r e k *
            outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| := by
      exact add_le_add (abs_sub_le _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = |outerWeightMatrixEnvironmentOutputBias n r e| + |target x| +
          ∑ k, |outerWeightMatrixEnvironmentOutputAmplitude n r e k| *
            |outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| := by
      simp only [abs_mul]
      ring
    _ ≤ biasCap + targetCap + ∑ _k : Fin n, amplitudeCap := by
      apply add_le_add
      · exact add_le_add hbias (htarget x hx)
      · apply Finset.sum_le_sum
        intro k _
        have hsine : |outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| ≤
            1 := by
          unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature
          exact Real.abs_sin_le_one _
        calc
          |outerWeightMatrixEnvironmentOutputAmplitude n r e k| *
              |outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M e A k x| ≤
              amplitudeCap * 1 :=
            mul_le_mul (hamplitude k) hsine (abs_nonneg _) hamplitudeCap
          _ = amplitudeCap := by ring
    _ = biasCap + targetCap + (n : ℝ) * amplitudeCap := by simp

/-- The normalized `L²` residual-section envelope only needs target control
on the support of the normalized source measure. -/
theorem norm_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_le_of_bounds_on_Icc
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (htargetCont : Continuous target) (hvCont : Continuous v)
    {biasCap targetCap amplitudeCap sectionCap : ℝ}
    (hbiasCap : 0 ≤ biasCap) (htargetCap : 0 ≤ targetCap) (hamplitudeCap : 0 ≤ amplitudeCap)
    (hsectionCap : 0 ≤ sectionCap)
    (hbias : |outerWeightMatrixEnvironmentOutputBias n r e| ≤ biasCap)
    (htarget : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |target x| ≤ targetCap)
    (hamplitude : ∀ k, |outerWeightMatrixEnvironmentOutputAmplitude n r e k| ≤ amplitudeCap)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ sectionCap) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target v
      htargetCont hvCont‖ ≤
      (biasCap + targetCap + (n : ℝ) * amplitudeCap) * sectionCap := by
  let hmem := outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection_memLpTwo
    n r M e A htargetCont hvCont
  have hresidualCap : 0 ≤ biasCap + targetCap + (n : ℝ) * amplitudeCap := by
    positivity
  have hbound : 0 ≤ (biasCap + targetCap + (n : ℝ) * amplitudeCap) * sectionCap :=
    mul_nonneg hresidualCap hsectionCap
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hIcc : ∀ᵐ x ∂normalizedIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (1 / 2 : ENNReal)
  change ‖hmem.toLp (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
    n r M e A target v)‖ ≤ _
  refine (Lp.norm_le_of_ae_bound (f := hmem.toLp
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection n r M e A target v))
    hbound ?_).trans_eq ?_
  · filter_upwards [hmem.coeFn_toLp, hIcc] with x hLp hx
    rw [hLp, Real.norm_eq_abs]
    unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
    rw [abs_mul]
    exact mul_le_mul
      (abs_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual_le_of_bounds_on_Icc
        n r M e A target hbiasCap htargetCap hamplitudeCap hbias htarget hamplitude x hx)
      (hsection x hx) (abs_nonneg _) hresidualCap
  · have hmass : measureUnivNNReal normalizedIntervalMeasure = 1 := by
      change (normalizedIntervalMeasure Set.univ).toNNReal = 1
      rw [normalizedIntervalMeasure_univ]
      norm_num
    simp [hmass]

/-- The zero-amplitude frozen residual offset is bounded by the deterministic
output-bias, target, and section envelopes of its non-amplitude fibre. -/
theorem norm_frozenHiddenTaylorConditionalResidualSectionL2_zero_le_of_bounds
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    {biasCap targetCap sectionCap : ℝ}
    (hbiasCap : 0 ≤ biasCap) (htargetCap : 0 ≤ targetCap) (hsectionCap : 0 ≤ sectionCap)
    (hbias : |outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))| ≤ biasCap)
    (htargetBound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |target x| ≤ targetCap)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ sectionCap) :
    ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target v htarget hv‖ ≤
      (biasCap + targetCap) * sectionCap := by
  have hphysical :
      physicalInitialAmplitudeOfEuclidean (0 : InitialAmplitudeEuclideanSpace n) = 0 := by
    funext k
    unfold physicalInitialAmplitudeOfEuclidean
    simp
  have hlift : nonAmplitudeEnvironmentAmplitudeLift n r e
      (physicalInitialAmplitudeOfEuclidean (0 : InitialAmplitudeEuclideanSpace n)) =
      nonAmplitudeEnvironmentLift n r e := by
    rw [hphysical]
    funext c
    cases c <;> simp [nonAmplitudeEnvironmentAmplitudeLift, nonAmplitudeEnvironmentLift]
  unfold frozenHiddenTaylorConditionalResidualSectionL2
  rw [hlift]
  simpa only [mul_zero, add_zero] using
    norm_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_le_of_bounds_on_Icc
      n r M (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) target v htarget hv
      hbiasCap htargetCap (by norm_num) hsectionCap hbias htargetBound
      (fun _ ↦ by simp) hsection

/-- Under a bounded section and offset, the literal frozen residual section
has a dimension-free conditional Markov envelope. -/
theorem measure_map_frozenHiddenTaylorConditionalResidualSectionL2_norm_ge_le_of_sectionBound
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    {sectionCap offsetCap radius : ℝ} (hsectionCap : 0 ≤ sectionCap)
    (hsection : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |v x| ≤ sectionCap)
    (hoffset : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e 0 target v htarget hv‖ ≤
      offsetCap) (hradius : 0 < radius) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | offsetCap + radius ≤
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖} ≤
      ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / radius ^ 2) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let L : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap n r M e v hv
  have hsublevel :
      {xi | offsetCap + radius ≤
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖} ⊆
      {xi | radius ≤ ‖L xi‖} := by
    intro xi hxi
    have hfield := frozenHiddenTaylorConditionalResidualSectionL2_eq_offset_add_amplitudeLinearMap
      hn e xi target v htarget hv
    have hupper :
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ≤
          offsetCap + ‖L xi‖ := by
      rw [hfield]
      exact (norm_add_le _ _).trans (add_le_add_right hoffset _)
    linarith
  have hlinear :
      ((μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r)))
        {xi | radius ≤ ‖L xi‖} ≤
        ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / radius ^ 2) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [map_measureReal_apply
      (measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r)
      (measurableSet_le measurable_const L.continuous.norm.measurable)]
    exact measureReal_norm_continuousLinearMap_standardizedOutputAmplitude_ge_le
      hn L (sum_norm_sq_frozenHiddenTaylorConditionalResidualSectionAmplitudeLinearMap_basisFun_le
        hn e v hv hsectionCap hsection) hradius
  calc
    ((μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | offsetCap + radius ≤
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖}) ≤
        (μ.map (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi | radius ≤ ‖L xi‖} := measure_mono hsublevel
    _ ≤ ENNReal.ofReal (((1 / 3 : ℝ) * sectionCap ^ 2) / radius ^ 2) := hlinear

end

end MMNNTrain
