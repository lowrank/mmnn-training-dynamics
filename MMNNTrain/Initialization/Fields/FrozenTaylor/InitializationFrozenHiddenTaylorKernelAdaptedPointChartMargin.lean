import MMNNTrain.Model.MathematicalAdapters.CompactifiedChordFiniteGrid
import MMNNTrain.Model.Operators.InnerKernelCrossBounds
import MMNNTrain.Initialization.Fields.Score.InitializationExactScoreProjectionMeasurability
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineKernelAdaptedQuantitativeMargin
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedCompactSectionPerturbation
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorKernelAdaptedGeneralWidthReferenceComparison
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorScaledFactorialActualSectionComparison
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineImageReferenceGoodEventTail
import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureLimitSectionNorm
import MMNNTrain.Paper.SurrogateFiveNondegeneracy

/-!
# Actual point-chart margin for the kernel-adapted five-row Gram

This is the point-chart counterpart of the compactified-chord actual-section
transfer.  It uses the uniform square point-kernel tail, retains its literal
`1 / n` bias term, and promotes finite reference comparisons to the full point
chart by the actual kernel's source-variable Lipschitz bound.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The literal initialized point-kernel section, restricted to the source
interval and represented by its canonical zero-amplitude environment. -/
def nonAmplitudeEnvironmentPointKernelCompactSection
    (n r : ℕ) (x : ℝ) (e : NonAmplitudeEnvironment n r) :
    C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun y ↦ innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x y,
    (continuous_innerKernel_right (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x).comp
      continuous_subtype_val⟩

theorem norm_nonAmplitudeEnvironmentPointKernelCompactSection_le_two
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (x : ℝ) :
    ‖nonAmplitudeEnvironmentPointKernelCompactSection n r x e‖ ≤ 2 := by
  apply (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 2)).2
  intro y
  rw [Real.norm_eq_abs]
  exact abs_innerKernel_le_two (nonAmplitudeEnvironmentZeroAmplitudeFixed e)
    (Nat.pos_of_ne_zero hn) x y

/-- The literal point section inherits the `1 / n` bias in the uniform
point-kernel approximation; it is not the centered finite feature section. -/
theorem norm_nonAmplitudeEnvironmentPointKernelCompactSection_sub_limit_le_of_not_mem
    {n r N : ℕ} (hn : n ≠ 0) (hN : 0 < N) (xEpsilon : ℝ) (hε : 0 ≤ xEpsilon)
    (z : InitializationCoordinate n r → ℝ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hgood : z ∉ initializationPointKernelSquareUniformTailEvent n r N xEpsilon) :
    ‖nonAmplitudeEnvironmentPointKernelCompactSection n r x
        (nonAmplitudeEnvironmentTuple n r z) -
      uniformSineFeatureLimitPointCompactSection x‖ ≤
      xEpsilon + 8 / (N : ℝ) + 1 / (n : ℝ) := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let v := nonAmplitudeEnvironmentPointKernelCompactSection n r x e
  let w := uniformSineFeatureLimitPointCompactSection x
  have hnonneg : 0 ≤ xEpsilon + 8 / (N : ℝ) + 1 / (n : ℝ) := by
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
    positivity
  apply (ContinuousMap.norm_le _ hnonneg).2
  intro y
  rw [Real.norm_eq_abs]
  have hrawKernel : innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x y =
      innerKernel (fixedParametersOfUniformFixedBlock (r := r)
        (initializationUniformFixedBlock n r z)) x y := by
    have hkernel : innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x y =
        innerKernel (decodeInitialization z).1 x y := by
      rw [← nonAmplitudeEnvironmentAmplitudeLift_reconstruct z]
      exact (innerKernel_nonAmplitudeEnvironmentAmplitudeLift_eq_zero e
        (initializationOutputAmplitudeVector n r z) x y).symm
    rw [hkernel]
    simp [innerKernel, innerKernelNumerator, innerFeature,
      fixedParametersOfUniformFixedBlock, initializationUniformFixedBlock,
      decodeInitialization]
  have hnot : ¬ xEpsilon + 8 / (N : ℝ) ≤
      |innerKernel (fixedParametersOfUniformFixedBlock (r := r)
          (initializationUniformFixedBlock n r z)) x y -
        (n : ℝ)⁻¹ - uniformSineFeatureInner x y| := by
    intro hbad
    exact hgood ⟨x, hx, y, y.property, hbad⟩
  have hcentered : |innerKernel (fixedParametersOfUniformFixedBlock (r := r)
      (initializationUniformFixedBlock n r z)) x y -
      (n : ℝ)⁻¹ - uniformSineFeatureInner x y| ≤ xEpsilon + 8 / (N : ℝ) :=
    (lt_of_not_ge hnot).le
  change |innerKernel (nonAmplitudeEnvironmentZeroAmplitudeFixed e) x y -
      uniformSineFeatureLimitPointCompactSection x y| ≤ _
  rw [uniformSineFeatureLimitPointCompactSection]
  rw [hrawKernel]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    |innerKernel (fixedParametersOfUniformFixedBlock (r := r)
        (initializationUniformFixedBlock n r z)) x y - uniformSineFeatureInner x y| =
      |(innerKernel (fixedParametersOfUniformFixedBlock (r := r)
          (initializationUniformFixedBlock n r z)) x y - (n : ℝ)⁻¹ -
          uniformSineFeatureInner x y + (n : ℝ)⁻¹)| := by congr 1 <;> ring
    _ ≤ xEpsilon + 8 / (N : ℝ) + 1 / (n : ℝ) := by
      calc
        _ ≤ |innerKernel (fixedParametersOfUniformFixedBlock (r := r)
              (initializationUniformFixedBlock n r z)) x y - (n : ℝ)⁻¹ -
              uniformSineFeatureInner x y| + |(n : ℝ)⁻¹| := abs_add_le _ _
        _ ≤ xEpsilon + 8 / (N : ℝ) + 1 / (n : ℝ) := by
          rw [abs_of_pos (inv_pos.mpr hnpos), ← one_div]
          rw [← one_div] at hcentered
          linarith [hcentered]

/-- Two literal point sections differ by at most the endpoint distance on
unit-frequency support. -/
theorem norm_nonAmplitudeEnvironmentPointKernelCompactSection_sub_le_of_mem
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (x x' : ℝ) :
    ‖nonAmplitudeEnvironmentPointKernelCompactSection n r x e -
        nonAmplitudeEnvironmentPointKernelCompactSection n r x' e‖ ≤ |x - x'| := by
  have hfrequency : ∀ j : Fin n,
      |(nonAmplitudeEnvironmentZeroAmplitudeFixed e).innerFrequency j| ≤ 1 := by
    intro j
    have h := decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent
      (nonAmplitudeEnvironmentLift n r e) (by
        change nonAmplitudeEnvironmentLift n r e ∈ allInnerFrequencyUnitEvent n r at he
        exact he) j
    have hfreq : (nonAmplitudeEnvironmentZeroAmplitudeFixed e).innerFrequency j =
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1.innerFrequency j := by
      simp [nonAmplitudeEnvironmentZeroAmplitudeFixed, nonAmplitudeEnvironmentAmplitudeLift,
        nonAmplitudeEnvironmentLift, decodeInitialization, initializationOutputAmplitudeCoordinates]
    rw [hfreq]
    exact h
  apply (ContinuousMap.norm_le _ (abs_nonneg _)).2
  intro y
  rw [Real.norm_eq_abs]
  exact abs_innerKernel_sub_left_le_of_abs_innerFrequency_le_one
    (nonAmplitudeEnvironmentZeroAmplitudeFixed e) (Nat.pos_of_ne_zero hn)
    x x' y hfrequency

/-- A section perturbation with the literal point-section norm cap `2` costs
at most its uniform error in every normalized adapted-Gram entry when the
comparison section has norm at most one. -/
private theorem abs_third_inner_contraction_sub_le_three_mul_div_three
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : E →L[ℝ] E) (hK : ‖K‖ ≤ 1)
    (a a' b b' : E) {delta : ℝ} (hdelta : 0 ≤ delta)
    (ha : ‖a‖ ≤ 2) (hb' : ‖b'‖ ≤ 1)
    (haa' : ‖a - a'‖ ≤ delta) (hbb' : ‖b - b'‖ ≤ delta) :
    |(1 / 3 : ℝ) * inner ℝ (K a) b - (1 / 3 : ℝ) * inner ℝ (K a') b'| ≤ delta := by
  have hfirst : |inner ℝ (K a) (b - b')| ≤ 2 * delta := by
    calc
      |inner ℝ (K a) (b - b')| ≤ ‖K a‖ * ‖b - b'‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖a‖) * ‖b - b'‖ := by gcongr; exact K.le_opNorm a
      _ ≤ (1 * 2) * delta := by gcongr
      _ = 2 * delta := by ring
  have hsecond : |inner ℝ (K (a - a')) b'| ≤ delta := by
    calc
      |inner ℝ (K (a - a')) b'| ≤ ‖K (a - a')‖ * ‖b'‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖a - a'‖) * ‖b'‖ := by gcongr; exact K.le_opNorm _
      _ ≤ (1 * delta) * 1 := by gcongr
      _ = delta := by ring
  have hsum : |inner ℝ (K a) b - inner ℝ (K a') b'| ≤ 3 * delta := by
    calc
      _ = |inner ℝ (K a) (b - b') + inner ℝ (K (a - a')) b'| := by
        rw [map_sub, inner_sub_left, inner_sub_right]
        ring
      _ ≤ |inner ℝ (K a) (b - b')| + |inner ℝ (K (a - a')) b'| := abs_add_le _ _
      _ ≤ 2 * delta + delta := add_le_add hfirst hsecond
      _ = 3 * delta := by ring
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  nlinarith

/-- The actual point-chart row Gram. -/
def initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (x : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
    (n := n) (r := r) (M := M) e
    (uniformSineFeatureCompactDensityExtension
      (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
    (continuous_uniformSineFeatureCompactDensityExtension
      (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
    trigonometricFiveTests

/-- The actual point-chart amplitude map whose row Gram is the matrix above. -/
noncomputable def initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (x : ℝ) :
    InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
  frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
    (n := n) (r := r) (M := M) e
    (uniformSineFeatureCompactDensityExtension
      (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
    (continuous_uniformSineFeatureCompactDensityExtension
      (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
    trigonometricFiveTests

/-- Two actual point sections change each normalized Gram entry by at most
four thirds of their uniform distance. -/
private theorem abs_frozenHiddenTaylorPointAdaptedGram_sub_le_of_section_distance
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (v w : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2) {delta : ℝ}
    (hdelta : 0 ≤ delta) (hvw : ‖v - w‖ ≤ delta) (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) e
          (uniformSineFeatureCompactDensityExtension v)
          (continuous_uniformSineFeatureCompactDensityExtension v)
          trigonometricFiveTests i j -
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) e
          (uniformSineFeatureCompactDensityExtension w)
          (continuous_uniformSineFeatureCompactDensityExtension w)
          trigonometricFiveTests i j| ≤ 4 * delta / 3 := by
  let K := frozenHiddenTaylorConditionalSineCovariance n r M e
  let a (q : Fin 5) :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
      (trigonometricFiveTests q)
  let b (q : Fin 5) :=
    frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e w
      (trigonometricFiveTests q)
  have hphi (q : Fin 5) : ‖trigonometricFiveTests q‖ ≤ 1 := by
    simpa only [trigonometricFiveTests] using
      (orthonormal_trigonometricFiveTests.norm_eq_one q).le
  have hmultiplier (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
      ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf u)‖ ≤ ‖u‖ := by
    exact (sourceL2Multiplication_norm_le _).trans
      (norm_uniformSineFeatureCompactDensityLInf_le u)
  have ha (q : Fin 5) : ‖a q‖ ≤ 2 := by
    dsimp [a, frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage]
    calc
      _ ≤ ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ *
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
              (trigonometricFiveTests q)‖ :=
        (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)).le_opNorm _
      _ ≤ ‖v‖ * (1 * 1) := by
        gcongr
        · exact hmultiplier v
        · calc
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
                (trigonometricFiveTests q)‖ ≤
                ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ *
                  ‖trigonometricFiveTests q‖ :=
              (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm _
            _ ≤ 1 * 1 := mul_le_mul
              (norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e)
              (hphi q) (norm_nonneg _) zero_le_one
      _ ≤ 2 := by simpa using hv
  have hb (q : Fin 5) : ‖b q‖ ≤ 2 := by
    dsimp [b, frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage]
    calc
      _ ≤ ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf w)‖ *
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
              (trigonometricFiveTests q)‖ :=
        (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf w)).le_opNorm _
      _ ≤ ‖w‖ * (1 * 1) := by
        gcongr
        · exact hmultiplier w
        · calc
            ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
                (trigonometricFiveTests q)‖ ≤
                ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ *
                  ‖trigonometricFiveTests q‖ :=
              (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm _
            _ ≤ 1 * 1 := mul_le_mul
              (norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e)
              (hphi q) (norm_nonneg _) zero_le_one
      _ ≤ 2 := by simpa using hw
  have hab (q : Fin 5) : ‖a q - b q‖ ≤ delta := by
    dsimp [a, b]
    calc
      _ ≤ ‖v - w‖ * ‖trigonometricFiveTests q‖ :=
        norm_frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage_sub_le
          hn e v w (trigonometricFiveTests q)
      _ ≤ delta * 1 := mul_le_mul hvw (hphi q) (norm_nonneg _) hdelta
      _ = delta := by ring
  rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator,
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator]
  have hfirst : |inner ℝ (K (a i)) (b j - a j)| ≤ 2 * delta := by
    calc
      |inner ℝ (K (a i)) (b j - a j)| ≤ ‖K (a i)‖ * ‖b j - a j‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖a i‖) * ‖b j - a j‖ := by gcongr; exact K.le_opNorm _
      _ ≤ (1 * 2) * delta := by
        gcongr
        · exact norm_frozenHiddenTaylorConditionalSineCovariance_le_one hn r M e
        · exact ha i
        · simpa [norm_sub_rev] using hab j
      _ = 2 * delta := by ring
  have hsecond : |inner ℝ (K (a i - b i)) (b j)| ≤ 2 * delta := by
    calc
      |inner ℝ (K (a i - b i)) (b j)| ≤ ‖K (a i - b i)‖ * ‖b j‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖a i - b i‖) * ‖b j‖ := by gcongr; exact K.le_opNorm _
      _ ≤ (1 * delta) * 2 := by
        gcongr
        · exact norm_frozenHiddenTaylorConditionalSineCovariance_le_one hn r M e
        · exact hab i
        · exact hb j
      _ = 2 * delta := by ring
  have hsum : |inner ℝ (K (a i)) (a j) - inner ℝ (K (b i)) (b j)| ≤ 4 * delta := by
    calc
      _ = |inner ℝ (K (a i)) (a j - b j) + inner ℝ (K (a i - b i)) (b j)| := by
        rw [map_sub, inner_sub_left, inner_sub_right]
        ring
      _ ≤ |inner ℝ (K (a i)) (a j - b j)| +
          |inner ℝ (K (a i - b i)) (b j)| := abs_add_le _ _
      _ ≤ 2 * delta + 2 * delta := by
        gcongr
        · calc
            |inner ℝ (K (a i)) (a j - b j)| =
                |inner ℝ (K (a i)) (b j - a j)| := by
              rw [show a j - b j = -(b j - a j) by abel, inner_neg_right, abs_neg]
            _ ≤ 2 * delta := hfirst
      _ = 4 * delta := by ring
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  nlinarith

/-- The literal point-section adapted Gram has the sharp trace cap `20`:
the finite bias can double a section's norm, so the unit-section cap five is
not applicable. -/
theorem trace_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram_le_twenty
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (x : ℝ)
    (hsection : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e) y| ≤ 2) :
    (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M e x).trace ≤ 20 := by
  let v := uniformSineFeatureCompactDensityExtension
    (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)
  let hv : Continuous v :=
    continuous_uniformSineFeatureCompactDensityExtension
      (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)
  let phi := trigonometricFiveTests
  let A := frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMatrix
    (n := n) (r := r) (M := M) e v hv phi
  have hphi (i : Fin 5) : ‖phi i‖ ≤ 1 := by
    simpa only [phi, trigonometricFiveTests] using
      (orthonormal_trigonometricFiveTests.norm_eq_one i).le
  have hentry (i : Fin 5) (k : Fin n) : |A i k| ≤ 2 * (Real.sqrt (n : ℝ))⁻¹ := by
    let f := frozenHiddenTaylorConditionalCosineCovariance n r M e (phi i)
    let g := frozenHiddenTaylorConditionalSineSectionL2 n r M e v hv k
    have hf : ‖f‖ ≤ 1 := by
      calc
        ‖f‖ ≤ ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ * ‖phi i‖ :=
          (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul
          (norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e)
          (hphi i) (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    have hg : ‖g‖ ≤ 2 :=
      frozenHiddenTaylorConditionalSineSectionL2_norm_le_of_bound n r M e v hv
        (by norm_num) hsection k
    have hinner : |inner ℝ f g| ≤ 2 := by
      calc
        |inner ℝ f g| ≤ ‖f‖ * ‖g‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * 2 := mul_le_mul hf hg (norm_nonneg _) zero_le_one
        _ = 2 := by ring
    have hsqrt : Real.sqrt (1 / 3 : ℝ) ≤ 1 := by
      rw [Real.sqrt_le_one]
      norm_num
    have hinv : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    change |Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ * inner ℝ f g| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg hinv]
    calc
      Real.sqrt (1 / 3 : ℝ) * (Real.sqrt (n : ℝ))⁻¹ * |inner ℝ f g| =
          (Real.sqrt (1 / 3 : ℝ) * |inner ℝ f g|) * (Real.sqrt (n : ℝ))⁻¹ := by ring
      _ ≤ (1 * 2) * (Real.sqrt (n : ℝ))⁻¹ := by gcongr
      _ = 2 * (Real.sqrt (n : ℝ))⁻¹ := by ring
  have hdiag (i : Fin 5) :
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e v hv phi i i ≤ 4 := by
    have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hterm (k : Fin n) : A i k * A i k ≤ 4 / (n : ℝ) := by
      calc
        A i k * A i k = |A i k| ^ 2 := by rw [sq_abs]; ring
        _ ≤ (2 * (Real.sqrt (n : ℝ))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hentry i k) 2
        _ = 4 / (n : ℝ) := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hnreal.le]
          ring
    change (∑ k, A i k * A i k) ≤ 4
    calc
      ∑ k, A i k * A i k ≤ ∑ _k : Fin n, 4 / (n : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (n : ℝ) * (4 / (n : ℝ)) := by simp
      _ = 4 := by field_simp [ne_of_gt hnreal]
  change (∑ i : Fin 5,
    frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e v hv phi i i) ≤ 20
  calc
    ∑ i : Fin 5,
        frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) e v hv phi i i ≤ ∑ _i : Fin 5, (4 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hdiag i
    _ = 20 := by norm_num

private theorem point_adapted_inner_matrix_to_euclidean
    (G : Matrix (Fin 5) (Fin 5) ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ y (G.toEuclideanLin y) =
      dotProduct (fun i ↦ y i) (G.mulVec fun i ↦ y i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [star_trivial]
  change G.mulVec y.ofLp ⬝ᵥ y.ofLp = y.ofLp ⬝ᵥ G.mulVec y.ofLp
  rw [dotProduct_comm]

private theorem adapted_point_matrix_quadratic_to_euclidean
    (G : Matrix (Fin 5) (Fin 5) ℝ) {gamma : ℝ}
    (hquad : ∀ x : Fin 5 → ℝ,
      gamma * dotProduct x x ≤ dotProduct x (G.mulVec x))
    (y : EuclideanSpace ℝ (Fin 5)) :
    gamma * ‖y‖ ^ 2 ≤ inner ℝ y (G.toEuclideanLin y) := by
  rw [point_adapted_inner_matrix_to_euclidean]
  calc
    gamma * ‖y‖ ^ 2 = gamma * ∑ i, (y i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    _ = gamma * dotProduct (fun i ↦ y i) (fun i ↦ y i) := by
      simp only [dotProduct, pow_two]
    _ ≤ dotProduct (fun i ↦ y i) (G.mulVec fun i ↦ y i) := hquad _

private theorem det_lower_of_point_adapted_quadratic_margin
    (G : Matrix (Fin 5) (Fin 5) ℝ) (hG : G.PosSemidef) {gamma : ℝ}
    (hgamma : 0 ≤ gamma)
    (hquad : ∀ x : Fin 5 → ℝ,
      gamma * dotProduct x x ≤ dotProduct x (G.mulVec x)) :
    gamma ^ 5 ≤ G.det := by
  let eig : Fin 5 → ℝ := fun i ↦
    RCLike.ofReal (K := ℝ) (hG.isHermitian.eigenvalues i)
  have heig (i : Fin 5) : gamma ≤ hG.isHermitian.eigenvalues i := by
    have h := Matrix.eigenvalue_lower_finFive_of_entrywise_abs_sub_le G G hG
      (gamma := gamma) (epsilon := 0) hquad (by norm_num) (by simp) i
    simpa using h
  have heig' (i : Fin 5) : gamma ≤ eig i := by simpa [eig] using heig i
  calc
    gamma ^ 5 = ∏ _i : Fin 5, gamma := by simp
    _ ≤ ∏ i : Fin 5, eig i :=
      Finset.prod_le_prod (fun i _ ↦ hgamma) (fun i _ ↦ heig' i)
    _ = G.det := by
      symm
      simpa only [eig] using hG.isHermitian.det_eq_prod_eigenvalues

/-- Any strict quadratic margin for the actual point row Gram transfers to
the fifth singular value of its amplitude map. -/
theorem initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap_singularValue_four_lower_of_quadratic
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (x : ℝ)
    {gamma sigma : ℝ} (hgamma : 0 < gamma)
    (hquad : ∀ a : Fin 5 → ℝ,
      gamma * dotProduct a a ≤ dotProduct a
        ((initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M e x).mulVec a))
    (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ gamma) :
    sigma ≤ LinearMap.singularValues
      (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap n r M e x) 4 := by
  let L := initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap n r M e x
  let G := initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M e x
  have hG : G.PosSemidef := by
    dsimp only [G, initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram]
    exact frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_posSemidef e
      (uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      (continuous_uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      trigonometricFiveTests
  have hdet : gamma ^ 5 ≤ G.det := det_lower_of_point_adapted_quadratic_margin G hG
    hgamma.le (by simpa only [G] using hquad)
  have hdetPos : 0 < G.det := lt_of_lt_of_le (by positivity) hdet
  have hsingularPos : 0 < L.singularValues 4 := by
    change 0 < (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
      (n := n) (r := r) (M := M) e
      (uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      (continuous_uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      trigonometricFiveTests).singularValues 4
    exact frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_singularValue_four_pos_of_det_pos
      e (uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      (continuous_uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      trigonometricFiveTests hdetPos
  have hrange : 4 < Module.finrank ℝ L.range :=
    L.singularValues_pos_iff_lt_finrank_range.mp hsingularPos
  have hdim : 5 ≤ Module.finrank ℝ (InitialAmplitudeEuclideanSpace n) :=
    Nat.succ_le_iff.mpr (hrange.trans_le (LinearMap.finrank_range_le L))
  let a : InitialAmplitudeEuclideanSpace n :=
    L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim (4 : Fin 5))
  have ha : (L.adjoint ∘ₗ L) a = L.singularValues 4 ^ 2 • a := by
    dsimp [a]
    change (L.adjoint ∘ₗ L)
        (L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim (4 : Fin 5))) =
      L.singularValues 4 ^ 2 •
        L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim (4 : Fin 5))
    rw [L.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl,
      ← L.sq_singularValues_fin rfl]
    simp only [Fin.val_castLE]
    simp [RCLike.ofReal_real_eq_id]
  have hane : a ≠ 0 := by
    dsimp [a]
    exact L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl |>.orthonormal.ne_zero _
  have hsquarePos : 0 < L.singularValues 4 ^ 2 := sq_pos_of_pos hsingularPos
  have hLa : L a ≠ 0 :=
    map_ne_zero_of_adjoint_comp_self_eigenvector_of_pos L hsquarePos hane ha
  have hcodomainEigen : (L ∘ₗ L.adjoint) (L a) = L.singularValues 4 ^ 2 • L a :=
    map_adjoint_comp_self_eigenvector_to_self_comp_adjoint L ha
  have hGram : L ∘ₗ L.adjoint = G.toEuclideanLin := by
    change frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e
        (uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        (continuous_uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        trigonometricFiveTests ∘ₗ
      (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
        (n := n) (r := r) (M := M) e
        (uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        (continuous_uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
        trigonometricFiveTests).adjoint = _
    exact frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap_comp_adjoint_eq_Gram
      e (uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      (continuous_uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r x e))
      trigonometricFiveTests
  have hquadLa : gamma * ‖L a‖ ^ 2 ≤ inner ℝ (L a) (G.toEuclideanLin (L a)) :=
    adapted_point_matrix_quadratic_to_euclidean G
      (by simpa only [G] using hquad) (L a)
  have hnormPos : 0 < ‖L a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hLa)
  have hsquare : gamma ≤ L.singularValues 4 ^ 2 := by
    apply le_of_mul_le_mul_right _ hnormPos
    calc
      gamma * ‖L a‖ ^ 2 ≤ inner ℝ (L a) (G.toEuclideanLin (L a)) := hquadLa
      _ = inner ℝ (L a) ((L ∘ₗ L.adjoint) (L a)) := by rw [hGram]
      _ = inner ℝ (L a) (L.singularValues 4 ^ 2 • L a) := by rw [hcodomainEigen]
      _ = L.singularValues 4 ^ 2 * ‖L a‖ ^ 2 := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
  exact (sq_le_sq₀ hsigma.le (L.singularValues_nonneg 4)).mp (hsigmaSq.trans hsquare)

/-- Shared event for the actual point chart: the point kernel is uniformly
close on the source square, the cosine-image event holds once, and each
finite point-grid reference weighted sine covariance is good. -/
def initializationPointKernelAdaptedActualMarginGoodEvent
    (n r sourceN chartN referenceN M : ℕ)
    (B A W H deviation tau xEpsilon cosineEpsilon sineEpsilon : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  allInnerFrequencyUnitEvent n r ∩
    ((initializationPointKernelSquareUniformTailEvent n r sourceN xEpsilon)ᶜ ∩
      (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
        n r referenceN M B A W H deviation tau cosineEpsilon ∩
        (⋃ x ∈ compactifiedChordSourceGrid chartN,
          initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
            n r M (uniformSineFeatureLimitPointCompactSection x) sineEpsilon)ᶜ))

/-- Explicit failure ledger for the shared point-chart event.  The cosine
image cost is charged once, while the general-width weighted sine charge is
charged once per point-grid node. -/
theorem measure_initializationPointKernelAdaptedActualMarginGoodEvent_compl_le
    {n r sourceN chartN : ℕ} (referenceN M : ℕ)
    (B A W H deviation tau xEpsilon cosineEpsilon sineEpsilon : ℝ)
    (hn : n ≠ 0) (hsourceN : 0 < sourceN) (hchartN : 0 < chartN)
    (hxEpsilon : 0 ≤ xEpsilon) (hcosineEpsilon : 0 < cosineEpsilon)
    (hsineEpsilon : 0 ≤ sineEpsilon) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationPointKernelAdaptedActualMarginGoodEvent
          n r sourceN chartN referenceN M B A W H deviation tau
            xEpsilon cosineEpsilon sineEpsilon)ᶜ ≤
      ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
        (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1)))) +
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
          n r referenceN M B A W H deviation tau cosineEpsilon)ᶜ +
      ∑ x ∈ compactifiedChordSourceGrid chartN,
        ENNReal.ofReal (∑ _ij : Fin 5 × Fin 5,
          4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
            (2 * ∑ _k : Fin n,
              boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let F := allInnerFrequencyUnitEvent n r
  let P := initializationPointKernelSquareUniformTailEvent n r sourceN xEpsilon
  let C := initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
    n r referenceN M B A W H deviation tau cosineEpsilon
  let Q := ⋃ x ∈ compactifiedChordSourceGrid chartN,
    initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
      n r M (uniformSineFeatureLimitPointCompactSection x) sineEpsilon
  let sineCharge := ∑ _ij : Fin 5 × Fin 5,
    4 * Real.exp (-(2 * sineEpsilon) ^ 2 /
      (2 * ∑ _k : Fin n,
        boundedIntervalSubgaussianVariance 0 ((n : ℝ)⁻¹ * (2 * 1) ^ 2)))
  have hfrequency : μ Fᶜ = 0 := ae_iff.mp (ae_mem_allInnerFrequencyUnitEvent n r)
  have hpoint : μ P ≤ ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
      (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
        (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          boundedIntervalSubgaussianVariance (-1) 1)))) := by
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (initializationPointKernelSquareUniformTailEvent_measureReal_le
        hn hsourceN xEpsilon hxEpsilon)
  have hcosine : μ Cᶜ =
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
          n r referenceN M B A W H deviation tau cosineEpsilon)ᶜ := rfl
  have hsine (x : ℝ) :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
          n r M (uniformSineFeatureLimitPointCompactSection x) sineEpsilon) ≤
      ENNReal.ofReal sineCharge := by
    exact measure_initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent_le
      M (uniformSineFeatureLimitPointCompactSection x)
      (norm_uniformSineFeatureLimitPointCompactSection_le_one x) hsineEpsilon
  have hQ : μ Q ≤ ∑ x ∈ compactifiedChordSourceGrid chartN, ENNReal.ofReal sineCharge := by
    calc
      μ Q ≤ ∑ x ∈ compactifiedChordSourceGrid chartN,
          (initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ))
            (initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
              n r M (uniformSineFeatureLimitPointCompactSection x) sineEpsilon) := by
        simpa only [Q] using measure_biUnion_finset_le
          (compactifiedChordSourceGrid chartN)
          (fun x ↦ initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
            n r M (uniformSineFeatureLimitPointCompactSection x) sineEpsilon)
      _ ≤ ∑ x ∈ compactifiedChordSourceGrid chartN, ENNReal.ofReal sineCharge := by
        apply Finset.sum_le_sum
        intro x hx
        exact hsine x
  change μ (F ∩ (Pᶜ ∩ (C ∩ Qᶜ)))ᶜ ≤ _
  rw [compl_inter, compl_inter, compl_inter, compl_compl, compl_compl]
  calc
    μ (Fᶜ ∪ (P ∪ (Cᶜ ∪ Q))) ≤ μ Fᶜ + μ (P ∪ (Cᶜ ∪ Q)) := measure_union_le _ _
    _ ≤ μ Fᶜ + (μ P + μ (Cᶜ ∪ Q)) := by
      gcongr
      exact measure_union_le _ _
    _ ≤ μ Fᶜ + (μ P + (μ Cᶜ + μ Q)) := by
      gcongr
      exact measure_union_le _ _
    _ ≤ ENNReal.ofReal ((((sourceN + 1 : ℕ) : ℝ) ^ 2) *
          (2 * Real.exp (-((n : ℝ) * xEpsilon) ^ 2 /
            (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
              boundedIntervalSubgaussianVariance (-1) 1)))) +
        (μ Cᶜ + ∑ x ∈ compactifiedChordSourceGrid chartN, ENNReal.ofReal sineCharge) := by
      rw [hfrequency, zero_add]
      gcongr
    _ = _ := by
      simp only [hcosine, sineCharge]
      ring

set_option maxHeartbeats 400000 in
/-- The point-chart actual Gram keeps a uniform five-direction amplitude
margin on the shared good event.  The explicit chart-mesh loss is
`40 / (3 * chartN)`; the section approximation radius contains the literal
`1 / n` point-kernel bias. -/
def initializationPointKernelAdaptedActualMarginError
    (n r sourceN referenceN M : ℕ)
    (H deviation tau xEpsilon cosineEpsilon sineEpsilon : ℝ) : ℝ :=
  let E := initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
    (deviation +
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r referenceN tau)
  let sectionError := xEpsilon + 8 / (sourceN : ℝ) + 1 / (n : ℝ)
  let referenceError := (2 * (cosineEpsilon + 2 * E) + (sineEpsilon + E)) / 3
  4 * sectionError / 3 + referenceError

theorem initializationPointKernelAdaptedActualMarginGoodEvent_singularValue_four_lower
    {n r sourceN chartN referenceN M : ℕ}
    (hn : n ≠ 0) (hsourceN : 0 < sourceN) (hchartN : 0 < chartN)
    (B A W H deviation tau xEpsilon cosineEpsilon sineEpsilon d sigma : ℝ)
    (hxEpsilon : 0 ≤ xEpsilon)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hd : 0 < d)
    (hdetRef : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      d ≤ (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
        (uniformSineFeatureLimitPointCompactSection x)).det)
    (hbudget :
      600 * initializationPointKernelAdaptedActualMarginError n r sourceN referenceN M
          H deviation tau xEpsilon cosineEpsilon sineEpsilon *
        (1 + initializationPointKernelAdaptedActualMarginError n r sourceN referenceN M
          H deviation tau xEpsilon cosineEpsilon sineEpsilon) ^ 4 ≤ d / (2 * 3 ^ 5))
    (hmesh : 40 / (3 * (chartN : ℝ)) < (d / (2 * 3 ^ 5)) / 20 ^ 4)
    (hσ : 0 < sigma)
    (hσSq : sigma ^ 2 ≤
      (d / (2 * 3 ^ 5)) / 20 ^ 4 - 40 / (3 * (chartN : ℝ)))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPointKernelAdaptedActualMarginGoodEvent
      n r sourceN chartN referenceN M B A W H deviation tau
        xEpsilon cosineEpsilon sineEpsilon) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      sigma ≤ LinearMap.singularValues
        (initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap n r M
          (nonAmplitudeEnvironmentTuple n r z) x) 4 := by
  let E := initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
    (deviation +
      initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r referenceN tau)
  let sectionError := xEpsilon + 8 / (sourceN : ℝ) + 1 / (n : ℝ)
  let referenceError :=
    (2 * (cosineEpsilon + 2 * E) + (sineEpsilon + E)) / 3
  let rho := 4 * sectionError / 3 + referenceError
  let gamma := (d / (2 * 3 ^ 5)) / 20 ^ 4
  let gammaPoint := gamma - 40 / (3 * (chartN : ℝ))
  let e := nonAmplitudeEnvironmentTuple n r z
  have hbudget' : 600 * rho * (1 + rho) ^ 4 ≤ d / (2 * 3 ^ 5) := by
    simpa [rho, sectionError, referenceError, E,
      initializationPointKernelAdaptedActualMarginError] using hbudget
  have hfrequencyRaw : z ∈ allInnerFrequencyUnitEvent n r := hz.1
  have htail : z ∉ initializationPointKernelSquareUniformTailEvent n r sourceN xEpsilon :=
    hz.2.1
  have hcosine : z ∈ initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
      n r referenceN M B A W H deviation tau cosineEpsilon := hz.2.2.1
  have hfrequency : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r :=
    (mem_nonAmplitudeEnvironmentInnerFrequencyUnitEvent_iff z).mpr hfrequencyRaw
  have hgammaPoint : 0 < gammaPoint := by
    dsimp [gammaPoint, gamma]
    linarith [hmesh]
  intro x hx
  obtain ⟨q, hq, hqIcc, hcover⟩ := compactifiedChordSourceGrid_covers hchartN x hx
  have hnotSine : z ∉
      initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
        n r M (uniformSineFeatureLimitPointCompactSection q) sineEpsilon := by
    intro hbad
    exact hz.2.2.2 (Set.mem_iUnion.mpr
      ⟨q, Set.mem_iUnion.mpr ⟨hq, hbad⟩⟩)
  have hgood : z ∈ initializationFrozenHiddenTaylorGeneralWidthReferenceWeightedJointGoodEvent
      n r referenceN M B A W H deviation tau
        (uniformSineFeatureLimitPointCompactSection q) cosineEpsilon sineEpsilon := by
    change z ∈ initializationFrozenHiddenTaylorCosineImageReferenceGoodEvent
        n r referenceN M B A W H deviation tau cosineEpsilon ∩
      (initializationFrozenHiddenTaylorGeneralReferenceWeightedSineCovarianceBadEvent
        n r M (uniformSineFeatureLimitPointCompactSection q) sineEpsilon)ᶜ
    exact ⟨hcosine, hnotSine⟩
  let w := uniformSineFeatureLimitPointCompactSection q
  let Gq := initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M e q
  let Gx := initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram n r M e x
  have hw : ‖w‖ ≤ 1 := norm_uniformSineFeatureLimitPointCompactSection_le_one q
  have hdetRefQ : d ≤
      (initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r w).det := by
    exact hdetRef q hqIcc
  have hcloseQ (i j : Fin 5) : |Gq i j - (1 / 3 : ℝ) *
      initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r w i j| ≤ rho := by
    let v := nonAmplitudeEnvironmentPointKernelCompactSection n r q e
    have hv : ‖v‖ ≤ 2 := norm_nonAmplitudeEnvironmentPointKernelCompactSection_le_two hn e q
    have hw : ‖w‖ ≤ 1 := norm_uniformSineFeatureLimitPointCompactSection_le_one q
    have hw2 : ‖w‖ ≤ 2 := hw.trans (by norm_num)
    have hvw : ‖v - w‖ ≤ sectionError :=
      norm_nonAmplitudeEnvironmentPointKernelCompactSection_sub_limit_le_of_not_mem
        hn hsourceN xEpsilon hxEpsilon z hqIcc htail
    have hsectionError : 0 ≤ sectionError := by
      dsimp [sectionError]
      positivity
    have hsection :
        |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
              (n := n) (r := r) (M := M) e
              (uniformSineFeatureCompactDensityExtension v)
              (continuous_uniformSineFeatureCompactDensityExtension v)
              trigonometricFiveTests i j -
          frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
              (n := n) (r := r) (M := M) e
              (uniformSineFeatureCompactDensityExtension w)
              (continuous_uniformSineFeatureCompactDensityExtension w)
              trigonometricFiveTests i j| ≤ 4 * sectionError / 3 :=
      abs_frozenHiddenTaylorPointAdaptedGram_sub_le_of_section_distance
        hn e v w hv hw2 hsectionError hvw i j
    have href :
        |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
              (n := n) (r := r) (M := M) e
              (uniformSineFeatureCompactDensityExtension w)
              (continuous_uniformSineFeatureCompactDensityExtension w)
              trigonometricFiveTests i j -
          (1 / 3 : ℝ) *
            initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r w i j| ≤
          referenceError := by
      dsimp [referenceError, E]
      exact abs_frozenHiddenTaylorKernelAdaptedGram_sub_generalTriple_le_of_mem
        hn M B A W H deviation tau w hw cosineEpsilon sineEpsilon hcenter hsmall hgood i j
    change |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
        (n := n) (r := r) (M := M) e
        (uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r q e))
        (continuous_uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r q e))
        trigonometricFiveTests i j -
      (1 / 3 : ℝ) *
        initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r w i j| ≤ rho
    calc
      _ ≤ |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
              (n := n) (r := r) (M := M) e
              (uniformSineFeatureCompactDensityExtension v)
              (continuous_uniformSineFeatureCompactDensityExtension v)
              trigonometricFiveTests i j -
            frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
              (n := n) (r := r) (M := M) e
              (uniformSineFeatureCompactDensityExtension w)
              (continuous_uniformSineFeatureCompactDensityExtension w)
              trigonometricFiveTests i j| +
          |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
              (n := n) (r := r) (M := M) e
              (uniformSineFeatureCompactDensityExtension w)
              (continuous_uniformSineFeatureCompactDensityExtension w)
              trigonometricFiveTests i j -
            (1 / 3 : ℝ) *
              initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r w i j| :=
        abs_sub_le _ _ _
      _ ≤ 4 * sectionError / 3 + referenceError := add_le_add hsection href
      _ = rho := rfl
  have hdetTransfer := generalTripleReference_det_lower_of_entrywise_close
    n r w hw Gq hdetRefQ hcloseQ
  have hdetQ : d / (2 * 3 ^ 5) ≤ Gq.det := by
    have hhalf : d / 3 ^ 5 - d / (2 * 3 ^ 5) = d / (2 * 3 ^ 5) := by ring
    calc
      d / (2 * 3 ^ 5) ≤ d / 3 ^ 5 - 600 * rho * (1 + rho) ^ 4 := by
        linarith [hbudget', hhalf]
      _ ≤ Gq.det := hdetTransfer
  have hsectionQ : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r q e) y| ≤ 2 := by
    intro y hy
    calc
      |uniformSineFeatureCompactDensityExtension
          (nonAmplitudeEnvironmentPointKernelCompactSection n r q e) y| ≤
          ‖nonAmplitudeEnvironmentPointKernelCompactSection n r q e‖ :=
        abs_uniformSineFeatureCompactDensityExtension_le_norm _ _
      _ ≤ 2 := norm_nonAmplitudeEnvironmentPointKernelCompactSection_le_two hn e q
  have hGq : Gq.PosSemidef := by
    dsimp only [Gq, initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram]
    exact frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_posSemidef e
      (uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r q e))
      (continuous_uniformSineFeatureCompactDensityExtension
        (nonAmplitudeEnvironmentPointKernelCompactSection n r q e))
      trigonometricFiveTests
  have htraceQ : Gq.trace ≤ 20 := by
    exact trace_initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram_le_twenty
      hn e q hsectionQ
  have hquadQ (a : Fin 5 → ℝ) :
      gamma * dotProduct a a ≤ dotProduct a (Gq.mulVec a) := by
    have h := Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
      Gq hGq hdetQ htraceQ (by norm_num : (0 : ℝ) < 20) a
    simpa only [gamma] using h
  have hvx : ‖nonAmplitudeEnvironmentPointKernelCompactSection n r x e‖ ≤ 2 :=
    norm_nonAmplitudeEnvironmentPointKernelCompactSection_le_two hn e x
  have hvq : ‖nonAmplitudeEnvironmentPointKernelCompactSection n r q e‖ ≤ 2 :=
    norm_nonAmplitudeEnvironmentPointKernelCompactSection_le_two hn e q
  have hsectionDistance :
      ‖nonAmplitudeEnvironmentPointKernelCompactSection n r x e -
          nonAmplitudeEnvironmentPointKernelCompactSection n r q e‖ ≤ 2 / (chartN : ℝ) := by
    calc
      _ ≤ |x - q| :=
        norm_nonAmplitudeEnvironmentPointKernelCompactSection_sub_le_of_mem
          hn e hfrequency x q
      _ ≤ 2 / (chartN : ℝ) := hcover
  have hentry (i j : Fin 5) : |Gx i j - Gq i j| ≤ 8 / (3 * (chartN : ℝ)) := by
    have h := abs_frozenHiddenTaylorPointAdaptedGram_sub_le_of_section_distance
      (M := M) hn e (nonAmplitudeEnvironmentPointKernelCompactSection n r x e)
      (nonAmplitudeEnvironmentPointKernelCompactSection n r q e) hvx hvq
      (delta := 2 / (chartN : ℝ)) (by positivity) hsectionDistance i j
    dsimp only [Gx, Gq, initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisGram]
    calc
      _ ≤ 4 * (2 / (chartN : ℝ)) / 3 := h
      _ = 8 / (3 * (chartN : ℝ)) := by ring
  have hquadX (a : Fin 5 → ℝ) :
      gammaPoint * dotProduct a a ≤ dotProduct a (Gx.mulVec a) := by
    have h := Matrix.quadratic_lower_finFive_of_entrywise_abs_sub_le
      Gq Gx hquadQ (by positivity) hentry a
    have hcoeff : gamma - 5 * (8 / (3 * (chartN : ℝ))) = gammaPoint := by
      dsimp [gammaPoint]
      ring
    rw [hcoeff] at h
    simpa only [Gq, Gx] using h
  have hsingularSq : sigma ^ 2 ≤ gammaPoint := by
    simpa only [gammaPoint, gamma] using hσSq
  have hsingular := initializationFrozenHiddenTaylorPointKernelAdaptedAnalysisMap_singularValue_four_lower_of_quadratic
    hn e x hgammaPoint (by simpa only [Gx] using hquadX) hσ hsingularSq
  simpa only [Gx, e] using hsingular



/-- Literal point sections are entrywise close to their general-width finite
triple reference.  The error explicitly includes the deterministic `1 / n`
kernel bias. -/
theorem abs_frozenHiddenTaylorPointKernelAdaptedGram_sub_third_triple_le_of_mem
    {n r N M sourceN : ℕ} (hn : n ≠ 0) (hsourceN : 0 < sourceN)
    (B A W H deviation tau xEpsilon cosineEpsilon sineEpsilon : ℝ)
    (hxEpsilon : 0 ≤ xEpsilon)
    {z : InitializationCoordinate n r → ℝ} (x : ℝ)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hsmall : initializationFrozenHiddenTaylorGaussianChordUniformError n r M H ≤ 1)
    (hfrequency : nonAmplitudeEnvironmentTuple n r z ∈
      nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hsection : z ∉ initializationPointKernelSquareUniformTailEvent n r sourceN xEpsilon)
    (hgood : z ∈ initializationFrozenHiddenTaylorGeneralWidthReferenceWeightedJointGoodEvent
      n r N M B A W H deviation tau
        (uniformSineFeatureLimitPointCompactSection x) cosineEpsilon sineEpsilon)
    (i j : Fin 5) :
    |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
          (n := n) (r := r) (M := M) (nonAmplitudeEnvironmentTuple n r z)
          (uniformSineFeatureCompactDensityExtension
            (nonAmplitudeEnvironmentPointKernelCompactSection n r x
              (nonAmplitudeEnvironmentTuple n r z)))
          (continuous_uniformSineFeatureCompactDensityExtension
            (nonAmplitudeEnvironmentPointKernelCompactSection n r x
              (nonAmplitudeEnvironmentTuple n r z)))
          trigonometricFiveTests i j -
        (1 / 3 : ℝ) *
          initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral n r
            (uniformSineFeatureLimitPointCompactSection x) i j| ≤
      xEpsilon + 8 / (sourceN : ℝ) + 1 / (n : ℝ) +
        (2 * (cosineEpsilon + 2 *
            (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau))) +
          (sineEpsilon +
            (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
              (deviation +
                initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
                  n r N tau)))) / 3 := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let v := nonAmplitudeEnvironmentPointKernelCompactSection n r x e
  let w := uniformSineFeatureLimitPointCompactSection x
  let sectionError := xEpsilon + 8 / (sourceN : ℝ) + 1 / (n : ℝ)
  let rho :=
    (2 * (cosineEpsilon + 2 *
    (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N tau))) +
      (sineEpsilon +
        (initializationFrozenHiddenTaylorGaussianChordUniformError n r M H +
          (deviation +
            initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
              n r N tau)))) / 3
  have hv : ‖v‖ ≤ 2 := norm_nonAmplitudeEnvironmentPointKernelCompactSection_le_two hn e x
  have hw : ‖w‖ ≤ 1 := norm_uniformSineFeatureLimitPointCompactSection_le_one x
  have hvw : ‖v - w‖ ≤ sectionError :=
    norm_nonAmplitudeEnvironmentPointKernelCompactSection_sub_limit_le_of_not_mem
      hn hsourceN xEpsilon hxEpsilon z hx hsection
  have hdelta : 0 ≤ sectionError := by
    dsimp [sectionError]
    positivity
  have hphi : ∀ q : Fin 5, ‖trigonometricFiveTests q‖ ≤ 1 := by
    intro q
    simpa only [trigonometricFiveTests] using
      (orthonormal_trigonometricFiveTests.norm_eq_one q).le
  have hsectionCompare :
      |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
            (n := n) (r := r) (M := M) e
            (uniformSineFeatureCompactDensityExtension v)
            (continuous_uniformSineFeatureCompactDensityExtension v)
            trigonometricFiveTests i j -
        frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
            (n := n) (r := r) (M := M) e
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w)
            trigonometricFiveTests i j| ≤ sectionError := by
    let K := frozenHiddenTaylorConditionalSineCovariance n r M e
    let a (q : Fin 5) :=
      frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e v
        (trigonometricFiveTests q)
    let b (q : Fin 5) :=
      frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage (M := M) e w
        (trigonometricFiveTests q)
    have hmultiplier (u : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
        ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf u)‖ ≤ ‖u‖ := by
      exact (sourceL2Multiplication_norm_le _).trans
        (norm_uniformSineFeatureCompactDensityLInf_le u)
    have ha (q : Fin 5) : ‖a q‖ ≤ 2 := by
      dsimp [a, frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage]
      calc
        _ ≤ ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)‖ *
              ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
                (trigonometricFiveTests q)‖ :=
          (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf v)).le_opNorm _
        _ ≤ ‖v‖ * (1 * 1) := by
          gcongr
          · exact hmultiplier v
          · calc
              ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
                  (trigonometricFiveTests q)‖ ≤
                  ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ *
                    ‖trigonometricFiveTests q‖ :=
                (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm _
              _ ≤ 1 * 1 := mul_le_mul
                (norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e)
                (hphi q) (norm_nonneg _) zero_le_one
        _ ≤ 2 := by simpa using hv
    have hb (q : Fin 5) : ‖b q‖ ≤ 1 := by
      dsimp [b, frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage]
      calc
        _ ≤ ‖sourceL2Multiplication (uniformSineFeatureCompactDensityLInf w)‖ *
              ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
                (trigonometricFiveTests q)‖ :=
          (sourceL2Multiplication (uniformSineFeatureCompactDensityLInf w)).le_opNorm _
        _ ≤ 1 * (1 * 1) := by
          gcongr
          · exact (sourceL2Multiplication_norm_le _).trans
              ((norm_uniformSineFeatureCompactDensityLInf_le w).trans hw)
          · calc
              ‖frozenHiddenTaylorConditionalCosineCovariance n r M e
                  (trigonometricFiveTests q)‖ ≤
                  ‖frozenHiddenTaylorConditionalCosineCovariance n r M e‖ *
                    ‖trigonometricFiveTests q‖ :=
                (frozenHiddenTaylorConditionalCosineCovariance n r M e).le_opNorm _
              _ ≤ 1 * 1 := mul_le_mul
                (norm_frozenHiddenTaylorConditionalCosineCovariance_le_one hn r M e)
                (hphi q) (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    have hab (q : Fin 5) : ‖a q - b q‖ ≤ sectionError := by
      dsimp [a, b]
      calc
        _ ≤ ‖v - w‖ * ‖trigonometricFiveTests q‖ :=
          norm_frozenHiddenTaylorConditionalCosineKernelAdaptedWeightedImage_sub_le
            hn e v w (trigonometricFiveTests q)
        _ ≤ sectionError * 1 := mul_le_mul hvw (hphi q) (norm_nonneg _) hdelta
        _ = sectionError := by ring
    rw [frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator,
      frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram_apply_operator]
    exact abs_third_inner_contraction_sub_le_three_mul_div_three K
      (norm_frozenHiddenTaylorConditionalSineCovariance_le_one hn r M e)
      (a i) (b i) (a j) (b j) hdelta (ha i) (hb j) (hab i) (hab j)
  have href :
      |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
            (n := n) (r := r) (M := M) e
            (uniformSineFeatureCompactDensityExtension w)
            (continuous_uniformSineFeatureCompactDensityExtension w)
            trigonometricFiveTests i j -
        (1 / 3 : ℝ) * initializationGaussianChordReferenceTripleKernelFiveTestMatrixGeneral
          n r w i j| ≤ rho :=
    abs_frozenHiddenTaylorKernelAdaptedGram_sub_generalTriple_le_of_mem
      hn M B A W H deviation tau w hw cosineEpsilon sineEpsilon
        hcenter hsmall hgood i j
  change |frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisGram
      (n := n) (r := r) (M := M) e
      (uniformSineFeatureCompactDensityExtension v)
      (continuous_uniformSineFeatureCompactDensityExtension v)
      trigonometricFiveTests i j - _| ≤ _
  exact (abs_sub_le _ _ _).trans (add_le_add hsectionCompare href)
