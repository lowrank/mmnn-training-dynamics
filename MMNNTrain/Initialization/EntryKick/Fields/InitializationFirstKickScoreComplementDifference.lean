import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickLinearSourceBridge
import MMNNTrain.Initialization.Reference.InitializationActualStrictReferenceConditional
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickStrictFrozenHighFixed
import MMNNTrain.Initialization.Reference.InitializationTargetProjectionSourceStandardization
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalAmplitudeFactorization
import Mathlib.Tactic

/-!
Deterministic `L²` stability of the exact first hidden-kick score under an
additive source-amplitude complement.

The proof deliberately keeps the exact score nonlinear: it expands the four
terms created by the complement and controls each only by Cauchy--Schwarz and
the dimension-free point-kernel bound.  Thus this is a deterministic bridge
from a source-field tail to the actual (unfrozen) first-kick score, not a
Gaussianity assertion about that score.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem initialHiddenKickPointKernel_memLpTop {n r : ℕ} (hn : n ≠ 0)
    (fixed : FixedParameters n r) (x : ℝ) :
    MemLp (innerKernel fixed x) ⊤ normalizedIntervalMeasure := by
  refine memLp_top_of_bound (continuous_innerKernel_right fixed x).aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun y ↦ ?_)
  simpa only [Real.norm_eq_abs] using
    abs_innerKernel_le_two fixed (Nat.pos_of_ne_zero hn) x y

/-- Multiplication by a point section of the normalized inner kernel, as an
`L²` map.  The only estimate used below is its norm bound by `2`. -/
private def initialHiddenKickPointKernelWeightL2 {n r : ℕ} (hn : n ≠ 0)
    (fixed : FixedParameters n r) (x : ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) : Lp ℝ 2 normalizedIntervalMeasure :=
  ((Lp.memLp f).mul' (initialHiddenKickPointKernel_memLpTop hn fixed x)).toLp
    (fun y ↦ innerKernel fixed x y * f y)

private theorem initialHiddenKickPointKernelWeightL2_coeFn_ae {n r : ℕ} (hn : n ≠ 0)
    (fixed : FixedParameters n r) (x : ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    initialHiddenKickPointKernelWeightL2 hn fixed x f =ᵐ[normalizedIntervalMeasure]
      fun y ↦ innerKernel fixed x y * f y :=
  ((Lp.memLp f).mul' (initialHiddenKickPointKernel_memLpTop hn fixed x)).coeFn_toLp

private theorem norm_initialHiddenKickPointKernelWeightL2_le {n r : ℕ} (hn : n ≠ 0)
    (fixed : FixedParameters n r) (x : ℝ)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖initialHiddenKickPointKernelWeightL2 hn fixed x f‖ ≤ 2 * ‖f‖ := by
  calc
    ‖initialHiddenKickPointKernelWeightL2 hn fixed x f‖ ≤ ‖(2 : ℝ) • f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [initialHiddenKickPointKernelWeightL2_coeFn_ae hn fixed x f,
        Lp.coeFn_smul (2 : ℝ) f] with y hweight hsmul
      rw [hweight, hsmul]
      simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
        mul_le_mul_of_nonneg_right
          (abs_innerKernel_le_two fixed (Nat.pos_of_ne_zero hn) x y) (abs_nonneg _)
    _ = 2 * ‖f‖ := by
      rw [norm_smul]
      norm_num

private theorem inner_initialHiddenKickPointKernelWeightL2_eq_integral {n r : ℕ}
    (hn : n ≠ 0) (fixed : FixedParameters n r) (x : ℝ)
    (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ f (initialHiddenKickPointKernelWeightL2 hn fixed x g) =
      ∫ y, f y * g y * innerKernel fixed x y ∂normalizedIntervalMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [initialHiddenKickPointKernelWeightL2_coeFn_ae hn fixed x g] with y hweight
  rw [hweight, Real.inner_apply]
  ring

private theorem integrable_mul_mul_innerKernel {n r : ℕ} (hn : n ≠ 0)
    (fixed : FixedParameters n r) (x : ℝ)
    (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    Integrable (fun y ↦ f y * g y * innerKernel fixed x y) normalizedIntervalMeasure := by
  have hproduct : Integrable (fun y ↦ f y * g y) normalizedIntervalMeasure := by
    change Integrable ((fun y ↦ f y) * fun y ↦ g y) normalizedIntervalMeasure
    exact (Lp.memLp f).integrable_mul (Lp.memLp g)
  exact hproduct.mul_bdd (continuous_innerKernel_right fixed x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_innerKernel_le_two fixed (Nat.pos_of_ne_zero hn) x y)

/-- Cauchy--Schwarz after multiplication by the bounded point kernel. -/
theorem abs_integral_mul_mul_innerKernel_le_two_mul_norm_mul_norm {n r : ℕ}
    (hn : n ≠ 0) (fixed : FixedParameters n r) (x : ℝ)
    (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    |∫ y, f y * g y * innerKernel fixed x y ∂normalizedIntervalMeasure| ≤
      2 * ‖f‖ * ‖g‖ := by
  rw [← inner_initialHiddenKickPointKernelWeightL2_eq_integral hn fixed x f g]
  calc
    |inner ℝ f (initialHiddenKickPointKernelWeightL2 hn fixed x g)| ≤
        ‖f‖ * ‖initialHiddenKickPointKernelWeightL2 hn fixed x g‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * (2 * ‖g‖) :=
      mul_le_mul_of_nonneg_left
        (norm_initialHiddenKickPointKernelWeightL2_le hn fixed x g) (norm_nonneg _)
    _ = 2 * ‖f‖ * ‖g‖ := by ring

private theorem initialResidualOffset_memLpTwo {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (htarget : Continuous target) :
    MemLp (initialResidualOffset e target) 2 normalizedIntervalMeasure := by
  unfold initialResidualOffset
  have hcontinuous : Continuous (fun y ↦ initialOutputBiasFromEnvironment e - target y) :=
    continuous_const.sub htarget
  rw [memLp_two_iff_integrable_sq hcontinuous.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact (hcontinuous.pow 2).integrableOn_Icc.smul_measure (by norm_num)

/-- The amplitude-free initialization residual in the normalized source
`L²` space. -/
def initialResidualOffsetL2 {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (initialResidualOffset_memLpTwo e target htarget).toLp (initialResidualOffset e target)

theorem initialResidualOffsetL2_coeFn_ae {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (htarget : Continuous target) :
    initialResidualOffsetL2 e target htarget =ᵐ[normalizedIntervalMeasure]
      initialResidualOffset e target :=
  (initialResidualOffset_memLpTwo e target htarget).coeFn_toLp

private theorem standardized_physicalInitialAmplitudeOfEuclidean_eq {n : ℕ} (hn : n ≠ 0)
    (xi : InitialAmplitudeEuclideanSpace n) :
    (EuclideanSpace.equiv (Fin n) ℝ).symm
      (Real.sqrt (n : ℝ) • physicalInitialAmplitudeOfEuclidean xi) = xi := by
  have hpos : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  unfold physicalInitialAmplitudeOfEuclidean
  rw [smul_smul, mul_inv_cancel₀ hsqrt]
  simp

private theorem initializationOutputAmplitudeVector_eq_physical_standardized {n r : ℕ}
    (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) :
    initializationOutputAmplitudeVector n r z = physicalInitialAmplitudeOfEuclidean
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) := by
  have hpos : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  rw [initializationStandardizedOutputAmplitudeEuclideanVector_eq_sqrt_smul]
  change initializationOutputAmplitudeVector n r z =
    (Real.sqrt (n : ℝ))⁻¹ • (EuclideanSpace.equiv (Fin n) ℝ)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm
        (Real.sqrt (n : ℝ) • initializationOutputAmplitudeVector n r z))
  rw [(EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply, smul_smul,
    inv_mul_cancel₀ hsqrt, one_smul]

private theorem integrable_initialHiddenKickScore_integrand_of_L2 {n r : ℕ}
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    Integrable (fun y ↦
      (initialResidualOffset e target y + initialOutputAmplitudeLinearMap e y a) *
        initialHiddenResponseLinearMap e i y a * innerKernel fixed x y)
      normalizedIntervalMeasure := by
  let d := initialResidualOffsetL2 e target htarget
  let output := initialOutputAmplitudeL2LinearMap e a
  let response := initialHiddenResponseL2LinearMap e i a
  have hsum : MemLp (fun y ↦ d y + output y) 2 normalizedIntervalMeasure :=
    (Lp.memLp d).add (Lp.memLp output)
  have hproduct : Integrable (fun y ↦ (d y + output y) * response y)
      normalizedIntervalMeasure := by
    change Integrable ((fun y ↦ d y + output y) * fun y ↦ response y)
      normalizedIntervalMeasure
    exact hsum.integrable_mul (Lp.memLp response)
  have hweighted : Integrable (fun y ↦
      (d y + output y) * response y * innerKernel fixed x y)
      normalizedIntervalMeasure :=
    hproduct.mul_bdd (continuous_innerKernel_right fixed x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        simpa only [Real.norm_eq_abs] using
          abs_innerKernel_le_two fixed (Nat.pos_of_ne_zero hn) x y)
  refine hweighted.congr ?_
  filter_upwards [initialResidualOffsetL2_coeFn_ae e target htarget,
    initialOutputAmplitudeL2LinearMap_coeFn_ae e a,
    initialHiddenResponseL2LinearMap_coeFn_ae e i a] with y hd houtput hresponse
  rw [hd, houtput, hresponse]

/-- A bound for the joint source field controls its output `L²` component. -/
theorem norm_initialOutputAmplitudeL2LinearMap_le_of_source_bound {n r : ℕ}
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) (A : ℝ)
    (hA : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))‖ ≤ A) :
    ‖initialOutputAmplitudeL2LinearMap e a‖ ≤ A := by
  calc
    ‖initialOutputAmplitudeL2LinearMap e a‖ =
        ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) none‖ := by
      rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_standardized_apply hn e a]
      change ‖initialOutputAmplitudeL2LinearMap e a‖ =
        ‖initialAmplitudeL2HilbertLinearMap e a none‖
      rw [initialAmplitudeL2HilbertLinearMap_apply_none]
    _ ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))‖ :=
      PiLp.norm_apply_le _ none
    _ ≤ A := hA

/-- A bound for the joint source field controls each hidden-response `L²` component. -/
theorem norm_initialHiddenResponseL2LinearMap_le_of_source_bound {n r : ℕ}
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) (i : Fin r) (A : ℝ)
    (hA : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))‖ ≤ A) :
    ‖initialHiddenResponseL2LinearMap e i a‖ ≤ A := by
  calc
    ‖initialHiddenResponseL2LinearMap e i a‖ =
        ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) (some i)‖ := by
      rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_standardized_apply hn e a]
      change ‖initialHiddenResponseL2LinearMap e i a‖ =
        ‖initialAmplitudeL2HilbertLinearMap e a (some i)‖
      rw [initialAmplitudeL2HilbertLinearMap_apply_some]
    _ ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))‖ :=
      PiLp.norm_apply_le _ (some i)
    _ ≤ A := hA

private theorem abs_integral_initialResidualOffset_mul_hiddenResponse_mul_innerKernel_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (a : Fin n → ℝ)
    (htarget : Continuous target) :
    |∫ y, initialResidualOffset e target y * initialHiddenResponseLinearMap e i y a *
        innerKernel fixed x y ∂normalizedIntervalMeasure| ≤
      2 * ‖initialResidualOffsetL2 e target htarget‖ *
        ‖initialHiddenResponseL2LinearMap e i a‖ := by
  calc
    |∫ y, initialResidualOffset e target y * initialHiddenResponseLinearMap e i y a *
        innerKernel fixed x y ∂normalizedIntervalMeasure| =
        |∫ y, initialResidualOffsetL2 e target htarget y *
          initialHiddenResponseL2LinearMap e i a y * innerKernel fixed x y
          ∂normalizedIntervalMeasure| := by
      congr 1
      apply integral_congr_ae
      filter_upwards [initialResidualOffsetL2_coeFn_ae e target htarget,
        initialHiddenResponseL2LinearMap_coeFn_ae e i a] with y hd hresponse
      rw [hd, hresponse]
    _ ≤ _ := abs_integral_mul_mul_innerKernel_le_two_mul_norm_mul_norm hn fixed x _ _

private theorem abs_integral_initialOutput_mul_hiddenResponse_mul_innerKernel_le
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r)
    (a b : Fin n → ℝ) :
    |∫ y, initialOutputAmplitudeLinearMap e y a * initialHiddenResponseLinearMap e i y b *
        innerKernel fixed x y ∂normalizedIntervalMeasure| ≤
      2 * ‖initialOutputAmplitudeL2LinearMap e a‖ *
        ‖initialHiddenResponseL2LinearMap e i b‖ := by
  calc
    |∫ y, initialOutputAmplitudeLinearMap e y a * initialHiddenResponseLinearMap e i y b *
        innerKernel fixed x y ∂normalizedIntervalMeasure| =
        |∫ y, initialOutputAmplitudeL2LinearMap e a y *
          initialHiddenResponseL2LinearMap e i b y * innerKernel fixed x y
          ∂normalizedIntervalMeasure| := by
      congr 1
      apply integral_congr_ae
      filter_upwards [initialOutputAmplitudeL2LinearMap_coeFn_ae e a,
        initialHiddenResponseL2LinearMap_coeFn_ae e i b] with y houtput hresponse
      rw [houtput, hresponse]
    _ ≤ _ := abs_integral_mul_mul_innerKernel_le_two_mul_norm_mul_norm hn fixed x _ _

/-- Exact four-term cancellation for adding a complementary initialized
amplitude block.  The identity is kept separate from the scalar bound below
so later tail estimates can reuse it with sharper coordinatewise controls. -/
theorem initialHiddenKickPointScore_add_sub_eq_four_sourceTerms {n r : ℕ}
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r)
    (aHigh aComplement : Fin n → ℝ) (htarget : Continuous target) :
    initialHiddenKickPointScore e target (aHigh + aComplement) fixed x i -
        initialHiddenKickPointScore e target aHigh fixed x i =
      (∫ y, initialResidualOffset e target y *
          initialHiddenResponseLinearMap e i y aComplement * innerKernel fixed x y
          ∂normalizedIntervalMeasure) +
        (∫ y, initialOutputAmplitudeLinearMap e y aHigh *
          initialHiddenResponseLinearMap e i y aComplement * innerKernel fixed x y
          ∂normalizedIntervalMeasure) +
        (∫ y, initialOutputAmplitudeLinearMap e y aComplement *
          initialHiddenResponseLinearMap e i y aHigh * innerKernel fixed x y
          ∂normalizedIntervalMeasure) +
        ∫ y, initialOutputAmplitudeLinearMap e y aComplement *
          initialHiddenResponseLinearMap e i y aComplement * innerKernel fixed x y
          ∂normalizedIntervalMeasure := by
  have hfull := integrable_initialHiddenKickScore_integrand_of_L2 hn e target
    (aHigh + aComplement) fixed x i htarget
  have hhigh := integrable_initialHiddenKickScore_integrand_of_L2 hn e target
    aHigh fixed x i htarget
  let d := initialResidualOffsetL2 e target htarget
  let outputHigh := initialOutputAmplitudeL2LinearMap e aHigh
  let outputComplement := initialOutputAmplitudeL2LinearMap e aComplement
  let responseHigh := initialHiddenResponseL2LinearMap e i aHigh
  let responseComplement := initialHiddenResponseL2LinearMap e i aComplement
  have h1 := integrable_mul_mul_innerKernel hn fixed x d responseComplement
  have h2 := integrable_mul_mul_innerKernel hn fixed x outputHigh responseComplement
  have h3 := integrable_mul_mul_innerKernel hn fixed x outputComplement responseHigh
  have h4 := integrable_mul_mul_innerKernel hn fixed x outputComplement responseComplement
  have h1direct :
      (∫ y, d y * responseComplement y * innerKernel fixed x y
        ∂normalizedIntervalMeasure) =
        ∫ y, initialResidualOffset e target y *
          initialHiddenResponseLinearMap e i y aComplement * innerKernel fixed x y
          ∂normalizedIntervalMeasure := by
    apply integral_congr_ae
    filter_upwards [initialResidualOffsetL2_coeFn_ae e target htarget,
      initialHiddenResponseL2LinearMap_coeFn_ae e i aComplement] with y hd hresponse
    rw [hd, hresponse]
  have h2direct :
      (∫ y, outputHigh y * responseComplement y * innerKernel fixed x y
        ∂normalizedIntervalMeasure) =
        ∫ y, initialOutputAmplitudeLinearMap e y aHigh *
          initialHiddenResponseLinearMap e i y aComplement * innerKernel fixed x y
          ∂normalizedIntervalMeasure := by
    apply integral_congr_ae
    filter_upwards [initialOutputAmplitudeL2LinearMap_coeFn_ae e aHigh,
      initialHiddenResponseL2LinearMap_coeFn_ae e i aComplement] with y houtput hresponse
    rw [houtput, hresponse]
  have h3direct :
      (∫ y, outputComplement y * responseHigh y * innerKernel fixed x y
        ∂normalizedIntervalMeasure) =
        ∫ y, initialOutputAmplitudeLinearMap e y aComplement *
          initialHiddenResponseLinearMap e i y aHigh * innerKernel fixed x y
          ∂normalizedIntervalMeasure := by
    apply integral_congr_ae
    filter_upwards [initialOutputAmplitudeL2LinearMap_coeFn_ae e aComplement,
      initialHiddenResponseL2LinearMap_coeFn_ae e i aHigh] with y houtput hresponse
    rw [houtput, hresponse]
  have h4direct :
      (∫ y, outputComplement y * responseComplement y * innerKernel fixed x y
        ∂normalizedIntervalMeasure) =
        ∫ y, initialOutputAmplitudeLinearMap e y aComplement *
          initialHiddenResponseLinearMap e i y aComplement * innerKernel fixed x y
          ∂normalizedIntervalMeasure := by
    apply integral_congr_ae
    filter_upwards [initialOutputAmplitudeL2LinearMap_coeFn_ae e aComplement,
      initialHiddenResponseL2LinearMap_coeFn_ae e i aComplement] with y houtput hresponse
    rw [houtput, hresponse]
  unfold initialHiddenKickPointScore initialHiddenKickScore
  rw [← integral_sub hfull hhigh]
  calc
    ∫ y,
        (initialResidualOffset e target y + initialOutputAmplitudeLinearMap e y
          (aHigh + aComplement)) *
          initialHiddenResponseLinearMap e i y (aHigh + aComplement) *
          innerKernel fixed x y -
        (initialResidualOffset e target y + initialOutputAmplitudeLinearMap e y aHigh) *
          initialHiddenResponseLinearMap e i y aHigh * innerKernel fixed x y
        ∂normalizedIntervalMeasure =
        ∫ y, d y * responseComplement y * innerKernel fixed x y +
          outputHigh y * responseComplement y * innerKernel fixed x y +
          outputComplement y * responseHigh y * innerKernel fixed x y +
          outputComplement y * responseComplement y * innerKernel fixed x y
          ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards [initialResidualOffsetL2_coeFn_ae e target htarget,
        initialOutputAmplitudeL2LinearMap_coeFn_ae e aHigh,
        initialOutputAmplitudeL2LinearMap_coeFn_ae e aComplement,
        initialHiddenResponseL2LinearMap_coeFn_ae e i aHigh,
        initialHiddenResponseL2LinearMap_coeFn_ae e i aComplement] with y hd houtputHigh
          houtputComplement hresponseHigh hresponseComplement
      rw [hd, houtputHigh, houtputComplement, hresponseHigh, hresponseComplement]
      simp only [map_add]
      ring
    _ =
        (∫ y, d y * responseComplement y * innerKernel fixed x y
          ∂normalizedIntervalMeasure) +
          (∫ y, outputHigh y * responseComplement y * innerKernel fixed x y
            ∂normalizedIntervalMeasure) +
          (∫ y, outputComplement y * responseHigh y * innerKernel fixed x y
            ∂normalizedIntervalMeasure) +
          ∫ y, outputComplement y * responseComplement y * innerKernel fixed x y
            ∂normalizedIntervalMeasure := by
      calc
        _ = ∫ y,
            (((fun y ↦ d y * responseComplement y * innerKernel fixed x y) +
                fun y ↦ outputHigh y * responseComplement y * innerKernel fixed x y) +
              ((fun y ↦ outputComplement y * responseHigh y * innerKernel fixed x y) +
                fun y ↦ outputComplement y * responseComplement y * innerKernel fixed x y)) y
              ∂normalizedIntervalMeasure := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y ↦ by
            simp only [Pi.add_apply]
            ring
        _ = _ := by
          change (∫ y,
            ((fun y ↦ d y * responseComplement y * innerKernel fixed x y) +
              fun y ↦ outputHigh y * responseComplement y * innerKernel fixed x y) y +
              ((fun y ↦ outputComplement y * responseHigh y * innerKernel fixed x y) +
                fun y ↦ outputComplement y * responseComplement y * innerKernel fixed x y) y
              ∂normalizedIntervalMeasure) = _
          rw [integral_add (h1.add h2) (h3.add h4)]
          simp only [Pi.add_apply]
          rw [integral_add h1 h2, integral_add h3 h4]
          ring
    _ = _ := by
      rw [h1direct, h2direct, h3direct, h4direct]

/-- A source `L²` bound for the high block and its complementary block
controls the exact, unfrozen point-score perturbation with the sharp four-term
factor `2 * E * (D + 2 * H + E)`. -/
theorem abs_initialHiddenKickPointScore_add_sub_le_of_sourceL2_bounds {n r : ℕ}
    (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r)
    (aHigh aComplement : Fin n → ℝ) (D H E : ℝ) (htarget : Continuous target)
    (hD : ‖initialResidualOffsetL2 e target htarget‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aHigh))‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))‖ ≤ E) :
    |initialHiddenKickPointScore e target (aHigh + aComplement) fixed x i -
        initialHiddenKickPointScore e target aHigh fixed x i| ≤
      2 * E * (D + 2 * H + E) := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hH0 : 0 ≤ H := (norm_nonneg _).trans
    (norm_initialOutputAmplitudeL2LinearMap_le_of_source_bound hn e aHigh H hH)
  have hE0 : 0 ≤ E := (norm_nonneg _).trans
    (norm_initialOutputAmplitudeL2LinearMap_le_of_source_bound hn e aComplement E hE)
  have houtputHigh := norm_initialOutputAmplitudeL2LinearMap_le_of_source_bound
    hn e aHigh H hH
  have hresponseHigh := norm_initialHiddenResponseL2LinearMap_le_of_source_bound
    hn e aHigh i H hH
  have houtputComplement := norm_initialOutputAmplitudeL2LinearMap_le_of_source_bound
    hn e aComplement E hE
  have hresponseComplement := norm_initialHiddenResponseL2LinearMap_le_of_source_bound
    hn e aComplement i E hE
  have hterm1 :=
    abs_integral_initialResidualOffset_mul_hiddenResponse_mul_innerKernel_le
      hn e target fixed x i aComplement htarget
  have hterm2 := abs_integral_initialOutput_mul_hiddenResponse_mul_innerKernel_le
    hn e fixed x i aHigh aComplement
  have hterm3 := abs_integral_initialOutput_mul_hiddenResponse_mul_innerKernel_le
    hn e fixed x i aComplement aHigh
  have hterm4 := abs_integral_initialOutput_mul_hiddenResponse_mul_innerKernel_le
    hn e fixed x i aComplement aComplement
  let term1 : ℝ := ∫ y, initialResidualOffset e target y *
    initialHiddenResponseLinearMap e i y aComplement * innerKernel fixed x y
    ∂normalizedIntervalMeasure
  let term2 : ℝ := ∫ y, initialOutputAmplitudeLinearMap e y aHigh *
    initialHiddenResponseLinearMap e i y aComplement * innerKernel fixed x y
    ∂normalizedIntervalMeasure
  let term3 : ℝ := ∫ y, initialOutputAmplitudeLinearMap e y aComplement *
    initialHiddenResponseLinearMap e i y aHigh * innerKernel fixed x y
    ∂normalizedIntervalMeasure
  let term4 : ℝ := ∫ y, initialOutputAmplitudeLinearMap e y aComplement *
    initialHiddenResponseLinearMap e i y aComplement * innerKernel fixed x y
    ∂normalizedIntervalMeasure
  have hterm1' : |term1| ≤ 2 * ‖initialResidualOffsetL2 e target htarget‖ *
      ‖initialHiddenResponseL2LinearMap e i aComplement‖ := by
    simpa only [term1] using hterm1
  have hterm2' : |term2| ≤ 2 * ‖initialOutputAmplitudeL2LinearMap e aHigh‖ *
      ‖initialHiddenResponseL2LinearMap e i aComplement‖ := by
    simpa only [term2] using hterm2
  have hterm3' : |term3| ≤ 2 * ‖initialOutputAmplitudeL2LinearMap e aComplement‖ *
      ‖initialHiddenResponseL2LinearMap e i aHigh‖ := by
    simpa only [term3] using hterm3
  have hterm4' : |term4| ≤ 2 * ‖initialOutputAmplitudeL2LinearMap e aComplement‖ *
      ‖initialHiddenResponseL2LinearMap e i aComplement‖ := by
    simpa only [term4] using hterm4
  have hbound1 : |term1| ≤ 2 * D * E := hterm1'.trans <| by
    calc
      2 * ‖initialResidualOffsetL2 e target htarget‖ *
          ‖initialHiddenResponseL2LinearMap e i aComplement‖ ≤
          2 * D * ‖initialHiddenResponseL2LinearMap e i aComplement‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD (by norm_num)) (norm_nonneg _)
      _ ≤ 2 * D * E :=
        mul_le_mul_of_nonneg_left hresponseComplement (mul_nonneg (by norm_num) hD0)
  have hbound2 : |term2| ≤ 2 * H * E := hterm2'.trans <| by
    calc
      2 * ‖initialOutputAmplitudeL2LinearMap e aHigh‖ *
          ‖initialHiddenResponseL2LinearMap e i aComplement‖ ≤
          2 * H * ‖initialHiddenResponseL2LinearMap e i aComplement‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left houtputHigh (by norm_num)) (norm_nonneg _)
      _ ≤ 2 * H * E :=
        mul_le_mul_of_nonneg_left hresponseComplement (mul_nonneg (by norm_num) hH0)
  have hbound3 : |term3| ≤ 2 * E * H := hterm3'.trans <| by
    calc
      2 * ‖initialOutputAmplitudeL2LinearMap e aComplement‖ *
          ‖initialHiddenResponseL2LinearMap e i aHigh‖ ≤
          2 * E * ‖initialHiddenResponseL2LinearMap e i aHigh‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left houtputComplement (by norm_num)) (norm_nonneg _)
      _ ≤ 2 * E * H :=
        mul_le_mul_of_nonneg_left hresponseHigh (mul_nonneg (by norm_num) hE0)
  have hbound4 : |term4| ≤ 2 * E * E := hterm4'.trans <| by
    calc
      2 * ‖initialOutputAmplitudeL2LinearMap e aComplement‖ *
          ‖initialHiddenResponseL2LinearMap e i aComplement‖ ≤
          2 * E * ‖initialHiddenResponseL2LinearMap e i aComplement‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left houtputComplement (by norm_num)) (norm_nonneg _)
      _ ≤ 2 * E * E :=
        mul_le_mul_of_nonneg_left hresponseComplement (mul_nonneg (by norm_num) hE0)
  rw [initialHiddenKickPointScore_add_sub_eq_four_sourceTerms
    hn e target fixed x i aHigh aComplement htarget]
  change |term1 + term2 + term3 + term4| ≤ 2 * E * (D + 2 * H + E)
  calc
    |term1 + term2 + term3 + term4| ≤ |term1 + term2 + term3| + |term4| :=
      abs_add_le _ _
    _ ≤ (|term1 + term2| + |term3|) + |term4| :=
      by nlinarith [abs_add_le (term1 + term2) term3]
    _ ≤ ((|term1| + |term2|) + |term3|) + |term4| :=
      by nlinarith [abs_add_le term1 term2]
    _ ≤ (2 * D * E + 2 * H * E + 2 * E * H) + 2 * E * E :=
      add_le_add (add_le_add (add_le_add hbound1 hbound2) hbound3) hbound4
    _ = 2 * E * (D + 2 * H + E) := by ring

/-- The deterministic source-score bridge for any split of the standardized
initial amplitude.  It compares the actual first `etaKick` hidden coordinate
with the frozen-high one; no probability or tail assertion is used here. -/
theorem abs_hiddenCoordinate_etaKick_sub_frozenHigh_le_of_split_sourceL2_bounds
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0) (expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (high complement : InitialAmplitudeEuclideanSpace n)
    (hsplit : high + complement = initializationStandardizedOutputAmplitudeEuclideanVector n r z)
    (x : ℝ) (i : Fin r) (D H E : ℝ)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      high‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      complement‖ ≤ E) :
    |hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) i x -
      hiddenCoordinate
        (decodeInitialization
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z)
            high)).1
        (simultaneousStep
          (decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSample
              (nonAmplitudeEnvironmentTuple n r z)
              high)).2
          (populationGradient
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z)
                high)).1
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z)
                high)).2
            target.eval)
          (etaKick n r expansion)) i x| ≤
      Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)) := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let frozen := initializationPostFirstKickStrictFrozenHighSample e high
  have hphysical : initializationOutputAmplitudeVector n r z =
      physicalInitialAmplitudeOfEuclidean high +
        physicalInitialAmplitudeOfEuclidean complement := by
    calc
      initializationOutputAmplitudeVector n r z = physicalInitialAmplitudeOfEuclidean
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) :=
        initializationOutputAmplitudeVector_eq_physical_standardized hn z
      _ = physicalInitialAmplitudeOfEuclidean (high + complement) := by rw [hsplit]
      _ = physicalInitialAmplitudeOfEuclidean high +
          physicalInitialAmplitudeOfEuclidean complement := by
        unfold physicalInitialAmplitudeOfEuclidean
        rw [map_add, smul_add]
  have hfrozenAmplitude : initializationOutputAmplitudeVector n r frozen =
      physicalInitialAmplitudeOfEuclidean high := by
    dsimp only [frozen]
    rw [initializationPostFirstKickStrictFrozenHighSample,
      initializationOutputAmplitudeVector_nonAmplitudeEnvironmentAmplitudeLift]
    rfl
  have hfrozenEnvironment : nonAmplitudeEnvironmentTuple n r frozen = e := by
    dsimp only [frozen]
    exact nonAmplitudeEnvironmentTuple_postFirstKickStrictFrozenHighSample e high
  have hfixed : (decodeInitialization z).1 = (decodeInitialization frozen).1 := by
    dsimp only [frozen, e]
    exact decodeInitialization_fixed_eq_postFirstKickStrictFrozenHighSample z high
  have hsourceHigh :
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm
          (Real.sqrt (n : ℝ) • physicalInitialAmplitudeOfEuclidean high))‖ ≤ H := by
    rw [standardized_physicalInitialAmplitudeOfEuclidean_eq hn high]
    simpa only [e] using hH
  have hsourceComplement :
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm
          (Real.sqrt (n : ℝ) • physicalInitialAmplitudeOfEuclidean complement))‖ ≤ E := by
    rw [standardized_physicalInitialAmplitudeOfEuclidean_eq hn complement]
    simpa only [e] using hE
  have hscore := abs_initialHiddenKickPointScore_add_sub_le_of_sourceL2_bounds
    hn e target.eval (decodeInitialization z).1 x i
    (physicalInitialAmplitudeOfEuclidean high)
    (physicalInitialAmplitudeOfEuclidean complement) D H E target.continuous_eval
    (by simpa only [e] using hD) hsourceHigh hsourceComplement
  have hscoreActual :
      |initialHiddenKickPointScore e target.eval (initializationOutputAmplitudeVector n r z)
          (decodeInitialization z).1 x i -
        initialHiddenKickPointScore e target.eval (physicalInitialAmplitudeOfEuclidean high)
          (decodeInitialization z).1 x i| ≤
        2 * E * (D + 2 * H + E) := by
    rw [hphysical]
    exact hscore
  have hactualStep :
      hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i x -
        initialHiddenCoordinateFromEnvironment e i x =
        -Real.sqrt (r : ℝ) * expansion *
          initialHiddenKickPointScore e target.eval
            (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i := by
    simpa only [e] using initialHiddenCoordinate_populationGradientStep_etaKick_sub_eq_score
      z target.continuous_eval hn expansion x i
  have hfrozenStep := initialHiddenCoordinate_populationGradientStep_etaKick_sub_eq_score
    frozen target.continuous_eval hn expansion x i
  rw [hfrozenEnvironment, hfrozenAmplitude] at hfrozenStep
  have hfrozenScoreFixed :
      initialHiddenKickPointScore e target.eval (physicalInitialAmplitudeOfEuclidean high)
          (decodeInitialization frozen).1 x i =
        initialHiddenKickPointScore e target.eval (physicalInitialAmplitudeOfEuclidean high)
          (decodeInitialization z).1 x i := by
    rw [← hfixed]
  change |hiddenCoordinate (decodeInitialization z).1
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        (etaKick n r expansion)) i x -
      hiddenCoordinate (decodeInitialization frozen).1
        (simultaneousStep (decodeInitialization frozen).2
          (populationGradient (decodeInitialization frozen).1
            (decodeInitialization frozen).2 target.eval)
          (etaKick n r expansion)) i x| ≤
      Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))
  have hpost :
      hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            (etaKick n r expansion)) i x -
        hiddenCoordinate (decodeInitialization frozen).1
          (simultaneousStep (decodeInitialization frozen).2
            (populationGradient (decodeInitialization frozen).1
              (decodeInitialization frozen).2 target.eval)
            (etaKick n r expansion)) i x =
        -Real.sqrt (r : ℝ) * expansion *
          (initialHiddenKickPointScore e target.eval (initializationOutputAmplitudeVector n r z)
            (decodeInitialization z).1 x i -
          initialHiddenKickPointScore e target.eval (physicalInitialAmplitudeOfEuclidean high)
            (decodeInitialization z).1 x i) := by
    calc
      _ =
          (hiddenCoordinate (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval)
                (etaKick n r expansion)) i x -
            initialHiddenCoordinateFromEnvironment e i x) -
          (hiddenCoordinate (decodeInitialization frozen).1
              (simultaneousStep (decodeInitialization frozen).2
                (populationGradient (decodeInitialization frozen).1
                  (decodeInitialization frozen).2 target.eval)
                (etaKick n r expansion)) i x -
            initialHiddenCoordinateFromEnvironment e i x) := by ring
      _ =
          (-Real.sqrt (r : ℝ) * expansion *
            initialHiddenKickPointScore e target.eval
              (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) -
          (-Real.sqrt (r : ℝ) * expansion *
            initialHiddenKickPointScore e target.eval
              (physicalInitialAmplitudeOfEuclidean high)
              (decodeInitialization frozen).1 x i) := by
        rw [hactualStep, hfrozenStep]
      _ = _ := by rw [hfrozenScoreFixed]; ring
  rw [hpost, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg (r : ℝ))]
  exact mul_le_mul_of_nonneg_left hscoreActual
    (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))

/-- The preceding split bridge specialized to the measurable strict
source-amplitude compression. -/
theorem abs_hiddenCoordinate_etaKick_sub_postFirstKickStrictFrozenHigh_le_of_sourceL2_bounds
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0) (tau expansion : ℝ)
    (z : InitializationCoordinate n r → ℝ) (x : ℝ) (i : Fin r) (D H E : ℝ)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ E) :
    |hiddenCoordinate (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          (etaKick n r expansion)) i x -
      hiddenCoordinate
        (decodeInitialization
          (initializationPostFirstKickStrictFrozenHighSample
            (nonAmplitudeEnvironmentTuple n r z)
            (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)).1
        (simultaneousStep
          (decodeInitialization
            (initializationPostFirstKickStrictFrozenHighSample
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)).2
          (populationGradient
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)).1
            (decodeInitialization
              (initializationPostFirstKickStrictFrozenHighSample
                (nonAmplitudeEnvironmentTuple n r z)
                (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)).2
            target.eval)
          (etaKick n r expansion)) i x| ≤
      Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)) := by
  apply abs_hiddenCoordinate_etaKick_sub_frozenHigh_le_of_split_sourceL2_bounds
    target hn expansion z
    (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
    (initializationActualStrictComplement (n := n) (r := r) M tau z)
  · change
      (sourceActualCompressionStrictHighProjectionMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) +
        (sourceActualCompressionStrictHighComplementMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
        initializationStandardizedOutputAmplitudeEuclideanVector n r z
    exact sourceActualCompressionStrictHighProjection_add_complement_apply
      (nonAmplitudeEnvironmentTuple n r z) tau
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  · exact hD
  · exact hH
  · exact hE

end

end MMNNTrain
