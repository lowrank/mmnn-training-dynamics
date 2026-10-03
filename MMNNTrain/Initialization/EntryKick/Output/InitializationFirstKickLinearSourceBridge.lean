import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreAmplitudePolynomialIntegrability
import MMNNTrain.Initialization.SourceOutput.InitializationSourceAmplitudePointChordPostcomposition

/-!
The source-amplitude realization of the linear part of the first hidden kick.

The exact score has an additional quadratic amplitude term.  This file only
identifies its linear component with a literal source-field postcomposition.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The residual-weighted point section belongs to the normalized source `L²` space. -/
theorem initialHiddenKickResidualWeightedPointSection_memLpTwo {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ)
    (htarget : Continuous target) :
    MemLp (fun y ↦ initialResidualOffset e target y * innerKernel fixed x y) 2
      normalizedIntervalMeasure := by
  unfold initialResidualOffset
  have hcontinuous : Continuous (fun y ↦
      (initialOutputBiasFromEnvironment e - target y) * innerKernel fixed x y) :=
    (continuous_const.sub htarget).mul (continuous_innerKernel_right fixed x)
  rw [memLp_two_iff_integrable_sq hcontinuous.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  exact (hcontinuous.pow 2).integrableOn_Icc.smul_measure (by norm_num)

/-- The normalized `L²` residual-weighted point section. -/
def initialHiddenKickResidualWeightedPointSectionL2 {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ) (htarget : Continuous target) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (initialHiddenKickResidualWeightedPointSection_memLpTwo e target fixed x htarget).toLp
    (fun y ↦ initialResidualOffset e target y * innerKernel fixed x y)

/-- The residual-weighted point section has its defining function as an a.e. representative. -/
theorem initialHiddenKickResidualWeightedPointSectionL2_coeFn_ae {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ)
    (htarget : Continuous target) :
    initialHiddenKickResidualWeightedPointSectionL2 e target fixed x htarget =ᵐ[
      normalizedIntervalMeasure] fun y ↦ initialResidualOffset e target y * innerKernel fixed x y :=
  (initialHiddenKickResidualWeightedPointSection_memLpTwo e target fixed x htarget).coeFn_toLp

/-- Pairing a residual-weighted point section with the physical hidden response gives exactly
the linear amplitude part of the corresponding first-kick point score. -/
theorem inner_initialHiddenKickResidualWeightedPointSectionL2_initialHiddenResponseL2LinearMap
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ) (a : Fin n → ℝ)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (htarget : Continuous target) :
    inner ℝ (initialHiddenKickResidualWeightedPointSectionL2 e target fixed x htarget)
      (initialHiddenResponseL2LinearMap e i a) =
      ∑ l, a l * initialHiddenKickScoreLinearCoefficient e target (innerKernel fixed x) i l := by
  change inner ℝ (initialHiddenKickResidualWeightedPointSectionL2 e target fixed x htarget)
      (∑ l, a l • initialHiddenResponseFeatureL2 e l i) = _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [inner_smul_right]
  congr 1
  rw [L2.inner_def]
  unfold initialHiddenKickScoreLinearCoefficient
  apply integral_congr_ae
  filter_upwards [initialHiddenKickResidualWeightedPointSectionL2_coeFn_ae e target fixed x htarget,
    initialHiddenResponseFeatureL2_coeFn_ae e l i] with y hsection hresponse
  rw [hsection, hresponse, Real.inner_apply]
  ring

/-- On standardized physical amplitudes, the residual-weighted source point postcomposition
is precisely the linear part of the actual first-kick point score. -/
theorem sourceAmplitudeResidualWeightedPointSection_standardized_apply_eq_linear_score
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    sourceAmplitudeHiddenResponseSectionPostcompose i
      (initialHiddenKickResidualWeightedPointSectionL2 e target fixed x htarget)
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) =
      ∑ l, a l * initialHiddenKickScoreLinearCoefficient e target (innerKernel fixed x) i l := by
  rw [sourceAmplitudeHiddenResponseSectionPostcompose_standardized_apply hn e a]
  exact inner_initialHiddenKickResidualWeightedPointSectionL2_initialHiddenResponseL2LinearMap
    e target a fixed x i htarget

/-- The residual-weighted chord section is the difference of its two point sections. -/
def initialHiddenKickResidualWeightedChordSectionL2 {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (htarget : Continuous target) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  initialHiddenKickResidualWeightedPointSectionL2 e target fixed x htarget -
    initialHiddenKickResidualWeightedPointSectionL2 e target fixed y htarget

/-- The source response to a residual-weighted chord is the difference of its point responses. -/
theorem sourceAmplitudeResidualWeightedChordSection_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (htarget : Continuous target)
    (i : Fin r) (f : InitialAmplitudeL2HilbertField r) :
    sourceAmplitudeHiddenResponseSectionPostcompose i
      (initialHiddenKickResidualWeightedChordSectionL2 e target fixed x y htarget) f =
      sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedPointSectionL2 e target fixed x htarget) f -
      sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedPointSectionL2 e target fixed y htarget) f := by
  unfold initialHiddenKickResidualWeightedChordSectionL2
  change inner ℝ
      (initialHiddenKickResidualWeightedPointSectionL2 e target fixed x htarget -
        initialHiddenKickResidualWeightedPointSectionL2 e target fixed y htarget)
      (f (some i)) =
    inner ℝ (initialHiddenKickResidualWeightedPointSectionL2 e target fixed x htarget)
      (f (some i)) -
    inner ℝ (initialHiddenKickResidualWeightedPointSectionL2 e target fixed y htarget)
      (f (some i))
  rw [inner_sub_left]

/-- On standardized physical amplitudes, the residual-weighted source chord postcomposition
is exactly the difference of the two linear point-score components. -/
theorem sourceAmplitudeResidualWeightedChordSection_standardized_apply_eq_linear_score
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    sourceAmplitudeHiddenResponseSectionPostcompose i
      (initialHiddenKickResidualWeightedChordSectionL2 e target fixed x y htarget)
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) =
      (∑ l, a l * initialHiddenKickScoreLinearCoefficient e target (innerKernel fixed x) i l) -
        ∑ l, a l * initialHiddenKickScoreLinearCoefficient e target (innerKernel fixed y) i l := by
  rw [sourceAmplitudeResidualWeightedChordSection_apply,
    sourceAmplitudeResidualWeightedPointSection_standardized_apply_eq_linear_score hn e target a
      fixed x i htarget,
    sourceAmplitudeResidualWeightedPointSection_standardized_apply_eq_linear_score hn e target a
      fixed y i htarget]

/-- The exact point score is its source-Gaussian linear component plus the explicit quadratic
amplitude remainder. -/
theorem initialHiddenKickPointScore_eq_sourceLinear_add_quadratic
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    initialHiddenKickPointScore e target a fixed x i =
      sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedPointSectionL2 e target fixed x htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) +
        ∑ k, ∑ l, a k * a l *
          initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed x) i k l := by
  rw [initialHiddenKickPointScore_eq_amplitude_linear_add_quadratic_of_continuous e target a
    fixed x i htarget]
  rw [← sourceAmplitudeResidualWeightedPointSection_standardized_apply_eq_linear_score
    hn e target a fixed x i htarget]

/-- The exact compactified-chord score is the source-linear chord response plus the difference
of the two explicit quadratic amplitude remainders. -/
theorem initialHiddenKickChordScore_eq_sourceLinear_add_quadraticDifference
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (target : ℝ → ℝ)
    (a : Fin n → ℝ) (fixed : FixedParameters n r) (x y : ℝ) (i : Fin r)
    (htarget : Continuous target) :
    initialHiddenKickChordScore e target a fixed x y i =
      sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) +
        ((∑ k, ∑ l, a k * a l *
          initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed x) i k l) -
          ∑ k, ∑ l, a k * a l *
            initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed y) i k l) := by
  unfold initialHiddenKickChordScore
  rw [initialHiddenKickPointScore_eq_sourceLinear_add_quadratic hn e target a fixed x i htarget,
    initialHiddenKickPointScore_eq_sourceLinear_add_quadratic hn e target a fixed y i htarget]
  calc
    _ = (sourceAmplitudeHiddenResponseSectionPostcompose i
          (initialHiddenKickResidualWeightedPointSectionL2 e target fixed x htarget)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a))) -
        sourceAmplitudeHiddenResponseSectionPostcompose i
          (initialHiddenKickResidualWeightedPointSectionL2 e target fixed y htarget)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • a)))) +
        ((∑ k, ∑ l, a k * a l *
          initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed x) i k l) -
          ∑ k, ∑ l, a k * a l *
            initialHiddenKickScoreQuadraticCoefficient e (innerKernel fixed y) i k l) := by ring
    _ = _ := by
      rw [← sourceAmplitudeResidualWeightedChordSection_apply e target fixed x y htarget i]

end

end MMNNTrain
