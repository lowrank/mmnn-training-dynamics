import MMNNTrain.InitializationOuterFeatureMatrixFiberTargetBasisTestReferenceLimit
import MMNNTrain.InitializationUniformSineFeatureSeriesControl
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Term-by-term integration of the limiting sine-feature Gaussian series.

The exponential series is uniformly controlled in the preceding module.  Here
that control is applied to the actual two-target limiting matrix.  The result
reduces strict positive definiteness to the positivity of its tensor moments;
it does not assert that those moments have yet been identified or are
strictly positive.
-/

namespace MMNNTrain

open Filter MeasureTheory Set

noncomputable section

namespace RealTrigPolynomial

/-- The radial-weighted product of two literal target representatives. -/
def diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand
    (target : RealTrigPolynomial) (i j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  (uniformSineFeatureGaussianWeight p.1 * target.centeredTargetL2BasisRepresentative i p.1) *
    (uniformSineFeatureGaussianWeight p.2 * target.centeredTargetL2BasisRepresentative j p.2)

/-- The `m`-th source-integral term in the limiting two-target kernel series. -/
def diagonalTargetBasisTestPopulationReferenceLimitSeriesTerm
    (target : RealTrigPolynomial) (m : ℕ) (i j : Fin 2) : ℝ :=
  ∫ p : ℝ × ℝ,
    uniformSineFeatureExponentialTerm m p.1 p.2 *
      diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand target i j p
    ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)

private theorem measurable_diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand
    (target : RealTrigPolynomial) (i j : Fin 2) :
    Measurable (diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand target i j) := by
  unfold diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand
  exact
    ((continuous_uniformSineFeatureGaussianWeight.measurable.comp measurable_fst).mul
      ((target.measurable_centeredTargetL2BasisRepresentative i).comp measurable_fst)).mul
        ((continuous_uniformSineFeatureGaussianWeight.measurable.comp measurable_snd).mul
          ((target.measurable_centeredTargetL2BasisRepresentative j).comp measurable_snd))

private theorem abs_diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand_le
    (target : RealTrigPolynomial) (i j : Fin 2) (p : ℝ × ℝ) :
    |diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand target i j p| ≤
      target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hleft (k : Fin 2) (x : ℝ) :
      |uniformSineFeatureGaussianWeight x *
          target.centeredTargetL2BasisRepresentative k x| ≤ C := by
    rw [abs_mul, abs_of_nonneg (uniformSineFeatureGaussianWeight_pos x).le]
    calc
      uniformSineFeatureGaussianWeight x *
          |target.centeredTargetL2BasisRepresentative k x| ≤ 1 * C :=
        mul_le_mul (uniformSineFeatureGaussianWeight_le_one x)
          (target.abs_centeredTargetL2BasisRepresentative_le_envelope k x)
          (abs_nonneg _) zero_le_one
      _ = C := by ring
  unfold diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand
  rw [abs_mul]
  calc
    |uniformSineFeatureGaussianWeight p.1 * target.centeredTargetL2BasisRepresentative i p.1| *
        |uniformSineFeatureGaussianWeight p.2 * target.centeredTargetL2BasisRepresentative j p.2| ≤
        C * C :=
      mul_le_mul (hleft i p.1) (hleft j p.2) (abs_nonneg _) hC
    _ = target.centeredTargetL2BasisRepresentativeEnvelope ^ 2 := by
      dsimp only [C]
      ring

/-- The source-integral series sums to the literal radial-free exponential kernel integral. -/
theorem hasSum_diagonalTargetBasisTestPopulationReferenceLimitSeriesTerm
    (target : RealTrigPolynomial) (i j : Fin 2) :
    HasSum (fun m ↦ diagonalTargetBasisTestPopulationReferenceLimitSeriesTerm target m i j)
      (∫ p : ℝ × ℝ,
        Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
          diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand target i j p
        ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
  let C : ℝ := target.centeredTargetL2BasisRepresentativeEnvelope
  let ν : Measure ℝ := normalizedIntervalMeasure
  let g : ℝ × ℝ → ℝ :=
    diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand target i j
  let F : ℕ → ℝ × ℝ → ℝ := fun m p ↦ uniformSineFeatureExponentialTerm m p.1 p.2 * g p
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  have hC : 0 ≤ C := target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  have hg : Measurable g := by
    simpa only [g] using
      measurable_diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand target i j
  have hG (p : ℝ × ℝ) : |g p| ≤ C ^ 2 := by
    simpa only [g, C] using
      abs_diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand_le target i j p
  have hFmeas (m : ℕ) : AEStronglyMeasurable (F m) (ν.prod ν) := by
    exact ((continuous_uniformSineFeatureExponentialTerm m).measurable.mul hg).aestronglyMeasurable
  have hFbound (m : ℕ) : ∀ᵐ p ∂ν.prod ν, ‖F m p‖ ≤ C ^ 2 * (1 / 9 : ℝ) ^ m / m! := by
    filter_upwards with p
    have hterm := norm_uniformSineFeatureExponentialTerm_le m p.1 p.2
    have hgnorm : ‖g p‖ ≤ C ^ 2 := by
      simpa only [Real.norm_eq_abs] using hG p
    calc
      ‖F m p‖ = ‖uniformSineFeatureExponentialTerm m p.1 p.2‖ * ‖g p‖ := by
        rw [F, norm_mul]
      _ ≤ ((1 / 9 : ℝ) ^ m / m!) * C ^ 2 :=
        mul_le_mul hterm hgnorm (norm_nonneg _) (by positivity)
      _ = C ^ 2 * (1 / 9 : ℝ) ^ m / m! := by ring
  have hsummable : ∀ᵐ p ∂ν.prod ν, Summable fun m ↦ C ^ 2 * (1 / 9 : ℝ) ^ m / m! := by
    filter_upwards with p
    exact (Real.summable_pow_div_factorial (1 / 9 : ℝ)).mul_left (C ^ 2)
  have hintegrable : Integrable (fun _ : ℝ × ℝ ↦
      ∑' m, C ^ 2 * (1 / 9 : ℝ) ^ m / m!) (ν.prod ν) := by
    exact integrable_const _
  have hsum := hasSum_integral_of_dominated_convergence
    (μ := ν.prod ν) (fun m _ ↦ C ^ 2 * (1 / 9 : ℝ) ^ m / m!) hFmeas hFbound hsummable
      hintegrable (by
        filter_upwards with p
        exact (uniformSineFeatureExponentialTerm_hasSum p.1 p.2).mul_right (g p))
  simpa only [F, g, ν, diagonalTargetBasisTestPopulationReferenceLimitSeriesTerm] using hsum

/-- Each literal limiting-matrix entry is one half of its term-by-term integrated
radial-free Gaussian series. -/
theorem diagonalTargetBasisTestPopulationReferenceLimit_apply_eq_half_tsum
    (target : RealTrigPolynomial) (i j : Fin 2) :
    diagonalTargetBasisTestPopulationReferenceLimit target i j =
      (1 / 2 : ℝ) * ∑' m,
        diagonalTargetBasisTestPopulationReferenceLimitSeriesTerm target m i j := by
  calc
    diagonalTargetBasisTestPopulationReferenceLimit target i j =
        ∫ p : ℝ × ℝ,
          (1 / 2 : ℝ) *
            (Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
              diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand target i j p)
          ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
            unfold diagonalTargetBasisTestPopulationReferenceLimit
            apply integral_congr_ae
            filter_upwards with p
            rw [diagonalGaussianChordReferenceLimitKernel_eq_radial_inner]
            unfold diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand
            ring
    _ = (1 / 2 : ℝ) * ∫ p : ℝ × ℝ,
          Real.exp (uniformSineFeatureInner p.1 p.2 / 9) *
            diagonalTargetBasisTestPopulationReferenceLimitWeightedIntegrand target i j p
          ∂(normalizedIntervalMeasure.prod normalizedIntervalMeasure) := by
            rw [integral_const_mul]
    _ = (1 / 2 : ℝ) * ∑' m,
          diagonalTargetBasisTestPopulationReferenceLimitSeriesTerm target m i j := by
            rw [←
              (hasSum_diagonalTargetBasisTestPopulationReferenceLimitSeriesTerm target i j).tsum_eq]

end RealTrigPolynomial

end

end MMNNTrain
