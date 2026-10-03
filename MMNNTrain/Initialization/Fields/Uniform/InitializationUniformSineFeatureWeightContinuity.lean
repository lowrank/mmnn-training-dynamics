import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformSineFeatureHilbertIdentity
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberTargetBasisTestMeanContinuity

/-!
Continuity of the radial factor in the limiting Gaussian-chord kernel.

This lets the compact moment argument use the literal radial-weighted target
density.  It does not perform the Gaussian-series interchange that would
produce that density's power-moment hypotheses.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The squared sine-feature norm is nonnegative. -/
theorem uniformSineFeatureNormSq_nonneg (x : ℝ) : 0 ≤ uniformSineFeatureNormSq x := by
  unfold uniformSineFeatureNormSq
  apply integral_nonneg
  intro u
  exact sq_nonneg _

/-- The radial Gaussian factor is at most one. -/
theorem uniformSineFeatureGaussianWeight_le_one (x : ℝ) :
    uniformSineFeatureGaussianWeight x ≤ 1 := by
  unfold uniformSineFeatureGaussianWeight
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (uniformSineFeatureNormSq_nonneg x))
    (by norm_num)

/-- The squared uniform sine-feature norm varies continuously with the
source point. -/
theorem continuous_uniformSineFeatureNormSq : Continuous uniformSineFeatureNormSq := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ normalizedIntervalMeasure)
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  change Continuous fun x : ℝ ↦
    ∫ u, Real.sin (u 0 * x + u 1) ^ 2 ∂μ
  apply continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
  · intro x
    have hmeas : Measurable (fun u : Fin 2 → ℝ ↦ Real.sin (u 0 * x + u 1) ^ 2) := by
      fun_prop
    exact hmeas.aestronglyMeasurable
  · intro x
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    simpa only [one_pow] using
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (Real.abs_sin_le_one _)
  · exact integrable_const _
  · filter_upwards with u
    fun_prop

/-- The positive radial factor in the limiting kernel is continuous on the
whole real source line. -/
theorem continuous_uniformSineFeatureGaussianWeight :
    Continuous uniformSineFeatureGaussianWeight := by
  unfold uniformSineFeatureGaussianWeight
  exact Real.continuous_exp.comp (continuous_uniformSineFeatureNormSq.neg.div_const 18)

/-- The global radial-weighted linear combination of the two literal target
representatives. -/
def uniformSineFeatureTargetDensity
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  uniformSineFeatureGaussianWeight x *
    ∑ i, a i * target.centeredTargetL2BasisRepresentative i x

/-- A pointwise bound for the radial-weighted two-target density. -/
def uniformSineFeatureTargetDensityBound
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ) : ℝ :=
  ∑ i, |a i| * target.centeredTargetL2BasisRepresentativeEnvelope

/-- The radial-weighted target density is continuous on the source line. -/
theorem continuous_uniformSineFeatureTargetDensity
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ) :
    Continuous (uniformSineFeatureTargetDensity target a) := by
  unfold uniformSineFeatureTargetDensity
  exact continuous_uniformSineFeatureGaussianWeight.mul
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      (target.continuous_centeredTargetL2BasisRepresentative i))

/-- The explicit target-density bound is nonnegative. -/
theorem uniformSineFeatureTargetDensityBound_nonneg
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ) :
    0 ≤ uniformSineFeatureTargetDensityBound target a := by
  unfold uniformSineFeatureTargetDensityBound
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (abs_nonneg _) target.centeredTargetL2BasisRepresentativeEnvelope_nonneg

/-- The literal radial-weighted target density obeys its finite explicit
pointwise envelope. -/
theorem abs_uniformSineFeatureTargetDensity_le_bound
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ) (x : ℝ) :
    |uniformSineFeatureTargetDensity target a x| ≤
      uniformSineFeatureTargetDensityBound target a := by
  have hsum : |∑ i, a i * target.centeredTargetL2BasisRepresentative i x| ≤
      uniformSineFeatureTargetDensityBound target a := by
    calc
      |∑ i, a i * target.centeredTargetL2BasisRepresentative i x| ≤
          ∑ i, |a i * target.centeredTargetL2BasisRepresentative i x| :=
        Finset.abs_sum_le_sum_abs _ Finset.univ
      _ = ∑ i, |a i| * |target.centeredTargetL2BasisRepresentative i x| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul]
      _ ≤ ∑ i, |a i| * target.centeredTargetL2BasisRepresentativeEnvelope := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (target.abs_centeredTargetL2BasisRepresentative_le_envelope i x) (abs_nonneg _)
      _ = uniformSineFeatureTargetDensityBound target a := rfl
  unfold uniformSineFeatureTargetDensity
  rw [abs_mul, abs_of_nonneg (uniformSineFeatureGaussianWeight_pos x).le]
  calc
    uniformSineFeatureGaussianWeight x *
        |∑ i, a i * target.centeredTargetL2BasisRepresentative i x| ≤
      1 * uniformSineFeatureTargetDensityBound target a :=
      mul_le_mul (uniformSineFeatureGaussianWeight_le_one x) hsum (abs_nonneg _)
        (by norm_num)
    _ = uniformSineFeatureTargetDensityBound target a := one_mul _

/-- The radial factor restricted to the compact training interval. -/
def uniformSineFeatureCompactGaussianWeight : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ uniformSineFeatureGaussianWeight x,
    continuous_uniformSineFeatureGaussianWeight.comp continuous_subtype_val⟩

/-- The literal continuous density obtained from a two-target coefficient
vector after multiplying by the positive radial Gaussian factor. -/
def uniformSineFeatureCompactTargetDensity
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ uniformSineFeatureTargetDensity target a x,
    (continuous_uniformSineFeatureTargetDensity target a).comp continuous_subtype_val⟩

/-- The compact target density is exactly the radial-weighted target
representative pointwise. -/
theorem uniformSineFeatureCompactTargetDensity_apply
    (target : RealTrigPolynomial) (a : Fin 2 → ℝ) (x : Set.Icc (-1 : ℝ) 1) :
    uniformSineFeatureCompactTargetDensity target a x =
      uniformSineFeatureGaussianWeight x *
        ∑ i, a i * target.centeredTargetL2BasisRepresentative i x := by
  rfl

end

end MMNNTrain
