import MMNNTrain.Model.Target.TargetL2Space
import MMNNTrain.Model.Analysis.CompactDomination

/-!
The two-generator target subspace used by the manuscript's filter argument.
This records only its concrete `L²` realization; it contains no projection,
parametrix, covariance, or lower-spectral claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The constant-one function belongs to the normalized source `L²` space. -/
theorem one_memLpTwo : MemLp (fun _ : ℝ => (1 : ℝ)) 2 normalizedIntervalMeasure := by
  rw [memLp_two_iff_integrable_sq (continuous_const.aestronglyMeasurable)]
  simpa using integrable_const_normalizedIntervalMeasure (1 : ℝ)

/-- The constant-one element of the normalized source `L²` space. -/
def oneL2 : Lp ℝ 2 normalizedIntervalMeasure :=
  one_memLpTwo.toLp (fun _ : ℝ => (1 : ℝ))

/-- The normalized source `L²` representative of the constant-one function
has norm at most one.  Equality also holds, but this economical form is the
one used by deterministic perturbation estimates. -/
theorem norm_oneL2_le_one : ‖oneL2‖ ≤ 1 := by
  rw [oneL2, Lp.norm_toLp]
  have hbound :
      eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 normalizedIntervalMeasure ≤
        normalizedIntervalMeasure Set.univ ^ (2 : ENNReal).toReal⁻¹ *
          ENNReal.ofReal (1 : ℝ) :=
    eLpNorm_le_of_ae_bound (p := (2 : ENNReal))
      (μ := normalizedIntervalMeasure) (f := fun _ : ℝ => (1 : ℝ))
      (Filter.Eventually.of_forall fun _ => by norm_num)
  have hright :
      (normalizedIntervalMeasure Set.univ ^ (2 : ENNReal).toReal⁻¹ *
        ENNReal.ofReal (1 : ℝ)).toReal = 1 := by
    rw [normalizedIntervalMeasure_univ]
    norm_num
  calc
    (eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 normalizedIntervalMeasure).toReal ≤
        (normalizedIntervalMeasure Set.univ ^ (2 : ENNReal).toReal⁻¹ *
          ENNReal.ofReal (1 : ℝ)).toReal :=
      (ENNReal.toReal_le_toReal one_memLpTwo.eLpNorm_ne_top (by
        rw [normalizedIntervalMeasure_univ]
        simp)).mpr hbound
    _ = 1 := hright

/-- The manuscript's target space `span {1, g}` as a concrete subspace of
the normalized source `L²` space. -/
def targetL2Subspace (target : RealTrigPolynomial) :
    Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure) :=
  Submodule.span ℝ {oneL2, target.evalL2}

/-- The constant generator belongs to the concrete target space. -/
theorem oneL2_mem_targetL2Subspace (target : RealTrigPolynomial) :
    oneL2 ∈ target.targetL2Subspace :=
  Submodule.subset_span (by simp)

/-- The trigonometric target generator belongs to the concrete target space. -/
theorem evalL2_mem_targetL2Subspace (target : RealTrigPolynomial) :
    target.evalL2 ∈ target.targetL2Subspace :=
  Submodule.subset_span (by simp)

/-- Every two-generator linear combination belongs to the concrete target space. -/
theorem smul_oneL2_sub_smul_evalL2_mem_targetL2Subspace
    (target : RealTrigPolynomial) (a b : ℝ) :
    a • oneL2 - b • target.evalL2 ∈ target.targetL2Subspace := by
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ target.oneL2_mem_targetL2Subspace)
    (Submodule.smul_mem _ _ target.evalL2_mem_targetL2Subspace)

end RealTrigPolynomial

end

end MMNNTrain
