import MMNNTrain.Scaffold.LinearAlgebra.FiniteRankL2Energy
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorResidualIntegrable

/-!
The weighted finite-rank `L²` energy of the frozen hidden-Taylor cosine rows.

The frozen coefficient convention already includes its output amplitude.  This
module realizes that convention in `L²` and identifies the resulting quadratic
form exactly.  It makes no positivity-margin or spectral lower-bound claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Each frozen cosine row has a normalized-source `L²` representative. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_memLpTwo
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    MemLp (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k) 2
      normalizedIntervalMeasure := by
  have hcontinuous : Continuous
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k) :=
    continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k
  rw [memLp_two_iff_integrable_sq hcontinuous.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  have hsquare : Continuous
      ((outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k) ^ 2) :=
    hcontinuous.pow 2
  exact hsquare.integrableOn_Icc.smul_measure (by norm_num)

/-- The normalized-source `L²` realization of one frozen cosine row. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ) (k : Fin n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_memLpTwo n r M e A k).toLp
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k)

/-- The frozen cosine-row representative agrees a.e. with its pointwise feature. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k =ᵐ[
      normalizedIntervalMeasure]
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k :=
  (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_memLpTwo n r M e A k).coeFn_toLp

/-- The residual-times-section test function used by the frozen row coefficients. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A target x * v x

/-- A continuous target and section make the residual-times-section test continuous. -/
theorem continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v) :
    Continuous (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection n r M e A target v) := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
  exact (continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M e A htarget).mul hv

/-- The residual-times-section test belongs to the normalized-source `L²` space. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection_memLpTwo
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    {target v : ℝ → ℝ} (htarget : Continuous target) (hv : Continuous v) :
    MemLp (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection n r M e A target v) 2
      normalizedIntervalMeasure := by
  have hcontinuous : Continuous
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection n r M e A target v) :=
    continuous_outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection n r M e A htarget hv
  rw [memLp_two_iff_integrable_sq hcontinuous.aestronglyMeasurable]
  rw [normalizedIntervalMeasure]
  have hsquare : Continuous
      ((outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection n r M e A target v) ^ 2) :=
    hcontinuous.pow 2
  exact hsquare.integrableOn_Icc.smul_measure (by norm_num)

/-- The normalized-source `L²` residual-times-section test. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection_memLpTwo n r M e A htarget hv).toLp
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection n r M e A target v)

/-- The residual-times-section `L²` test has its defining pointwise representative a.e. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target v htarget hv =ᵐ[
      normalizedIntervalMeasure]
      outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection n r M e A target v :=
  (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection_memLpTwo n r M e A htarget hv).coeFn_toLp

/-- The amplitude-weighted frozen cosine row. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2 (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ) (k : Fin n) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  outerWeightMatrixEnvironmentOutputAmplitude n r e k •
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k

/-- The amplitude-weighted cosine-row representative has its expected pointwise feature a.e. -/
theorem outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2_coeFn_ae
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2 n r M e A k =ᵐ[
      normalizedIntervalMeasure]
      fun x ↦ outerWeightMatrixEnvironmentOutputAmplitude n r e k *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x := by
  change (↑(outerWeightMatrixEnvironmentOutputAmplitude n r e k •
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k) : ℝ → ℝ) =ᵐ[
      normalizedIntervalMeasure]
      fun x ↦ outerWeightMatrixEnvironmentOutputAmplitude n r e k *
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M e A k x
  have hsmul := Lp.coeFn_smul (outerWeightMatrixEnvironmentOutputAmplitude n r e k)
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e A k)
  have hfeature := (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2_coeFn_ae
    n r M e A k).const_smul (outerWeightMatrixEnvironmentOutputAmplitude n r e k)
  simpa only [Pi.smul_def, smul_eq_mul] using hsmul.trans hfeature

/-- The finite-rank `L²` energy operator generated by the amplitude-weighted frozen cosine rows. -/
def outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator (n r M : ℕ)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  finiteRankL2EnergyOperator normalizedIntervalMeasure
    (outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2 n r M e A)

/-- Pairing one amplitude-weighted cosine row with the residual-times-section test is exactly
the frozen coefficient.  The coefficient convention already contains the output amplitude. -/
theorem inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2_eq_coefficient
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) (k : Fin n) :
    inner ℝ (outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2 n r M e A k)
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target v htarget hv) =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k := by
  rw [L2.inner_def]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2_coeFn_ae
    n r M e A k,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2_coeFn_ae
      n r M e A target v htarget hv] with x hcos hsection
  rw [hcos, hsection, Real.inner_apply]
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSection
  ring

/-- The weighted frozen cosine energy at the residual-times-section test is exactly the sum of
squared frozen coefficients.  No lower bound on this nonnegative quantity is asserted here. -/
theorem inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator_apply
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) :
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator n r M e A
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target v
          htarget hv))
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e A target v htarget hv) =
      ∑ k, (outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e A target v k) ^ 2 := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator
  rw [inner_finiteRankL2EnergyOperator_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2_eq_coefficient
    n r M e A target v htarget hv k]

end

end MMNNTrain
