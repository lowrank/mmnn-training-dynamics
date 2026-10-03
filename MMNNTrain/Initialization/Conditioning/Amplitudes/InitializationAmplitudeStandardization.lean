import MMNNTrain.Initialization.Compression.Legendre.InitializationShiftedLegendreHilbertProjection

/-!
The paper writes the output amplitudes as `A₀ = n⁻¹ᐟ² ξ` with
`ξ` isotropic at fixed variance.  Existing initialization maps use the
physical amplitude `A₀`; this file records the exact change of coordinates
before any singular-value construction is made.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- Coordinatewise standardization as a deterministic continuous linear map. -/
noncomputable def initialAmplitudeStandardizationContinuousLinearMap (n : ℕ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  Real.sqrt (n : ℝ) • ContinuousLinearMap.id ℝ (Fin n → ℝ)

/-- The paper's standardized output-amplitude coordinate `ξ = √n A₀`. -/
def initializationStandardizedOutputAmplitudeVector (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) : Fin n → ℝ :=
  initialAmplitudeStandardizationContinuousLinearMap n
    (initializationOutputAmplitudeVector n r z)

/-- The standardized amplitude vector is a deterministic linear image of
the physical initialized amplitude vector, hence is jointly Gaussian. -/
theorem initialization_standardizedOutputAmplitudeVector_hasGaussianLaw
    (n r : ℕ) :
    HasGaussianLaw (initializationStandardizedOutputAmplitudeVector n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact
    (initialization_outputAmplitudeVector_hasGaussianLaw_map
      (initialAmplitudeStandardizationContinuousLinearMap n))

/-- The scalar variance after standardization is exactly the paper's `1 / 3`. -/
theorem standardizedOutputAmplitudeVariance (n : ℕ) (hn : n ≠ 0) :
    (NNReal.mk ((Real.sqrt (n : ℝ)) ^ 2) (sq_nonneg _) * trainableVariance n) =
      (1 / 3 : ℝ≥0) := by
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_mk, trainableVariance_coe]
  rw [Real.sq_sqrt (by positivity)]
  have hn' : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  field_simp
  norm_num

/-- Each standardized coordinate has the paper's exact centered Gaussian
law with variance `1 / 3`. -/
theorem initialization_standardizedOutputAmplitude_hasLaw
    (n r : ℕ) (hn : n ≠ 0) (k : Fin n) :
    HasLaw (fun z => initializationStandardizedOutputAmplitudeVector n r z k)
      (gaussianReal 0 (1 / 3 : ℝ≥0))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := gaussianReal_const_mul (initialization_outputAmplitude_hasLaw n r k)
    (Real.sqrt (n : ℝ))
  rw [show (1 / 3 : ℝ≥0) =
      NNReal.mk ((Real.sqrt (n : ℝ)) ^ 2) (sq_nonneg _) * trainableVariance n by
        exact (standardizedOutputAmplitudeVariance n hn).symm]
  simpa [initializationStandardizedOutputAmplitudeVector,
    initialAmplitudeStandardizationContinuousLinearMap,
    initializationOutputAmplitudeVector] using h

/-- Standardization preserves the coordinatewise independence of the
initialized amplitude block. -/
theorem initialization_standardizedOutputAmplitude_iIndepFun (n r : ℕ) :
    iIndepFun (fun k z => initializationStandardizedOutputAmplitudeVector n r z k)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have h := (initialization_outputAmplitude_iIndepFun n r).comp
    (fun _ => fun x : ℝ => Real.sqrt (n : ℝ) * x)
    (fun _ => (continuous_const_mul _).measurable)
  simpa [Function.comp_def, initializationStandardizedOutputAmplitudeVector,
    initialAmplitudeStandardizationContinuousLinearMap,
    initializationOutputAmplitudeVector] using h

/-- At positive width, the standardized block has exactly the product law
`N(0, I / 3)` used in the paper. -/
theorem initialization_standardizedOutputAmplitudeVector_hasLaw_pi
    (n r : ℕ) (hn : n ≠ 0) :
    HasLaw (initializationStandardizedOutputAmplitudeVector n r)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (1 / 3 : ℝ≥0))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initialization_standardizedOutputAmplitude_iIndepFun n r).hasLaw_pi
    (initialization_standardizedOutputAmplitude_hasLaw n r hn)

/-- The source operator `L₀`, acting on `ξ`, in the Hilbert realization of
the initial output and hidden-response fields. -/
noncomputable def sourceInitialAmplitudeL2HilbertContinuousLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) :
    (Fin n → ℝ) →L[ℝ] InitialAmplitudeL2HilbertField r :=
  (Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeL2HilbertContinuousLinearMap e

/-- The source operator is exactly the physical field map evaluated at
`n⁻¹ᐟ² ξ`. -/
theorem sourceInitialAmplitudeL2HilbertContinuousLinearMap_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (ξ : Fin n → ℝ) :
    sourceInitialAmplitudeL2HilbertContinuousLinearMap e ξ =
      initialAmplitudeL2HilbertContinuousLinearMap e
        ((Real.sqrt (n : ℝ))⁻¹ • ξ) := by
  simp [sourceInitialAmplitudeL2HilbertContinuousLinearMap]

/-- At positive width, standardizing a physical amplitude and then applying
the source operator recovers the physical field exactly. -/
theorem sourceInitialAmplitudeL2HilbertContinuousLinearMap_standardized_apply
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (a : Fin n → ℝ) :
    sourceInitialAmplitudeL2HilbertContinuousLinearMap e
      (Real.sqrt (n : ℝ) • a) =
      initialAmplitudeL2HilbertContinuousLinearMap e a := by
  have hpos : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  simp [sourceInitialAmplitudeL2HilbertContinuousLinearMap, smul_smul, hsqrt]

/-- The paper's finite shifted-Legendre compression `S₀ = Π_M L₀`, acting
on standardized coordinates. -/
noncomputable def sourceShiftedLegendreL2HilbertCompression {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (Fin n → ℝ) →L[ℝ] shiftedLegendreL2HilbertSubspace r M :=
  (Real.sqrt (n : ℝ))⁻¹ • initialShiftedLegendreL2HilbertCompression e M

/-- The finite source compression is the Hilbert projection of the source
field operator. -/
theorem sourceShiftedLegendreL2HilbertCompression_apply {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (ξ : Fin n → ℝ) :
    sourceShiftedLegendreL2HilbertCompression e M ξ =
      shiftedLegendreL2HilbertProjection r M
        (sourceInitialAmplitudeL2HilbertContinuousLinearMap e ξ) := by
  simp [sourceShiftedLegendreL2HilbertCompression,
    sourceInitialAmplitudeL2HilbertContinuousLinearMap,
    initialShiftedLegendreL2HilbertCompression]

/-- The source compression retains the manuscript's finite rank bound. -/
theorem finrank_range_sourceShiftedLegendreL2HilbertCompression {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Module.finrank ℝ
        (LinearMap.range (sourceShiftedLegendreL2HilbertCompression e M).toLinearMap) ≤
      (r + 1) * (M + 1) := by
  let _ : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
    finiteDimensional_shiftedLegendreL2HilbertSubspace r M
  calc
    Module.finrank ℝ
        (LinearMap.range (sourceShiftedLegendreL2HilbertCompression e M).toLinearMap) ≤
      Module.finrank ℝ (shiftedLegendreL2HilbertSubspace r M) :=
        Submodule.finrank_le _
    _ ≤ (r + 1) * (M + 1) := finrank_shiftedLegendreL2HilbertSubspace_le r M

end

end MMNNTrain
