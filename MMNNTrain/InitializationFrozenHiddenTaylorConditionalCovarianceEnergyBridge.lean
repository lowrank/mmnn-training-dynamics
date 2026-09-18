import MMNNTrain.InitializationFrozenHiddenTaylorConditionalAmplitudeFactorization
import MMNNTrain.InitializationFrozenWeightedCosineCovariance

/-!
The exact weighted-covariance representation of conditional frozen coefficient
energy.  This is the deterministic `E_ξ = ⟪R_ξ f_ξ, f_ξ⟫` identity used by the
manuscript's non-circular lower-tail route.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- If the standardized amplitude is `sqrt n` times the physical amplitude,
the conditional coefficient energy is exactly the standardized frozen cosine
covariance quadratic form of the corresponding residual section. -/
theorem frozenHiddenTaylorConditionalCoefficientEnergy_eq_standardizedCosineCovariance
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (a xi : Fin n → ℝ)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (hxi : xi = fun k ↦ Real.sqrt (n : ℝ) * a k) :
    frozenHiddenTaylorConditionalCoefficientEnergy n r M e a target v =
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M
          (outerWeightMatrixEnvironmentTuple n r
            (nonAmplitudeEnvironmentAmplitudeLift n r e a))
          (initializationOuterWeightMatrix n r
            (nonAmplitudeEnvironmentAmplitudeLift n r e a)) xi
          (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
            (outerWeightMatrixEnvironmentTuple n r
              (nonAmplitudeEnvironmentAmplitudeLift n r e a))
            (initializationOuterWeightMatrix n r
              (nonAmplitudeEnvironmentAmplitudeLift n r e a)) target v htarget hv))
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
          (outerWeightMatrixEnvironmentTuple n r
            (nonAmplitudeEnvironmentAmplitudeLift n r e a))
          (initializationOuterWeightMatrix n r
            (nonAmplitudeEnvironmentAmplitudeLift n r e a)) target v htarget hv) := by
  let z0 : InitializationCoordinate n r → ℝ :=
    nonAmplitudeEnvironmentAmplitudeLift n r e a
  let e0 : OuterWeightMatrixEnvironment n r := outerWeightMatrixEnvironmentTuple n r z0
  let A0 : Fin n → Fin r → ℝ := initializationOuterWeightMatrix n r z0
  let f : Lp ℝ 2 normalizedIntervalMeasure :=
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M e0 A0 target v
      htarget hv
  change frozenHiddenTaylorConditionalCoefficientEnergy n r M e a target v =
    inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e0 A0 xi
        f) f
  have hraw :
      ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e0 A0 target v k ^ 2 =
        frozenHiddenTaylorConditionalCoefficientEnergy n r M e a target v := by
    simpa only [z0, e0, A0] using
      frozenHiddenTaylorCoefficientEnergy_amplitudeLift_eq_conditional e a M target v
  have henergy :
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator n r M e0 A0 f)
        f =
      ∑ k,
        outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e0 A0 target v k ^ 2 := by
    simpa only [f] using
      inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator_apply
        n r M e0 A0 target v htarget hv
  have hamplitude :
      (fun k ↦ Real.sqrt (n : ℝ) *
        outerWeightMatrixEnvironmentOutputAmplitude n r e0 k) =
        fun k ↦ Real.sqrt (n : ℝ) * a k := by
    funext k
    simpa only [e0, z0] using congrArg (fun t ↦ Real.sqrt (n : ℝ) * t)
      (frozenOutputAmplitude_amplitudeLift e a k)
  have hcovariance :
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e0 A0
          (fun k ↦ Real.sqrt (n : ℝ) *
            outerWeightMatrixEnvironmentOutputAmplitude n r e0 k) f) f =
      inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator n r M e0 A0 f)
        f := by
    rw [inner_outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance_apply]
    unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator
    rw [inner_finiteRankL2EnergyOperator_apply]
    simp only [outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineFeatureL2,
      inner_smul_left, starRingEnd_apply, star_trivial]
    have hnReal : (n : ℝ) ≠ 0 := by
      exact_mod_cast hn
    have hsqrtSq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
      Real.sq_sqrt (by positivity)
    calc
      (n : ℝ)⁻¹ * ∑ k,
          (Real.sqrt (n : ℝ) * outerWeightMatrixEnvironmentOutputAmplitude n r e0 k *
            inner ℝ
              (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e0 A0 k)
              f) ^ 2 =
          (n : ℝ)⁻¹ * ((n : ℝ) * ∑ k,
            (outerWeightMatrixEnvironmentOutputAmplitude n r e0 k *
              inner ℝ
                (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e0 A0 k)
                f) ^ 2) := by
        congr 2
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        calc
          (Real.sqrt (n : ℝ) * outerWeightMatrixEnvironmentOutputAmplitude n r e0 k *
            inner ℝ
              (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e0 A0 k)
              f) ^ 2 =
              Real.sqrt (n : ℝ) ^ 2 *
                (outerWeightMatrixEnvironmentOutputAmplitude n r e0 k *
                  inner ℝ
                    (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e0 A0 k)
                    f) ^ 2 := by ring
          _ = _ := by rw [hsqrtSq]
      _ = ∑ k,
          (outerWeightMatrixEnvironmentOutputAmplitude n r e0 k *
            inner ℝ
              (outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeatureL2 n r M e0 A0 k)
              f) ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hnReal, one_mul]
  calc
    frozenHiddenTaylorConditionalCoefficientEnergy n r M e a target v =
        ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M e0 A0 target v k ^ 2 :=
      hraw.symm
    _ = inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorWeightedCosineEnergyOperator n r M e0 A0 f)
        f := henergy.symm
    _ = inner ℝ
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M e0 A0
          (fun k ↦ Real.sqrt (n : ℝ) *
            outerWeightMatrixEnvironmentOutputAmplitude n r e0 k) f) f := hcovariance.symm
    _ = _ := by
      rw [hxi, hamplitude]

/-- Any lower bound for the frozen standardized covariance at the residual
section is, through the exact identity above, a lower bound for the literal
conditional coefficient energy. -/
theorem le_frozenHiddenTaylorConditionalCoefficientEnergy_of_standardizedCosineCovariance_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (a xi : Fin n → ℝ)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (hxi : xi = fun k ↦ Real.sqrt (n : ℝ) * a k) {q : ℝ}
    (hcovariance : q ≤ inner ℝ
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) xi
        (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
          (outerWeightMatrixEnvironmentTuple n r
            (nonAmplitudeEnvironmentAmplitudeLift n r e a))
          (initializationOuterWeightMatrix n r
            (nonAmplitudeEnvironmentAmplitudeLift n r e a)) target v htarget hv))
      (outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) target v htarget hv)) :
    q ≤ frozenHiddenTaylorConditionalCoefficientEnergy n r M e a target v := by
  rw [frozenHiddenTaylorConditionalCoefficientEnergy_eq_standardizedCosineCovariance
    hn e a xi target v htarget hv hxi]
  exact hcovariance

/-- In the Euclidean standardized coordinate, multiplying the physical
amplitude by `sqrt n` recovers its function-space representative. -/
theorem euclideanAmplitude_eq_sqrt_physicalInitialAmplitudeOfEuclidean
    {n : ℕ} (hn : n ≠ 0) (xi : InitialAmplitudeEuclideanSpace n) :
    EuclideanSpace.equiv (Fin n) ℝ xi =
      fun k ↦ Real.sqrt (n : ℝ) * physicalInitialAmplitudeOfEuclidean xi k := by
  have hpos : (0 : ℝ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  unfold physicalInitialAmplitudeOfEuclidean
  funext k
  change (EuclideanSpace.equiv (Fin n) ℝ xi) k =
    Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ *
      (EuclideanSpace.equiv (Fin n) ℝ xi) k)
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]

/-- The conditional standardized cosine covariance, with the non-amplitude
environment fixed and the physical amplitude recovered from `xi`. -/
noncomputable def frozenHiddenTaylorConditionalStandardizedCosineCovariance
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M
    (outerWeightMatrixEnvironmentTuple n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)))
    (initializationOuterWeightMatrix n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)))
    (EuclideanSpace.equiv (Fin n) ℝ xi)

/-- The conditional residual-times-section test represented in normalized
`L²`, at the physical amplitude corresponding to `xi`. -/
noncomputable def frozenHiddenTaylorConditionalResidualSectionL2
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  outerWeightMatrixEnvironmentFrozenHiddenTaylorResidualSectionL2 n r M
    (outerWeightMatrixEnvironmentTuple n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)))
    (initializationOuterWeightMatrix n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)))
    target v htarget hv

/-- The literal conditional Gaussian-chaos energy has the exact manuscript
form `⟪R_ξ f_ξ, f_ξ⟫` in Euclidean standardized coordinates. -/
theorem frozenHiddenTaylorConditionalCoefficientEnergy_eq_conditionalCosineCovariance
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v) :
    frozenHiddenTaylorConditionalCoefficientEnergy n r M e
      (physicalInitialAmplitudeOfEuclidean xi) target v =
      inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) := by
  unfold frozenHiddenTaylorConditionalStandardizedCosineCovariance
    frozenHiddenTaylorConditionalResidualSectionL2
  exact frozenHiddenTaylorConditionalCoefficientEnergy_eq_standardizedCosineCovariance
    hn e (physicalInitialAmplitudeOfEuclidean xi) (EuclideanSpace.equiv (Fin n) ℝ xi)
    target v htarget hv (euclideanAmplitude_eq_sqrt_physicalInitialAmplitudeOfEuclidean hn xi)

end

end MMNNTrain
