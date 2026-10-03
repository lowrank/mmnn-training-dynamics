import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenCosineFeatureCoordinates

/-!
The finite frozen cosine span converts its coordinate energy into an ambient
operator-norm bound for the centered covariance.  This is only the elementary
finite-rank Hilbert--Schmidt-to-operator reduction; its resulting Markov tail
is deliberately weaker than the manuscript's rowwise Bernstein tail.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The squared finite-coordinate energy bounds the centered covariance on
every ambient normalized-`L²` test function. -/
theorem norm_sq_frozenCenteredCosineCovariance_apply_le_coordinateMatrixEnergy_mul_norm_sq
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)]
    (z : InitializationCoordinate n r → ℝ) (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
        (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f‖ ^ 2 ≤
      initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
        (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
        (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z * ‖f‖ ^ 2 := by
  let U := frozenHiddenTaylorCosineFeatureSpan n r M e A
  let _ : CompleteSpace U := FiniteDimensional.complete ℝ U
  let T := outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
    (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)
  let b := stdOrthonormalBasis ℝ U
  let g : U := ⟨U.starProjection f, U.starProjection_apply_mem f⟩
  have hfactor : T f = T (g : Lp ℝ 2 normalizedIntervalMeasure) := by
    change T f = T (U.starProjection f)
    simpa only [T, U] using
      frozenCenteredCosineCovariance_apply_eq_apply_starProjection n r M e A
        (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f
  have henergy :
      initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
          (Module.finrank ℝ U) (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z =
        ∑ j, ‖T (b j : Lp ℝ 2 normalizedIntervalMeasure)‖ ^ 2 := by
    have henergyRaw :=
      frozenCenteredCosineCovariance_coordinateMatrixEnergy_eq_columnEnergy n r M e A z
    simpa only [T, U, b] using
      henergyRaw
  have hrepresentation :
      T (g : Lp ℝ 2 normalizedIntervalMeasure) =
        ∑ j, (inner ℝ (b j) g) • T (b j : Lp ℝ 2 normalizedIntervalMeasure) := by
    calc
      T (g : Lp ℝ 2 normalizedIntervalMeasure) =
          T (∑ j, (inner ℝ (b j) g) • (b j : Lp ℝ 2 normalizedIntervalMeasure)) := by
            congr 1
            simpa only [Submodule.coe_sum, Submodule.coe_smul] using
              congrArg Subtype.val (b.sum_repr' g).symm
      _ = ∑ j, (inner ℝ (b j) g) • T (b j : Lp ℝ 2 normalizedIntervalMeasure) := by
            simp only [map_sum, map_smul]
  have htriangle :
      ‖T (g : Lp ℝ 2 normalizedIntervalMeasure)‖ ≤
        ∑ j, |inner ℝ (b j) g| * ‖T (b j : Lp ℝ 2 normalizedIntervalMeasure)‖ := by
    calc
      ‖T (g : Lp ℝ 2 normalizedIntervalMeasure)‖ =
          ‖∑ j, (inner ℝ (b j) g) • T (b j : Lp ℝ 2 normalizedIntervalMeasure)‖ := by
            rw [hrepresentation]
      _ ≤ ∑ j, ‖(inner ℝ (b j) g) • T (b j : Lp ℝ 2 normalizedIntervalMeasure)‖ :=
        norm_sum_le _ _
      _ = ∑ j, |inner ℝ (b j) g| * ‖T (b j : Lp ℝ 2 normalizedIntervalMeasure)‖ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_smul, Real.norm_eq_abs]
  have hsum_nonneg :
      0 ≤ ∑ j, |inner ℝ (b j) g| * ‖T (b j : Lp ℝ 2 normalizedIntervalMeasure)‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j ↦ |inner ℝ (b j) g|)
    (fun j ↦ ‖T (b j : Lp ℝ 2 normalizedIntervalMeasure)‖)
  have hcoordinates : ∑ j, |inner ℝ (b j) g| ^ 2 = ‖g‖ ^ 2 := by
    simpa only [sq_abs] using b.sum_sq_inner_right g
  have hspan :
      ‖T (g : Lp ℝ 2 normalizedIntervalMeasure)‖ ^ 2 ≤
        initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
          (Module.finrank ℝ U) (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z *
            ‖g‖ ^ 2 := by
    calc
      ‖T (g : Lp ℝ 2 normalizedIntervalMeasure)‖ ^ 2 ≤
          (∑ j, |inner ℝ (b j) g| * ‖T (b j : Lp ℝ 2 normalizedIntervalMeasure)‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hsum_nonneg).mpr htriangle
      _ ≤ (∑ j, |inner ℝ (b j) g| ^ 2) *
          ∑ j, ‖T (b j : Lp ℝ 2 normalizedIntervalMeasure)‖ ^ 2 := by
        simpa only [sq_abs] using hcauchy
      _ = initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
          (Module.finrank ℝ U) (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z *
          ‖g‖ ^ 2 := by
        rw [hcoordinates, ← henergy]
        exact mul_comm _ _
  have henergy_nonneg :
      0 ≤ initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
        (Module.finrank ℝ U) (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z := by
    rw [henergy]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprojection : ‖g‖ ≤ ‖f‖ := U.norm_starProjection_apply_le f
  calc
    ‖T f‖ ^ 2 = ‖T (g : Lp ℝ 2 normalizedIntervalMeasure)‖ ^ 2 := by rw [hfactor]
    _ ≤ initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
        (Module.finrank ℝ U) (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z *
          ‖g‖ ^ 2 := hspan
    _ ≤ initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
          (Module.finrank ℝ U) (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z *
          ‖f‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hprojection) henergy_nonneg
    _ = initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
        (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
        (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z * ‖f‖ ^ 2 := by
      rfl

/-- A finite-coordinate energy bound controls the ambient centered covariance
operator norm. -/
theorem opNorm_frozenCenteredCosineCovariance_le_of_coordinateMatrixEnergy_le
    (n r M : ℕ) (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)]
    (z : InitializationCoordinate n r → ℝ) {radius : ℝ} (hradius : 0 ≤ radius)
    (henergy :
      initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
        (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
        (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z ≤ radius ^ 2) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
        (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)‖ ≤ radius := by
  apply ContinuousLinearMap.opNorm_le_bound _ hradius
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hradius (norm_nonneg _))).mp
  calc
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
        (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k) f‖ ^ 2 ≤
        initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
          (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
          (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z * ‖f‖ ^ 2 :=
      norm_sq_frozenCenteredCosineCovariance_apply_le_coordinateMatrixEnergy_mul_norm_sq
        n r M e A z f
    _ ≤ radius ^ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right henergy (sq_nonneg _)
    _ = (radius * ‖f‖) ^ 2 := by ring

/-- The actual frozen centered covariance has the width-decaying Markov
operator tail obtained from its finite Hilbert--Schmidt coordinate energy.
This is a weak fallback, not the manuscript's Bernstein-scale tail. -/
theorem measureReal_frozenCenteredCosineCovariance_opNorm_ge_le
    (n r M : ℕ) (hn : n ≠ 0) (e : OuterWeightMatrixEnvironment n r)
    (A : Fin n → Fin r → ℝ)
    [FiniteDimensional ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A)]
    {radius : ℝ} (hradius : 0 < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | radius ≤
        ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
          (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)‖} ≤
      ((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2 := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        {z | radius ≤
          ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)‖} ≤
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
          {z | radius ^ 2 ≤
            initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
              (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
              (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z} := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro z hz
      have henergyRaw :=
        frozenCenteredCosineCovariance_coordinateMatrixEnergy_eq_columnEnergy n r M e A z
      have henergy_nonneg :
          0 ≤ initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
            (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
            (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z := by
        rw [henergyRaw]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hopNorm :
          ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M e A
            (fun k ↦ initializationStandardizedOutputAmplitudeVector n r z k)‖ ≤
            Real.sqrt
              (initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
                (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
                (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z) := by
        apply opNorm_frozenCenteredCosineCovariance_le_of_coordinateMatrixEnergy_le n r M e A z
          (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt henergy_nonneg]
      have hsqrt : radius ≤
          Real.sqrt
            (initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
              (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
              (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z) :=
        hz.trans hopNorm
      change radius ^ 2 ≤
        initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
          (Module.finrank ℝ (frozenHiddenTaylorCosineFeatureSpan n r M e A))
          (frozenHiddenTaylorCosineFeatureCoordinateRow n r M e A) z
      simpa only [Real.sq_sqrt henergy_nonneg] using
        (sq_le_sq₀ hradius.le (Real.sqrt_nonneg _)).mpr hsqrt
    _ ≤ ((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2 :=
      measureReal_frozenHiddenTaylorCosineFeatureCoordinateMatrixEnergy_ge_le
        n r M hn e A hradius

end

end MMNNTrain
