import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceDirectTaylorBridge

/-!
The order-zero bridge from concrete direct-Taylor remainder columns in
normalized `L²` to their smooth-core `H^10` jets.  This is an exact
representative identification and norm consequence only; it supplies no
Legendre projection estimate or degree-dependent rate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The concrete normalized-`L²` direct-Taylor remainder is exactly the
zeroth derivative coordinate of its smooth-core jet. -/
theorem initialAmplitudeDirectTaylorRemainderL2_eq_normalizedIntervalIteratedDerivL2_zero
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (q : Option (Fin r))
    (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    initialAmplitudeDirectTaylorRemainderL2 e q k M =
      normalizedIntervalIteratedDerivL2
        (initialAmplitudeDirectTaylorRemainderFunction
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M)
        (initialAmplitudeDirectTaylorRemainderContDiff
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM)
        0 := by
  apply Lp.ext
  unfold normalizedIntervalIteratedDerivL2
  filter_upwards [
    initialAmplitudeDirectTaylorRemainderL2_coeFn_ae e q k M,
    (normalizedInterval_iteratedDeriv_memLpTwo
      (initialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M)
      (initialAmplitudeDirectTaylorRemainderContDiff
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM)
      0).coeFn_toLp] with x hrem hzero
  rw [hrem, hzero]
  simp

/-- The normalized `L²` norm of one concrete direct-Taylor remainder column
is bounded by the norm of its actual smooth-core `H^10` jet. -/
theorem norm_initialAmplitudeDirectTaylorRemainderL2_le_H10Jet
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (q : Option (Fin r))
    (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖ ≤
      ‖initialAmplitudeDirectTaylorRemainderH10Jet
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM‖ := by
  rw [initialAmplitudeDirectTaylorRemainderL2_eq_normalizedIntervalIteratedDerivL2_zero
    e q k M hM]
  simpa only [initialAmplitudeDirectTaylorRemainderH10Jet,
    normalizedIntervalH10Norm] using
    (norm_normalizedIntervalIteratedDerivL2_le_normalizedIntervalH10Norm
      (initialAmplitudeDirectTaylorRemainderFunction
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M)
      (initialAmplitudeDirectTaylorRemainderContDiff
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM)
      0)

/-- After the exact source normalization, the concrete normalized-`L²`
remainder column is bounded by its standardized smooth-core `H^10` jet. -/
theorem norm_smul_initialAmplitudeDirectTaylorRemainderL2_le_sourceH10Jet
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (q : Option (Fin r))
    (k : Fin n) (M : ℕ) (hM : 10 ≤ M) :
    ‖(Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeDirectTaylorRemainderL2 e q k M‖ ≤
      ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM‖ := by
  calc
    ‖(Real.sqrt (n : ℝ))⁻¹ • initialAmplitudeDirectTaylorRemainderL2 e q k M‖ =
        |(Real.sqrt (n : ℝ))⁻¹| * ‖initialAmplitudeDirectTaylorRemainderL2 e q k M‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |(Real.sqrt (n : ℝ))⁻¹| *
        ‖initialAmplitudeDirectTaylorRemainderH10Jet
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM‖ := by
      exact mul_le_mul_of_nonneg_left
        (norm_initialAmplitudeDirectTaylorRemainderL2_le_H10Jet e q k M hM)
        (abs_nonneg _)
    _ = ‖sourceInitialAmplitudeDirectTaylorRemainderH10Jet
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM‖ := by
      change |(Real.sqrt (n : ℝ))⁻¹| * normalizedIntervalH10Norm
          (initialAmplitudeDirectTaylorRemainderFunction
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M)
          (initialAmplitudeDirectTaylorRemainderContDiff
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM) =
        normalizedIntervalH10Norm
          (fun x => (Real.sqrt (n : ℝ))⁻¹ *
            initialAmplitudeDirectTaylorRemainderFunction
              (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
              (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M x)
          (sourceInitialAmplitudeDirectTaylorRemainderContDiff
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM)
      rw [normalizedIntervalH10Norm_const_mul]

end

end MMNNTrain
