import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCosineNonAmplitudeInvariance

/-!
The frozen hidden-Taylor residual and coefficient vector after conditioning on
the complete non-amplitude environment.  The exact formulas retain the output
amplitudes as explicit arguments.  They expose a quadratic coefficient map and
a fourth-order coefficient energy, but make no Gaussian-chaos tail claim.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The physical output-amplitude vector associated with a standardized Euclidean source
coordinate. -/
def physicalInitialAmplitudeOfEuclidean {n : ℕ} (xi : InitialAmplitudeEuclideanSpace n) :
    Fin n → ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ • EuclideanSpace.equiv (Fin n) ℝ xi

/-- The physical amplitude map from standardized Euclidean coordinates is measurable
coordinatewise. -/
theorem measurable_physicalInitialAmplitudeOfEuclidean {n : ℕ} :
    Measurable (physicalInitialAmplitudeOfEuclidean :
      InitialAmplitudeEuclideanSpace n → Fin n → ℝ) := by
  unfold physicalInitialAmplitudeOfEuclidean
  refine measurable_pi_lambda _ fun k ↦ ?_
  change Measurable (fun xi : InitialAmplitudeEuclideanSpace n ↦
    (Real.sqrt (n : ℝ))⁻¹ * (EuclideanSpace.equiv (Fin n) ℝ xi) k)
  exact measurable_const.mul
    ((measurable_pi_apply k).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.continuous.measurable)

/-- The amplitude lift and the canonical lift agree on every coordinate
outside the output-amplitude block. -/
theorem initializationAgreesOnNonAmplitudeCoordinates_amplitudeLift_nonAmplitudeLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    initializationAgreesOnNonAmplitudeCoordinates
      (nonAmplitudeEnvironmentAmplitudeLift n r e a)
      (nonAmplitudeEnvironmentLift n r e) := by
  intro c hc
  let q : (Finset.univ \ initializationOutputAmplitudeCoordinates n r :
      Finset (InitializationCoordinate n r)) :=
    ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      intro houtput
      rcases Finset.mem_image.mp houtput with ⟨k, -, rfl⟩
      exact hc k rfl⟩⟩
  have htuple : nonAmplitudeEnvironmentTuple n r
      (nonAmplitudeEnvironmentAmplitudeLift n r e a) =
      nonAmplitudeEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e) := by
    rw [nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentAmplitudeLift,
      nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]
  exact congrFun htuple q

/-- Reinserting amplitudes preserves the output bias held in the non-amplitude
environment. -/
theorem frozenOutputBias_amplitudeLift_eq_nonAmplitudeLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) :
    outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) =
      outerWeightMatrixEnvironmentOutputBias n r
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) := by
  change (nonAmplitudeEnvironmentAmplitudeLift n r e a) (.outputBias) =
    (nonAmplitudeEnvironmentLift n r e) (.outputBias)
  simp [nonAmplitudeEnvironmentAmplitudeLift, nonAmplitudeEnvironmentLift,
    initializationOutputAmplitudeCoordinates]

/-- The output-amplitude block of an amplitude lift is the supplied vector. -/
theorem frozenOutputAmplitude_amplitudeLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) (k : Fin n) :
    outerWeightMatrixEnvironmentOutputAmplitude n r
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) k = a k := by
  change (nonAmplitudeEnvironmentAmplitudeLift n r e a) (.outputAmplitude k) = a k
  rfl

/-- The frozen sine row is fixed once the non-amplitude environment is fixed. -/
theorem frozenSineFeature_amplitudeLift_eq_nonAmplitudeLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (M : ℕ) (k : Fin n) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) k x =
      outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x := by
  rw [outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature_apply]
  exact congrArg Real.sin
    (outerPhaseHiddenTaylorCandidate_amplitudeLift_eq_nonAmplitudeEnvironmentLift e a k M x)

/-- The frozen residual written with an explicit physical amplitude vector
after the complementary environment has been fixed. -/
def frozenHiddenTaylorAffineResidual (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (a : Fin n → ℝ) (target : ℝ → ℝ) (x : ℝ) : ℝ :=
  outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) - target x +
    ∑ k, a k * outerWeightMatrixEnvironmentFrozenHiddenTaylorSineFeature n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x

/-- The frozen residual at an amplitude lift is exactly its conditional affine
representation. -/
theorem frozenHiddenTaylorResidual_amplitudeLift_eq_affine
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (M : ℕ) (target : ℝ → ℝ) (x : ℝ) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) target x =
      frozenHiddenTaylorAffineResidual n r M e a target x := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorResidual
    frozenHiddenTaylorAffineResidual
  rw [frozenOutputBias_amplitudeLift_eq_nonAmplitudeLift]
  apply congrArg (fun q : ℝ =>
    outerWeightMatrixEnvironmentOutputBias n r
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e)) - target x + q)
  apply Finset.sum_congr rfl
  intro k _
  rw [frozenOutputAmplitude_amplitudeLift,
    frozenSineFeature_amplitudeLift_eq_nonAmplitudeLift]

/-- The conditional frozen coefficient is the explicit quadratic function of
the remaining output-amplitude vector obtained from the affine residual. -/
def frozenHiddenTaylorConditionalCoefficient (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    (a : Fin n → ℝ) (target v : ℝ → ℝ) (k : Fin n) : ℝ :=
  a k * ∫ x, frozenHiddenTaylorAffineResidual n r M e a target x * v x *
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k x ∂
        normalizedIntervalMeasure

/-- The raw frozen coefficient at an amplitude lift is its conditional
quadratic representation. -/
theorem frozenHiddenTaylorCoefficient_amplitudeLift_eq_conditional
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (M : ℕ) (target v : ℝ → ℝ) (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) target v k =
      frozenHiddenTaylorConditionalCoefficient n r M e a target v k := by
  unfold outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient
    frozenHiddenTaylorConditionalCoefficient
  rw [frozenOutputAmplitude_amplitudeLift]
  apply congrArg (fun q : ℝ => a k * q)
  apply integral_congr_ae
  filter_upwards [] with x
  rw [frozenHiddenTaylorResidual_amplitudeLift_eq_affine,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCosineFeature_amplitudeLift_eq_nonAmplitudeLift]

/-- Sum of squared conditional frozen coefficients.  It is the literal
fourth-order amplitude-chaos quantity that must be controlled in the missing
analytic tail. -/
def frozenHiddenTaylorConditionalCoefficientEnergy (n r M : ℕ)
    (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ) (target v : ℝ → ℝ) : ℝ :=
  ∑ k, frozenHiddenTaylorConditionalCoefficient n r M e a target v k ^ 2

/-- The raw frozen coefficient energy at an amplitude lift is exactly the
conditional coefficient energy. -/
theorem frozenHiddenTaylorCoefficientEnergy_amplitudeLift_eq_conditional
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (a : Fin n → ℝ)
    (M : ℕ) (target v : ℝ → ℝ) :
    ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M
        (outerWeightMatrixEnvironmentTuple n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a))
        (initializationOuterWeightMatrix n r
          (nonAmplitudeEnvironmentAmplitudeLift n r e a)) target v k ^ 2 =
      frozenHiddenTaylorConditionalCoefficientEnergy n r M e a target v := by
  unfold frozenHiddenTaylorConditionalCoefficientEnergy
  apply Finset.sum_congr rfl
  intro k _
  rw [frozenHiddenTaylorCoefficient_amplitudeLift_eq_conditional]

/-- The conditional coefficient in the standardized amplitude coordinates
used by the initialization Gaussian law. -/
def frozenHiddenTaylorStandardizedConditionalCoefficient (n r M : ℕ)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    (target v : ℝ → ℝ) (k : Fin n) : ℝ :=
  frozenHiddenTaylorConditionalCoefficient n r M e
    (physicalInitialAmplitudeOfEuclidean xi) target v k

/-- At positive width, the raw frozen coefficient is its conditional formula
evaluated at the literal standardized initialization amplitude. -/
theorem frozenHiddenTaylorCoefficient_eq_standardizedConditional
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (M : ℕ) (target v : ℝ → ℝ) (k : Fin n) :
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M
        (outerWeightMatrixEnvironmentTuple n r z)
        (initializationOuterWeightMatrix n r z) target v k =
      frozenHiddenTaylorStandardizedConditionalCoefficient n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target v k := by
  have hpos : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hscale : (Real.sqrt (n : ℝ))⁻¹ •
      (EuclideanSpace.equiv (Fin n) ℝ)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      initializationOutputAmplitudeVector n r z := by
    rw [initializationStandardizedOutputAmplitudeEuclideanVector,
      (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply]
    simp [initializationStandardizedOutputAmplitudeVector,
      initialAmplitudeStandardizationContinuousLinearMap, smul_smul, hsqrt]
  unfold frozenHiddenTaylorStandardizedConditionalCoefficient
  have hcoefficient := frozenHiddenTaylorCoefficient_amplitudeLift_eq_conditional
    (nonAmplitudeEnvironmentTuple n r z) (initializationOutputAmplitudeVector n r z) M target v k
  rw [nonAmplitudeEnvironmentAmplitudeLift_reconstruct] at hcoefficient
  rw [← hscale] at hcoefficient
  exact hcoefficient

/-- The standardized version of the conditional coefficient energy. -/
def frozenHiddenTaylorStandardizedConditionalCoefficientEnergy (n r M : ℕ)
    (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n)
    (target v : ℝ → ℝ) : ℝ :=
  ∑ k, frozenHiddenTaylorStandardizedConditionalCoefficient n r M e xi target v k ^ 2

/-- At positive width, the raw frozen coefficient energy is exactly the
standardized conditional Gaussian-chaos energy. -/
theorem frozenHiddenTaylorCoefficientEnergy_eq_standardizedConditional
    {n r : ℕ} (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ)
    (M : ℕ) (target v : ℝ → ℝ) :
    ∑ k, outerWeightMatrixEnvironmentFrozenHiddenTaylorCoefficient n r M
        (outerWeightMatrixEnvironmentTuple n r z)
        (initializationOuterWeightMatrix n r z) target v k ^ 2 =
      frozenHiddenTaylorStandardizedConditionalCoefficientEnergy n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target v := by
  unfold frozenHiddenTaylorStandardizedConditionalCoefficientEnergy
  apply Finset.sum_congr rfl
  intro k _
  rw [frozenHiddenTaylorCoefficient_eq_standardizedConditional hn]

end

end MMNNTrain
