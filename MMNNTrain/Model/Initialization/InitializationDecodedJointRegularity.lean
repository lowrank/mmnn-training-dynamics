import MMNNTrain.Model.Analysis.ParametricNormalizedIntervalIntegral
import MMNNTrain.Model.Initialization.Initialization

/-!
Joint source/parameter regularity for decoded finite initialization samples.

The parameter records intentionally carry no ambient topology.  For the
post-kick measurability route it is both shorter and more precise to work with
a continuous map into the finite initialization coordinate space and expand
the decoded formulas coordinatewise.
-/

namespace MMNNTrain

noncomputable section

private theorem continuous_sample_coordinate_uncurry
    {P : Type*} [TopologicalSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    (c : InitializationCoordinate n r) :
    Continuous (fun px : P × ℝ ↦ Z px.1 c) :=
  (continuous_apply c).comp (hZ.comp continuous_fst)

/-- A decoded initial inner feature is jointly continuous in a continuous
finite coordinate parameterization and the source point. -/
theorem continuous_uncurry_decoded_innerFeature
    {P : Type*} [TopologicalSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    (j : Fin n) :
    Continuous (fun px : P × ℝ ↦
      innerFeature (decodeInitialization (Z px.1)).1 j px.2) := by
  change Continuous (fun px : P × ℝ ↦
    Real.sin (Z px.1 (.innerFrequency j) * px.2 + Z px.1 (.innerPhase j)))
  exact Real.continuous_sin.comp
    ((continuous_sample_coordinate_uncurry Z hZ (.innerFrequency j)).mul continuous_snd |>.add
      (continuous_sample_coordinate_uncurry Z hZ (.innerPhase j)))

/-- A decoded hidden coordinate is jointly continuous in a continuous finite
coordinate parameterization and the source point. -/
theorem continuous_uncurry_decoded_hiddenCoordinate
    {P : Type*} [TopologicalSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    (i : Fin r) :
    Continuous (fun px : P × ℝ ↦
      hiddenCoordinate (decodeInitialization (Z px.1)).1
        (decodeInitialization (Z px.1)).2 i px.2) := by
  change Continuous (fun px : P × ℝ ↦
    Z px.1 (.hiddenBias i) + ∑ j,
      Z px.1 (.hiddenWeight i j) *
        Real.sin (Z px.1 (.innerFrequency j) * px.2 + Z px.1 (.innerPhase j)))
  apply (continuous_sample_coordinate_uncurry Z hZ (.hiddenBias i)).add
  apply continuous_finsetSum
  intro j _
  exact (continuous_sample_coordinate_uncurry Z hZ (.hiddenWeight i j)).mul
    (continuous_uncurry_decoded_innerFeature Z hZ j)

/-- A decoded outer phase is jointly continuous in a continuous finite
coordinate parameterization and the source point. -/
theorem continuous_uncurry_decoded_outerPhase
    {P : Type*} [TopologicalSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    (k : Fin n) :
    Continuous (fun px : P × ℝ ↦
      outerPhase (decodeInitialization (Z px.1)).1
        (decodeInitialization (Z px.1)).2 k px.2) := by
  change Continuous (fun px : P × ℝ ↦
    Z px.1 (.outerBias k) + ∑ i,
      Z px.1 (.outerWeight k i) *
        (Z px.1 (.hiddenBias i) + ∑ j,
          Z px.1 (.hiddenWeight i j) *
            Real.sin (Z px.1 (.innerFrequency j) * px.2 + Z px.1 (.innerPhase j))))
  apply (continuous_sample_coordinate_uncurry Z hZ (.outerBias k)).add
  apply continuous_finsetSum
  intro i _
  exact (continuous_sample_coordinate_uncurry Z hZ (.outerWeight k i)).mul
    (continuous_uncurry_decoded_hiddenCoordinate Z hZ i)

/-- A decoded outer feature is jointly continuous in a continuous finite
coordinate parameterization and the source point. -/
theorem continuous_uncurry_decoded_outerFeature
    {P : Type*} [TopologicalSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    (k : Fin n) :
    Continuous (fun px : P × ℝ ↦
      outerFeature (decodeInitialization (Z px.1)).1
        (decodeInitialization (Z px.1)).2 k px.2) := by
  unfold outerFeature
  exact Real.continuous_sin.comp (continuous_uncurry_decoded_outerPhase Z hZ k)

/-- The decoded network output is jointly continuous in a continuous finite
coordinate parameterization and the source point. -/
theorem continuous_uncurry_decoded_network
    {P : Type*} [TopologicalSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z) :
    Continuous (fun px : P × ℝ ↦
      network (decodeInitialization (Z px.1)).1
        (decodeInitialization (Z px.1)).2 px.2) := by
  change Continuous (fun px : P × ℝ ↦
    Z px.1 .outputBias + ∑ k,
      Z px.1 (.outputAmplitude k) *
        outerFeature (decodeInitialization (Z px.1)).1
          (decodeInitialization (Z px.1)).2 k px.2)
  apply (continuous_sample_coordinate_uncurry Z hZ .outputBias).add
  apply continuous_finsetSum
  intro k _
  exact (continuous_sample_coordinate_uncurry Z hZ (.outputAmplitude k)).mul
    (continuous_uncurry_decoded_outerFeature Z hZ k)

/-- The decoded residual is jointly continuous whenever the target is
continuous on the source line. -/
theorem continuous_uncurry_decoded_residual
    {P : Type*} [TopologicalSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Continuous (fun px : P × ℝ ↦
      residual (decodeInitialization (Z px.1)).1
        (decodeInitialization (Z px.1)).2 target px.2) := by
  unfold residual
  exact (continuous_uncurry_decoded_network Z hZ).sub (htarget.comp continuous_snd)

/-- The decoded hidden tangent coefficient is jointly continuous in a
continuous finite coordinate parameterization and the source point. -/
theorem continuous_uncurry_decoded_hiddenTangentCoefficient
    {P : Type*} [TopologicalSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    (i : Fin r) :
    Continuous (fun px : P × ℝ ↦
      hiddenTangentCoefficient (decodeInitialization (Z px.1)).1
        (decodeInitialization (Z px.1)).2 i px.2) := by
  change Continuous (fun px : P × ℝ ↦ ∑ k,
    Z px.1 (.outputAmplitude k) *
      Real.cos (outerPhase (decodeInitialization (Z px.1)).1
        (decodeInitialization (Z px.1)).2 k px.2) * Z px.1 (.outerWeight k i))
  apply continuous_finsetSum
  intro k _
  exact ((continuous_sample_coordinate_uncurry Z hZ (.outputAmplitude k)).mul
    (Real.continuous_cos.comp (continuous_uncurry_decoded_outerPhase Z hZ k))).mul
      (continuous_sample_coordinate_uncurry Z hZ (.outerWeight k i))

/-- The output-amplitude coordinate of the decoded tangent feature is jointly
continuous in a continuous finite coordinate parameterization and the source
point. -/
theorem continuous_uncurry_decoded_networkTangentFeature_outputAmplitude
    {P : Type*} [TopologicalSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    (k : Fin n) :
    Continuous (fun px : P × ℝ ↦
      (networkTangentFeature (decodeInitialization (Z px.1)).1
        (decodeInitialization (Z px.1)).2 px.2).outputAmplitude k) := by
  simpa only [networkTangentFeature] using continuous_uncurry_decoded_outerFeature Z hZ k

/-- The hidden-bias coordinate of the decoded tangent feature is jointly
continuous in a continuous finite coordinate parameterization and the source
point. -/
theorem continuous_uncurry_decoded_networkTangentFeature_hiddenBias
    {P : Type*} [TopologicalSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    (i : Fin r) :
    Continuous (fun px : P × ℝ ↦
      (networkTangentFeature (decodeInitialization (Z px.1)).1
        (decodeInitialization (Z px.1)).2 px.2).hiddenBias i) := by
  simpa only [networkTangentFeature] using
    continuous_uncurry_decoded_hiddenTangentCoefficient Z hZ i

/-- The hidden-weight coordinate of the decoded tangent feature is jointly
continuous in a continuous finite coordinate parameterization and the source
point. -/
theorem continuous_uncurry_decoded_networkTangentFeature_hiddenWeight
    {P : Type*} [TopologicalSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    (i : Fin r) (j : Fin n) :
    Continuous (fun px : P × ℝ ↦
      (networkTangentFeature (decodeInitialization (Z px.1)).1
        (decodeInitialization (Z px.1)).2 px.2).hiddenWeight i j) := by
  change Continuous (fun px : P × ℝ ↦
    hiddenTangentCoefficient (decodeInitialization (Z px.1)).1
      (decodeInitialization (Z px.1)).2 i px.2 *
      innerFeature (decodeInitialization (Z px.1)).1 j px.2)
  exact (continuous_uncurry_decoded_hiddenTangentCoefficient Z hZ i).mul
    (continuous_uncurry_decoded_innerFeature Z hZ j)

/-- The decoded output-bias population-gradient coordinate is continuous in
any locally compact continuous finite-coordinate parameterization. -/
theorem continuous_decoded_populationGradient_outputBias
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [LocallyCompactSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    {target : ℝ → ℝ} (htarget : Continuous target) :
    Continuous (fun p ↦
      (populationGradient (decodeInitialization (Z p)).1
        (decodeInitialization (Z p)).2 target).outputBias) := by
  change Continuous (fun p ↦ ∫ x,
    residual (decodeInitialization (Z p)).1 (decodeInitialization (Z p)).2 target x *
      (networkTangentFeature (decodeInitialization (Z p)).1
        (decodeInitialization (Z p)).2 x).outputBias ∂normalizedIntervalMeasure)
  apply continuous_parametric_normalizedInterval_integral_of_continuous
  exact (continuous_uncurry_decoded_residual Z hZ htarget).mul continuous_const

/-- Each decoded output-amplitude population-gradient coordinate is continuous
in any locally compact continuous finite-coordinate parameterization. -/
theorem continuous_decoded_populationGradient_outputAmplitude
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [LocallyCompactSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    {target : ℝ → ℝ} (htarget : Continuous target) (k : Fin n) :
    Continuous (fun p ↦
      (populationGradient (decodeInitialization (Z p)).1
        (decodeInitialization (Z p)).2 target).outputAmplitude k) := by
  change Continuous (fun p ↦ ∫ x,
    residual (decodeInitialization (Z p)).1 (decodeInitialization (Z p)).2 target x *
      (networkTangentFeature (decodeInitialization (Z p)).1
        (decodeInitialization (Z p)).2 x).outputAmplitude k ∂normalizedIntervalMeasure)
  apply continuous_parametric_normalizedInterval_integral_of_continuous
  exact (continuous_uncurry_decoded_residual Z hZ htarget).mul
    (continuous_uncurry_decoded_networkTangentFeature_outputAmplitude Z hZ k)

/-- Each decoded hidden-bias population-gradient coordinate is continuous in
any locally compact continuous finite-coordinate parameterization. -/
theorem continuous_decoded_populationGradient_hiddenBias
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [LocallyCompactSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    {target : ℝ → ℝ} (htarget : Continuous target) (i : Fin r) :
    Continuous (fun p ↦
      (populationGradient (decodeInitialization (Z p)).1
        (decodeInitialization (Z p)).2 target).hiddenBias i) := by
  change Continuous (fun p ↦ ∫ x,
    residual (decodeInitialization (Z p)).1 (decodeInitialization (Z p)).2 target x *
      (networkTangentFeature (decodeInitialization (Z p)).1
        (decodeInitialization (Z p)).2 x).hiddenBias i ∂normalizedIntervalMeasure)
  apply continuous_parametric_normalizedInterval_integral_of_continuous
  exact (continuous_uncurry_decoded_residual Z hZ htarget).mul
    (continuous_uncurry_decoded_networkTangentFeature_hiddenBias Z hZ i)

/-- Each decoded hidden-weight population-gradient coordinate is continuous
in any locally compact continuous finite-coordinate parameterization. -/
theorem continuous_decoded_populationGradient_hiddenWeight
    {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [LocallyCompactSpace P] {n r : ℕ}
    (Z : P → InitializationCoordinate n r → ℝ) (hZ : Continuous Z)
    {target : ℝ → ℝ} (htarget : Continuous target) (i : Fin r) (j : Fin n) :
    Continuous (fun p ↦
      (populationGradient (decodeInitialization (Z p)).1
        (decodeInitialization (Z p)).2 target).hiddenWeight i j) := by
  change Continuous (fun p ↦ ∫ x,
    residual (decodeInitialization (Z p)).1 (decodeInitialization (Z p)).2 target x *
      (networkTangentFeature (decodeInitialization (Z p)).1
        (decodeInitialization (Z p)).2 x).hiddenWeight i j ∂normalizedIntervalMeasure)
  apply continuous_parametric_normalizedInterval_integral_of_continuous
  exact (continuous_uncurry_decoded_residual Z hZ htarget).mul
    (continuous_uncurry_decoded_networkTangentFeature_hiddenWeight Z hZ i j)

end

end MMNNTrain
