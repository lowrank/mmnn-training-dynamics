import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenCosineFeatureHilbertSchmidt
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalCovarianceFiniteNetTransport

/-!
The finite-rank Markov covariance tail on a frozen non-amplitude fibre.

The centered covariance has a genuinely finite-dimensional range.  This file
uses its literal coordinate Hilbert--Schmidt energy as a measurable amplitude
good event, transports the raw initialization tail to that event, and then
supplies the ambient operator bound required by the conditional energy bridge.
No independence between the covariance event and the residual section is used.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The literal frozen-coordinate Hilbert--Schmidt energy, now viewed as a
function of the Euclidean standardized amplitude on one fixed fibre. -/
noncomputable def frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))]
    (xi : InitialAmplitudeEuclideanSpace n) : ℝ :=
  ∑ i, ∑ j,
    ((n : ℝ)⁻¹ * ∑ k,
      ((EuclideanSpace.equiv (Fin n) ℝ xi k) ^ 2 - 1 / 3) *
        frozenHiddenTaylorCosineFeatureCoordinateRow n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k i *
        frozenHiddenTaylorCosineFeatureCoordinateRow n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) k j) ^ 2

/-- At the actual initialized Euclidean amplitude, the conditional energy is
exactly the raw finite-coordinate covariance energy. -/
theorem frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy_eq_raw
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))]
    (z : InitializationCoordinate n r → ℝ) :
    frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) =
      initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
        (Module.finrank ℝ
          (frozenHiddenTaylorCosineFeatureSpan n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))))
        (frozenHiddenTaylorCosineFeatureCoordinateRow n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) z := by
  simp [frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy,
    initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy,
    initializationStandardizedOutputAmplitudeCenteredCovarianceMatrix,
    initializationStandardizedOutputAmplitudeEuclideanVector]

/-- The finite coordinate energy is Borel in the Euclidean amplitude. -/
theorem measurable_frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))] :
    Measurable (frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e) := by
  unfold frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  apply Measurable.pow_const
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro k _
  exact
    ((((measurable_euclideanInitialAmplitude_coordinate k).pow_const 2).sub measurable_const).mul
      measurable_const).mul measurable_const

/-- The coordinate-energy good event in a fixed non-amplitude fibre. -/
def frozenHiddenTaylorConditionalCenteredCosineCoordinateGoodEvent
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))]
    (radius : ℝ) : Set (InitialAmplitudeEuclideanSpace n) :=
  {xi | frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e xi ≤ radius ^ 2}

/-- The conditional coordinate-energy good event is measurable. -/
theorem measurableSet_frozenHiddenTaylorConditionalCenteredCosineCoordinateGoodEvent
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))]
    (radius : ℝ) :
    MeasurableSet
      (frozenHiddenTaylorConditionalCenteredCosineCoordinateGoodEvent n r M e radius) := by
  exact measurableSet_le
    (measurable_frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e)
    measurable_const

/-- Pullback of the conditional coordinate-energy bad event is precisely the
raw finite-coordinate event for the same frozen cosine rows. -/
theorem preimage_frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy_ge
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))]
    (radius : ℝ) :
    (initializationStandardizedOutputAmplitudeEuclideanVector n r) ⁻¹'
      {xi | radius ^ 2 ≤
        frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e xi} =
      {z | radius ^ 2 ≤
        initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
          (Module.finrank ℝ
            (frozenHiddenTaylorCosineFeatureSpan n r M
              (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
              (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))))
          (frozenHiddenTaylorCosineFeatureCoordinateRow n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) z} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy_eq_raw]

/-- The literal frozen coordinate-energy bad event has the dimension-free
Markov charge under the Euclidean standardized-amplitude law. -/
theorem measureReal_frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy_ge_le
    (n r M : ℕ) (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))]
    {radius : ℝ} (hradius : 0 < radius) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r)).real
      {xi | radius ^ 2 ≤
        frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e xi} ≤
      ((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2 := by
  rw [map_measureReal_apply
    (measurable_initializationStandardizedOutputAmplitudeEuclideanVector n r)
    (measurableSet_le
      measurable_const
      (measurable_frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e)),
    preimage_frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy_ge]
  exact measureReal_frozenHiddenTaylorCosineFeatureCoordinateMatrixEnergy_ge_le
    n r M hn
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) hradius

/-- On the coordinate-energy good event, the literal centered covariance has
the ambient operator bound required by the reference-minus-error reduction. -/
theorem opNorm_frozenHiddenTaylorConditionalCenteredCosineCovariance_le_of_mem_goodEvent
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))]
    {radius : ℝ} (hradius : 0 ≤ radius) (xi : InitialAmplitudeEuclideanSpace n)
    (hgood : xi ∈
      frozenHiddenTaylorConditionalCenteredCosineCoordinateGoodEvent n r M e radius) :
    ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
        (EuclideanSpace.equiv (Fin n) ℝ xi)‖ ≤ radius := by
  let z : InitializationCoordinate n r → ℝ :=
    nonAmplitudeEnvironmentAmplitudeLift n r e (physicalInitialAmplitudeOfEuclidean xi)
  have hstandardized : initializationStandardizedOutputAmplitudeEuclideanVector n r z = xi := by
    dsimp only [z]
    exact initializationStandardizedOutputAmplitudeEuclideanVector_amplitudeLift hn e xi
  have hcoordinates : initializationStandardizedOutputAmplitudeVector n r z =
      EuclideanSpace.equiv (Fin n) ℝ xi := by
    have h := congrArg (EuclideanSpace.equiv (Fin n) ℝ) hstandardized
    change EuclideanSpace.equiv (Fin n) ℝ
      ((EuclideanSpace.equiv (Fin n) ℝ).symm
        (initializationStandardizedOutputAmplitudeVector n r z)) =
      EuclideanSpace.equiv (Fin n) ℝ xi
    exact h
  have henergy :
      initializationStandardizedOutputAmplitudeCenteredCovarianceMatrixEnergy n r
        (Module.finrank ℝ
          (frozenHiddenTaylorCosineFeatureSpan n r M
            (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
            (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))))
        (frozenHiddenTaylorCosineFeatureCoordinateRow n r M
          (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
          (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))) z ≤
        radius ^ 2 := by
    rw [← frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy_eq_raw n r M e z]
    rw [hstandardized]
    exact hgood
  have hresult := opNorm_frozenCenteredCosineCovariance_le_of_coordinateMatrixEnergy_le
    n r M
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)) z hradius henergy
  rw [hcoordinates] at hresult
  exact hresult

/-- The complement of the conditional coordinate-energy good event has the
same explicit Markov charge. -/
theorem measureReal_frozenHiddenTaylorConditionalCenteredCosineCoordinateGoodEvent_compl_le
    (n r M : ℕ) (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))]
    {radius : ℝ} (hradius : 0 < radius) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r)).real
      (frozenHiddenTaylorConditionalCenteredCosineCoordinateGoodEvent n r M e radius)ᶜ ≤
      ((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2 := by
  refine (measureReal_mono
    (s₂ := {xi | radius ^ 2 ≤
      frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e xi})
    ?_ (measure_ne_top _ _)).trans ?_
  · intro xi hxi
    change ¬ frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy n r M e xi ≤
      radius ^ 2 at hxi
    exact le_of_lt (lt_of_not_ge hxi)
  · exact measureReal_frozenHiddenTaylorConditionalCenteredCosineCoordinateEnergy_ge_le
      n r M hn e hradius

/-- The actual conditional coefficient-energy tail after the finite-rank
Markov reduction.  The remaining term is exactly the reference-minus-error
sublevel event, so the moving residual has never been treated as independent
of the standardized amplitudes. -/
theorem measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_coordinateMarkov
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))]
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    {radius u : ℝ} (hradius : 0 < radius) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ u} ≤
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi |
            inner ℝ
              (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
                (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
              (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) -
                radius *
                  ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
                    target v htarget hv‖ ^ 2 ≤ u} := by
  let μ : Measure (InitialAmplitudeEuclideanSpace n) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r)
  let G : Set (InitialAmplitudeEuclideanSpace n) :=
    frozenHiddenTaylorConditionalCenteredCosineCoordinateGoodEvent n r M e radius
  have hperturb : ∀ xi ∈ G,
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
        (EuclideanSpace.equiv (Fin n) ℝ xi)‖ ≤ radius := by
    intro xi hxi
    exact opNorm_frozenHiddenTaylorConditionalCenteredCosineCovariance_le_of_mem_goodEvent
      hn e hradius.le xi hxi
  have hbridge :=
    measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_actualReference_sub_opNorm_on
      hn e target v htarget hv μ G radius hperturb (u := u)
  have hgood : μ Gᶜ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_frozenHiddenTaylorConditionalCenteredCosineCoordinateGoodEvent_compl_le
        n r M hn e hradius)
  calc
    μ {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ u} ≤
        μ Gᶜ + μ {xi |
          inner ℝ
            (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
              (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
            (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) -
              radius *
                ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
                  target v htarget hv‖ ^ 2 ≤ u} := hbridge
    _ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
        μ {xi |
          inner ℝ
            (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
              (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
            (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) -
              radius *
                ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
                  target v htarget hv‖ ^ 2 ≤ u} :=
      add_le_add hgood le_rfl

/-- Adding a residual envelope converts the reference-minus-error event into
the manuscript's three-term common-energy tail: covariance Markov charge,
residual-envelope charge, and a fixed-reference energy sublevel event. -/
theorem measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_coordinateMarkov_and_norm
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    [FiniteDimensional ℝ
      (frozenHiddenTaylorCosineFeatureSpan n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e)))]
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    {radius L u : ℝ} (hradius : 0 < radius) :
    ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r))
      {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ u} ≤
      ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi | L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
            target v htarget hv‖} +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi |
            inner ℝ
              (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
                (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
              (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) ≤
                u + radius * L ^ 2} := by
  let μ : Measure (InitialAmplitudeEuclideanSpace n) :=
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
      (initializationStandardizedOutputAmplitudeEuclideanVector n r)
  let residualNorm : InitialAmplitudeEuclideanSpace n → ℝ := fun xi ↦
    ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖
  let referenceEnergy : InitialAmplitudeEuclideanSpace n → ℝ := fun xi ↦
    inner ℝ
      (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
      (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv)
  let comparison : Set (InitialAmplitudeEuclideanSpace n) :=
    {xi | referenceEnergy xi - radius * residualNorm xi ^ 2 ≤ u}
  let envelopeBad : Set (InitialAmplitudeEuclideanSpace n) :=
    {xi | L < residualNorm xi}
  let referenceBad : Set (InitialAmplitudeEuclideanSpace n) :=
    {xi | referenceEnergy xi ≤ u + radius * L ^ 2}
  have hcomparison : comparison ⊆ envelopeBad ∪ referenceBad := by
    intro xi hxi
    by_cases henvelope : L < residualNorm xi
    · exact Or.inl henvelope
    · right
      have hnorm : residualNorm xi ≤ L := le_of_not_gt henvelope
      have hresidual : 0 ≤ residualNorm xi := by
        dsimp [residualNorm]
        exact norm_nonneg _
      have hL : 0 ≤ L := hresidual.trans hnorm
      have hsq : residualNorm xi ^ 2 ≤ L ^ 2 :=
        (sq_le_sq₀ hresidual hL).mpr hnorm
      have herror : radius * residualNorm xi ^ 2 ≤ radius * L ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hradius.le
      change referenceEnergy xi - radius * residualNorm xi ^ 2 ≤ u at hxi
      change referenceEnergy xi ≤ u + radius * L ^ 2
      linarith
  have hcomparisonMeasure : μ comparison ≤ μ envelopeBad + μ referenceBad := by
    calc
      μ comparison ≤ μ (envelopeBad ∪ referenceBad) := measure_mono hcomparison
      _ ≤ μ envelopeBad + μ referenceBad := measure_union_le _ _
  have hmarkov :=
    measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_coordinateMarkov
      (n := n) (r := r) (M := M) hn e target v htarget hv hradius (u := u)
  calc
    μ {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ u} ≤
        ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) + μ comparison := by
          simpa only [μ, comparison, referenceEnergy, residualNorm] using hmarkov
    _ ≤ ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
        (μ envelopeBad + μ referenceBad) := add_le_add le_rfl hcomparisonMeasure
    _ = ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) + μ envelopeBad +
        μ referenceBad := by rw [add_assoc]
    _ = ENNReal.ofReal (((2 / 9 : ℝ) * (n : ℝ)⁻¹) / radius ^ 2) +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi | L < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
            target v htarget hv‖} +
        ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
          (initializationStandardizedOutputAmplitudeEuclideanVector n r))
          {xi |
            inner ℝ
              (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
                (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
              (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) ≤
                u + radius * L ^ 2} := by
          rfl

end

end MMNNTrain
