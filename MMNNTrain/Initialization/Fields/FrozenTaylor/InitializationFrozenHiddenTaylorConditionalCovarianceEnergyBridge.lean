import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorConditionalAmplitudeFactorization
import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenWeightedCosineCenteredCovariance
import MMNNTrain.Model.Operators.OuterCovarianceLowerPerturbation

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
environment fixed and the standardized amplitude supplied explicitly.  Its
cosine rows are already determined before the amplitude is sampled. -/
noncomputable def frozenHiddenTaylorConditionalStandardizedCosineCovariance
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) (xi : InitialAmplitudeEuclideanSpace n) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  outerWeightMatrixEnvironmentFrozenHiddenTaylorStandardizedCosineCovariance n r M
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
    (EuclideanSpace.equiv (Fin n) ℝ xi)

/-- The deterministic `1 / 3` covariance reference for the frozen cosine
rows of a conditional non-amplitude fibre. -/
noncomputable def frozenHiddenTaylorConditionalReferenceCosineCovariance
    (n r M : ℕ) (e : NonAmplitudeEnvironment n r) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  outerWeightMatrixEnvironmentFrozenHiddenTaylorReferenceCosineCovariance n r M
    (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
    (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))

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
  rw [← frozenStandardizedCosineCovariance_amplitudeLift_eq_nonAmplitudeLift e
    (physicalInitialAmplitudeOfEuclidean xi) (EuclideanSpace.equiv (Fin n) ℝ xi) M]
  exact frozenHiddenTaylorConditionalCoefficientEnergy_eq_standardizedCosineCovariance
    hn e (physicalInitialAmplitudeOfEuclidean xi) (EuclideanSpace.equiv (Fin n) ℝ xi)
    target v htarget hv (euclideanAmplitude_eq_sqrt_physicalInitialAmplitudeOfEuclidean hn xi)

/-- A deterministic lower comparison on `G` splits a sublevel event into the
complement of `G` and the corresponding comparison sublevel event.  No
independence between the comparison and the energy is used here. -/
theorem measure_sublevel_le_measure_compl_add_sublevel_of_le_on
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (energy comparison : α → ℝ)
    (G : Set α) {u : ℝ} (hlower : ∀ a ∈ G, comparison a ≤ energy a) :
    μ {a | energy a ≤ u} ≤ μ Gᶜ + μ {a | comparison a ≤ u} := by
  have hsubset : {a | energy a ≤ u} ⊆ Gᶜ ∪ {a | comparison a ≤ u} := by
    intro a ha
    by_cases haG : a ∈ G
    · right
      exact (hlower a haG).trans ha
    · left
      exact haG
  calc
    μ {a | energy a ≤ u} ≤ μ (Gᶜ ∪ {a | comparison a ≤ u}) := measure_mono hsubset
    _ ≤ μ Gᶜ + μ {a | comparison a ≤ u} := measure_union_le _ _

/-- On a covariance-good amplitude event, the conditional coefficient-energy
lower tail reduces to the lower tail of any deterministic quadratic-form
comparison.  The comparison may depend on the amplitude, which is essential
for the literal residual section. -/
theorem measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_quadratic_lower_on
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (μ : Measure (InitialAmplitudeEuclideanSpace n)) (G : Set (InitialAmplitudeEuclideanSpace n))
    (comparison : InitialAmplitudeEuclideanSpace n → ℝ) {u : ℝ}
    (hlower : ∀ xi ∈ G, comparison xi ≤
      inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv)) :
    μ {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ u} ≤
      μ Gᶜ + μ {xi | comparison xi ≤ u} := by
  apply measure_sublevel_le_measure_compl_add_sublevel_of_le_on μ
    (fun xi ↦ frozenHiddenTaylorConditionalCoefficientEnergy n r M e
      (physicalInitialAmplitudeOfEuclidean xi) target v) comparison G
  intro xi hxi
  rw [frozenHiddenTaylorConditionalCoefficientEnergy_eq_conditionalCosineCovariance
    hn e xi target v htarget hv]
  exact hlower xi hxi

/-- The manuscript's weighted-covariance comparison at the literal shared
amplitude residual.  It preserves the reference quadratic form instead of
replacing it by a generally unavailable global `L²` coercivity constant. -/
theorem frozenHiddenTaylorConditionalCoefficientEnergy_reference_sub_opNorm_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v)
    (reference : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure)
    (ε : ℝ)
    (hperturb : ‖reference -
      frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi‖ ≤ ε) :
    inner ℝ (reference
      (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
      (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) -
        ε * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2 ≤
      frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v := by
  rw [frozenHiddenTaylorConditionalCoefficientEnergy_eq_conditionalCosineCovariance
    hn e xi target v htarget hv]
  exact quadratic_reference_sub_opNorm_le reference
    (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi) ε
    (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) hperturb

/-- The preceding reference-minus-error comparison specialized to the actual
frozen cosine reference `R₀ = (3 n)⁻¹ Σₖ cₖ ⊗ cₖ`.  Its hypothesis is exactly
the still-open centered covariance operator tail. -/
theorem frozenHiddenTaylorConditionalCoefficientEnergy_actualReference_sub_opNorm_le
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (xi : InitialAmplitudeEuclideanSpace n) (target v : ℝ → ℝ)
    (htarget : Continuous target) (hv : Continuous v) (ε : ℝ)
    (hperturb :
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
        (EuclideanSpace.equiv (Fin n) ℝ xi)‖ ≤ ε) :
    inner ℝ
      (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
      (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) -
        ε * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2 ≤
      frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v := by
  rw [frozenHiddenTaylorConditionalCoefficientEnergy_eq_conditionalCosineCovariance
    hn e xi target v htarget hv]
  simpa only [frozenHiddenTaylorConditionalReferenceCosineCovariance,
    frozenHiddenTaylorConditionalStandardizedCosineCovariance] using
    frozenHiddenTaylorReferenceCosineCovariance_sub_opNorm_le n r M
      (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
      (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
      (EuclideanSpace.equiv (Fin n) ℝ xi) ε
      (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) hperturb

/-- On an amplitude event where the weighted covariance is close to a fixed
reference, the energy lower tail reduces to the exact reference-minus-error
comparison tail.  This is the deterministic reduction used before the
manuscript's Gaussian-field small ball and rowwise Bernstein estimates. -/
theorem measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_reference_sub_opNorm_on
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (μ : Measure (InitialAmplitudeEuclideanSpace n)) (G : Set (InitialAmplitudeEuclideanSpace n))
    (reference : Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure)
    (ε : ℝ) {u : ℝ}
    (hperturb : ∀ xi ∈ G, ‖reference -
      frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi‖ ≤ ε) :
    μ {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ u} ≤
      μ Gᶜ + μ {xi |
        inner ℝ (reference
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) -
            ε *
              ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2 ≤
          u} := by
  apply measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_quadratic_lower_on
    hn e target v htarget hv μ G
    (fun xi ↦
      inner ℝ (reference
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
        (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) -
          ε *
            ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2)
  intro xi hxi
  rw [← frozenHiddenTaylorConditionalCoefficientEnergy_eq_conditionalCosineCovariance
    hn e xi target v htarget hv]
  exact frozenHiddenTaylorConditionalCoefficientEnergy_reference_sub_opNorm_le
    hn e xi target v htarget hv reference ε (hperturb xi hxi)

/-- The conditional energy-tail reduction with the literal frozen reference
covariance.  The sole probabilistic input left in its premise is the norm
tail of the centered covariance `R_ξ - R₀`. -/
theorem measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_actualReference_sub_opNorm_on
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (μ : Measure (InitialAmplitudeEuclideanSpace n)) (G : Set (InitialAmplitudeEuclideanSpace n))
    (ε : ℝ) {u : ℝ}
    (hperturb : ∀ xi ∈ G,
      ‖outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance n r M
        (outerWeightMatrixEnvironmentTuple n r (nonAmplitudeEnvironmentLift n r e))
        (initializationOuterWeightMatrix n r (nonAmplitudeEnvironmentLift n r e))
        (EuclideanSpace.equiv (Fin n) ℝ xi)‖ ≤ ε) :
    μ {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ u} ≤
      μ Gᶜ + μ {xi |
        inner ℝ
          (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e
            (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv) -
            ε *
              ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2 ≤
          u} := by
  apply measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_reference_sub_opNorm_on
    hn e target v htarget hv μ G
    (frozenHiddenTaylorConditionalReferenceCosineCovariance n r M e) ε
  intro xi hxi
  rw [norm_sub_rev]
  simpa only [frozenHiddenTaylorConditionalReferenceCosineCovariance,
    frozenHiddenTaylorConditionalStandardizedCosineCovariance,
    outerWeightMatrixEnvironmentFrozenHiddenTaylorCenteredCosineCovariance] using hperturb xi hxi

/-- The covariance-good-event reduction in the form needed for the manuscript:
a uniform `κ ‖f_ξ‖²` lower form leaves only the residual-norm small-ball event.
The residual remains amplitude-dependent throughout. -/
theorem measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_residual_norm_sq_lower_on
    {n r M : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (htarget : Continuous target) (hv : Continuous v)
    (μ : Measure (InitialAmplitudeEuclideanSpace n)) (G : Set (InitialAmplitudeEuclideanSpace n))
    (κ : ℝ) {u : ℝ}
    (hlower : ∀ xi ∈ G,
      κ * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2 ≤
        inner ℝ (frozenHiddenTaylorConditionalStandardizedCosineCovariance n r M e xi
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv))
          (frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv)) :
    μ {xi | frozenHiddenTaylorConditionalCoefficientEnergy n r M e
        (physicalInitialAmplitudeOfEuclidean xi) target v ≤ u} ≤
      μ Gᶜ + μ {xi |
        κ * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi target v htarget hv‖ ^ 2 ≤
          u} := by
  apply measure_frozenHiddenTaylorConditionalCoefficientEnergy_le_of_quadratic_lower_on
    hn e target v htarget hv μ G
    (fun xi ↦ κ * ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
      target v htarget hv‖ ^ 2)
  intro xi hxi
  exact hlower xi hxi

end

end MMNNTrain
