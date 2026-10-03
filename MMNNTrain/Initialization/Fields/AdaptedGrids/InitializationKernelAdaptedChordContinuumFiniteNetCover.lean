import MMNNTrain.Initialization.Fields.FrozenResidual.InitializationFrozenResidualNormJointMeasurability
import MMNNTrain.Initialization.Fields.AdaptedGrids.InitializationKernelAdaptedChordFiniteNetGlobalSmallBall

/-!
# Pathwise finite-net cover of the weighted continuum event

The existing compactified-chart covering lemma applies once the unmultiplied
residual norm bounds the weighted field's endpoint Lipschitz constant.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The explicit finite set of compactified endpoints at grid resolution `N`. -/
def adaptedChordGridNodes (N : ℕ) (hN : 0 < N) : Finset CompactifiedChordEndpoint :=
  Finset.univ.image (compactifiedChordEndpointGridPoint hN)

/-- A small weighted-field value anywhere on the endpoint square gives a
small value at a finite node whenever the residual norm is capped. -/
theorem frozenReferenceCosineCompactifiedField_smallBall_exists_gridNode
    {n r M N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (e : NonAmplitudeEnvironment n r)
    (he : e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    (target : RealTrigPolynomial) (xi : InitialAmplitudeEuclideanSpace n)
    {u R : ℝ} (hR : 0 ≤ R) (hmesh : R * (4 / (N : ℝ)) ≤ u / 2)
    (hnorm : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e xi
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R)
    (hsmall : ∃ p : CompactifiedChordEndpoint,
      ‖frozenReferenceCosineCompactifiedField n r M e target xi p‖ ≤ u) :
    ∃ p ∈ adaptedChordGridNodes N hN,
      ‖frozenReferenceCosineCompactifiedField n r M e target xi p‖ ≤ 3 * u / 2 := by
  let Y (eta : InitialAmplitudeEuclideanSpace n) (p : CompactifiedChordEndpoint) :=
    frozenReferenceCosineCompactifiedField n r M e target eta p
  let G : Set (InitialAmplitudeEuclideanSpace n) :=
    {eta | ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e eta target.eval
      (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R}
  have hLip : ∀ eta ∈ G, ∀ p q : CompactifiedChordEndpoint,
      ‖Y eta p - Y eta q‖ ≤
        R * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) := by
    intro eta heta p q
    have hbound := norm_sub_frozenReferenceCosineCompactifiedField_le
      (M := M) hn e he target eta p q
    calc
      ‖Y eta p - Y eta q‖ ≤
          (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) *
            ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M e eta target.eval
              (fun _ ↦ 1) target.continuous_eval continuous_const‖ := hbound
      _ ≤ (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) * R :=
        mul_le_mul_of_nonneg_left heta (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = R * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) := by ring
  have hcover := compactifiedChordEndpointSmallBall_subset_grid_of_lipschitz
    hN Y G hR hmesh hLip
  have hmem : xi ∈ G ∩ {eta | ∃ p : CompactifiedChordEndpoint, ‖Y eta p‖ ≤ u} :=
    ⟨hnorm, hsmall⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hmem)
  refine ⟨compactifiedChordEndpointGridPoint hN i, ?_, hi⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- The continuum bad event lies in the union of the good-environment
failure, the residual-norm failure, and one measurable finite-grid event. -/
theorem frozenReferenceCosineCompactifiedField_continuumSmallBall_subset_charges
    {n r M N Q : ℕ} (hn : n ≠ 0) (hQ : 0 < Q)
    (target : RealTrigPolynomial) {delta B u R : ℝ}
    (hR : 0 ≤ R) (hmesh : R * (4 / (Q : ℝ)) ≤ u / 2) :
    {z : InitializationCoordinate n r → ℝ |
      ∃ p : CompactifiedChordEndpoint,
        ‖frozenReferenceCosineCompactifiedField n r M
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ⊆
      {z | nonAmplitudeEnvironmentTuple n r z ∉
        scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B} ∪
      {z | R < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖} ∪
      {z | ∃ p ∈ adaptedChordGridNodes Q hQ,
        ‖frozenReferenceCosineCompactifiedField n r M
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ 3 * u / 2} := by
  intro z hz
  by_cases he : nonAmplitudeEnvironmentTuple n r z ∈
      scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B
  · by_cases hnorm : ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) target.eval
        (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R
    · exact Or.inr
        (frozenReferenceCosineCompactifiedField_smallBall_exists_gridNode
          hn hQ (nonAmplitudeEnvironmentTuple n r z) he.1.2 target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
          hR hmesh hnorm hz)
    · exact Or.inl (Or.inr (lt_of_not_ge hnorm))
  · exact Or.inl (Or.inl he)

/-- The scheduled good-environment failure probability, reused without
expanding its full coordinate-space expression. -/
noncomputable def scheduledAdaptedChordGoodEnvironmentFailure
    (n r M N : ℕ) (delta B : ℝ) : ENNReal :=
  ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
    (nonAmplitudeEnvironmentTuple n r))
    (scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B)ᶜ

/-- The continuum weighted small-ball event has an explicit global charge.
The three environment-failure terms arise from separately transporting the
finite-node event and residual-norm failure; no measurability of the
continuum existential event is assumed. -/
theorem measure_frozenReferenceCosineCompactifiedField_continuumSmallBall_le
    {n r M N Q : ℕ} (hn : n ≠ 0) (hN : 0 < N) (hQ : 0 < Q)
    (target : RealTrigPolynomial) {delta sigma B D u : ℝ}
    (hdelta : 0 < delta) (hdetmesh : 1600 / (N : ℝ) ≤ delta / 2)
    (hsigma : 0 < sigma) (hsigmaSq : sigma ^ 2 ≤ (delta / 2) / 5 ^ 4)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hlog : 1 < Real.log (n : ℝ))
    (hu : 0 < u)
    (huR : 3 * u / 2 ≤ B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D)
    (hchartmesh : (B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) *
      (4 / (Q : ℝ)) ≤ u / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        ‖frozenReferenceCosineCompactifiedField n r M
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
      scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
        (scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
          ENNReal.ofReal (logarithmicTailTolerance n D)) +
        (scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B +
          (ENNReal.ofReal (logarithmicTailTolerance n D) +
            ENNReal.ofReal
              (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 *
                (B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D) ^ 2 *
                  (3 * u / 2) ^ 3))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let G := scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B
  let R := B + target.coefficientSum + frozenResidualNormLogarithmicRadius n D
  let A : Set (InitializationCoordinate n r → ℝ) := {z | X z ∉ G}
  let Bbad : Set (InitializationCoordinate n r → ℝ) :=
    {z | R < ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
      (X z) (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
      target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖}
  let C : Set (InitializationCoordinate n r → ℝ) :=
    {z | ∃ p ∈ adaptedChordGridNodes Q hQ,
      ‖frozenReferenceCosineCompactifiedField n r M (X z) target
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ 3 * u / 2}
  let g := scheduledAdaptedChordGoodEnvironmentFailure n r M N delta B
  let q := ENNReal.ofReal (logarithmicTailTolerance n D)
  let c := ENNReal.ofReal
    (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 * R ^ 2 * (3 * u / 2) ^ 3)
  have hR : 0 ≤ R :=
    add_nonneg (add_nonneg hB target.coefficientSum_nonneg)
      (frozenResidualNormLogarithmicRadius_nonneg n D)
  have hcover :
      {z : InitializationCoordinate n r → ℝ |
        ∃ p : CompactifiedChordEndpoint,
          ‖frozenReferenceCosineCompactifiedField n r M (X z) target
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ⊆
        (A ∪ Bbad) ∪ C := by
    simpa only [X, A, Bbad, C, R, G] using
      (frozenReferenceCosineCompactifiedField_continuumSmallBall_subset_charges
        (N := N) hn hQ target hR hchartmesh)
  have hX : Measurable X := by
    unfold X nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hA : μ A = g := by
    rw [show A = X ⁻¹' Gᶜ by rfl,
      ← Measure.map_apply hX
        (measurableSet_scheduledAdaptedChordGoodEnvironmentEvent n r M N delta B).compl]
    rfl
  have hBbad : μ Bbad ≤ g + q := by
    simpa only [μ, X, G, R, Bbad, g, q,
      scheduledAdaptedChordGoodEnvironmentFailure] using
      (measure_frozenResidualUnmultipliedNormFailure_le_of_goodEnvironment
        (N := N) hn target delta B D hB hD hlog)
  have hC : μ C ≤ g + (q + c) := by
    have hu' : 0 < 3 * u / 2 := by linarith
    simpa only [μ, X, G, R, C, g, q, c,
      scheduledAdaptedChordGoodEnvironmentFailure] using
      (measure_map_frozenReferenceCosineCompactifiedField_finiteNet_le_of_goodEnvironment
        (N := N) hn hN target (adaptedChordGridNodes Q hQ)
        hdelta hdetmesh hsigma hsigmaSq hB hD hlog hu' huR)
  calc
    μ {z | ∃ p : CompactifiedChordEndpoint,
        ‖frozenReferenceCosineCompactifiedField n r M (X z) target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
        μ ((A ∪ Bbad) ∪ C) := measure_mono hcover
    _ ≤ (μ A + μ Bbad) + μ C :=
      (measure_union_le _ _).trans
        (add_le_add (measure_union_le A Bbad) le_rfl)
    _ ≤ g + (g + q) + (g + (q + c)) :=
      add_le_add (add_le_add hA.le hBbad) hC

end

end MMNNTrain
