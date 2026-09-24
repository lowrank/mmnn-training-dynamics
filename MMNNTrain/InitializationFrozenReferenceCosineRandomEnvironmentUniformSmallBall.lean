import MMNNTrain.InitializationFrozenReferenceCosineConditionalNodeIntegration
import MMNNTrain.InitializationFrozenCandidateFiveEventIntersectionSmallBall

/-!
# Cubic uniform small ball in the random non-amplitude environment

The conditional fifth-power node charge and the pathwise residual-norm
Lipschitz bound are combined on one raw good event. The environment and
residual failures are charged once, not once per chart node.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The canonical chart mesh also has a cubic bound when every node estimate
is restricted to the same pathwise good event. -/
theorem measure_compactifiedChordEndpointSmallBall_le_cubic_canonical_on_event
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (μ : Measure Ω) (Y : Ω → CompactifiedChordEndpoint → F) (G : Set Ω)
    {u L c : ℝ} (hu : 0 < u) (huL : u ≤ L) (hc : 0 ≤ c)
    (hLip : ∀ z ∈ G, ∀ p q : CompactifiedChordEndpoint,
      ‖Y z p - Y z q‖ ≤ L * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|))
    (hnode : ∀ i : {p : ℝ × ℝ //
        p ∈ compactifiedChordEndpointGrid (Nat.ceil (8 * L / u))},
      μ (G ∩ {z | ‖Y z (compactifiedChordEndpointGridPoint
        (compactifiedFiveSmallBallCanonicalNet_calibration hu huL).1 i)‖ ≤ 3 * u / 2}) ≤
          ENNReal.ofReal (c * u ^ 5)) :
    μ {z | ∃ p : CompactifiedChordEndpoint, ‖Y z p‖ ≤ u} ≤
      μ Gᶜ + ENNReal.ofReal (256 * c * L ^ 2 * u ^ 3) := by
  rcases compactifiedFiveSmallBallCanonicalNet_calibration hu huL with
    ⟨hN, hmesh, hNupper⟩
  have hbase := measure_compactifiedChordEndpointSmallBall_le_of_inter_lipschitz_grid
    μ hN Y G (le_trans hu.le huL) hmesh hLip (ENNReal.ofReal (c * u ^ 5)) hnode
  have hLpos : 0 < L := lt_of_lt_of_le hu huL
  have hcard : (((Nat.ceil (8 * L / u) + 1 : ℕ) : ℝ) ^ 2) ≤
      (16 * L / u) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hNupper
  have hcharge : (((Nat.ceil (8 * L / u) + 1 : ℕ) : ℝ) ^ 2) *
      (c * u ^ 5) ≤ 256 * c * L ^ 2 * u ^ 3 := by
    calc
      _ ≤ (16 * L / u) ^ 2 * (c * u ^ 5) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 256 * c * L ^ 2 * u ^ 3 := by field_simp; ring
  have hchargeENN :
      ((Nat.ceil (8 * L / u) + 1) ^ 2 : ℝ≥0∞) * ENNReal.ofReal (c * u ^ 5) ≤
        ENNReal.ofReal (256 * c * L ^ 2 * u ^ 3) := by
    have hcast : ((Nat.ceil (8 * L / u) + 1) ^ 2 : ℝ≥0∞) =
        ENNReal.ofReal ((((Nat.ceil (8 * L / u) + 1 : ℕ) : ℝ) ^ 2)) := by norm_cast
    rw [hcast, ← ENNReal.ofReal_mul (by positivity :
      0 ≤ (((Nat.ceil (8 * L / u) + 1 : ℕ) : ℝ) ^ 2))]
    exact ENNReal.ofReal_le_ofReal hcharge
  exact hbase.trans (add_le_add le_rfl hchargeENN)

/-- A uniform fifth singular margin on a measurable environment event gives
a cubic continuum small-ball bound for the actual random-environment
reference-cosine field. -/
theorem measure_frozenReferenceCosine_randomEnvironment_uniformSmallBall_le
    {n r M : ℕ} (hn : n ≠ 0) (target : RealTrigPolynomial)
    (A : Set (NonAmplitudeEnvironment n r)) (hA : MeasurableSet A)
    (hfrequency : ∀ e ∈ A, e ∈ nonAmplitudeEnvironmentInnerFrequencyUnitEvent n r)
    {sigma u R : ℝ} (hu : 0 < u) (huR : u ≤ R) (hsigma : 0 < sigma)
    (hmargin : ∀ e ∈ A, ∀ p : CompactifiedChordEndpoint,
      sigma ≤ LinearMap.singularValues
        (frozenHiddenTaylorConditionalCosineKernelAdaptedAnalysisMap
          (n := n) (r := r) (M := M) e
          (nonAmplitudeEnvironmentCompactifiedChordSection n r p.1.1 p.1.2 e)
          (continuous_nonAmplitudeEnvironmentCompactifiedChordSection
            n r p.1.1 p.1.2 e) trigonometricFiveTests) 4) :
    let G : Set (InitializationCoordinate n r → ℝ) :=
      {z | nonAmplitudeEnvironmentTuple n r z ∈ A ∧
        ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
          target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R}
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∃ p : CompactifiedChordEndpoint,
        ‖frozenReferenceCosineCompactifiedField n r M
          (nonAmplitudeEnvironmentTuple n r z) target
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p‖ ≤ u} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)) Gᶜ +
        ENNReal.ofReal
          (256 * (3 * (√(2 * Real.pi) * sigma)⁻¹) ^ 5 * R ^ 2 * u ^ 3) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let Y (z : InitializationCoordinate n r → ℝ) (p : CompactifiedChordEndpoint) :=
    frozenReferenceCosineCompactifiedField n r M
      (nonAmplitudeEnvironmentTuple n r z) target
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p
  let G : Set (InitializationCoordinate n r → ℝ) :=
    {z | nonAmplitudeEnvironmentTuple n r z ∈ A ∧
      ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
        (nonAmplitudeEnvironmentTuple n r z)
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
        target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ ≤ R}
  let alpha : ℝ := (√(2 * Real.pi) * sigma)⁻¹
  have halpha : 0 ≤ alpha := by dsimp [alpha]; positivity
  have hR : 0 ≤ R := le_trans hu.le huR
  have hLip : ∀ z ∈ G, ∀ p q : CompactifiedChordEndpoint,
      ‖Y z p - Y z q‖ ≤
        R * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) := by
    intro z hz p q
    have hraw := norm_sub_frozenReferenceCosineCompactifiedField_le (M := M) hn
      (nonAmplitudeEnvironmentTuple n r z) (hfrequency _ hz.1) target
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z) p q
    calc
      ‖Y z p - Y z q‖ ≤
          (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) *
            ‖frozenHiddenTaylorConditionalResidualSectionL2 n r M
              (nonAmplitudeEnvironmentTuple n r z)
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
              target.eval (fun _ ↦ 1) target.continuous_eval continuous_const‖ := hraw
      _ ≤ (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) * R := by
        gcongr
        exact hz.2
      _ = R * (|p.1.1 - q.1.1| + |p.1.2 - q.1.2|) := by ring
  have hcharge :
      (ENNReal.ofReal alpha * ENNReal.ofReal (2 * (3 * u / 2))) ^ 5 =
        ENNReal.ofReal ((3 * alpha) ^ 5 * u ^ 5) := by
    have hpositive : 0 ≤ alpha * (3 * u) := by positivity
    convert (ENNReal.ofReal_pow hpositive 5).symm using 1
    · rw [← ENNReal.ofReal_mul halpha]
      congr 1
      ring_nf
    · congr 1
      ring
  have hnode (i : {p : ℝ × ℝ //
      p ∈ compactifiedChordEndpointGrid (Nat.ceil (8 * R / u))}) :
      μ (G ∩ {z | ‖Y z (compactifiedChordEndpointGridPoint
        (compactifiedFiveSmallBallCanonicalNet_calibration hu huR).1 i)‖ ≤ 3 * u / 2}) ≤
        ENNReal.ofReal ((3 * alpha) ^ 5 * u ^ 5) := by
    let p := compactifiedChordEndpointGridPoint
      (compactifiedFiveSmallBallCanonicalNet_calibration hu huR).1 i
    have hsubset : G ∩ {z | ‖Y z p‖ ≤ 3 * u / 2} ⊆
        {z | nonAmplitudeEnvironmentTuple n r z ∈ A ∧ ‖Y z p‖ ≤ 3 * u / 2} := by
      intro z hz
      exact ⟨hz.1.1, hz.2⟩
    have hfixed := measure_frozenReferenceCosine_fixedNode_inter_environment_le
      hn target p A hA hsigma (fun e he ↦ hmargin e he p)
        (u := 3 * u / 2)
    exact (measure_mono hsubset).trans (by rw [hcharge] at hfixed; exact hfixed)
  have hbound := measure_compactifiedChordEndpointSmallBall_le_cubic_canonical_on_event
    μ Y G hu huR (by positivity : 0 ≤ (3 * alpha) ^ 5) hLip hnode
  simpa only [μ, Y, G, alpha] using hbound

#print axioms measure_frozenReferenceCosine_randomEnvironment_uniformSmallBall_le
#print axioms measure_compactifiedChordEndpointSmallBall_le_cubic_canonical_on_event

end

end MMNNTrain
