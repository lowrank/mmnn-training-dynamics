import MMNNTrain.Initialization.Fields.Uniform.InitializationUniformFixedBlockCompactifiedChordPointwiseHoeffding
import MMNNTrain.Model.Initialization.InitializationAllFrequencySupport
import MMNNTrain.Model.MathematicalAdapters.CompactifiedChordFiniteGrid
import MMNNTrain.Model.Operators.InnerKernelCompactifiedChordZMesh
import MMNNTrain.Initialization.Compression.Spectral.InitializationFiniteSourceGridUnion

/-! Uniform-in-source concentration for the initialized compactified chord. -/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

private abbrev widthOneChordMeasure :
    Measure (InitializationCoordinate 1 0 → ℝ) := initializationProbabilitySpace 1 0

private def widthOneInitializedCompactifiedChord (x y z : ℝ)
    (ω : InitializationCoordinate 1 0 → ℝ) : ℝ :=
  innerKernelCompactifiedChord
    (fixedParametersOfUniformFixedBlock (r := 0)
      (initializationUniformFixedBlock 1 0 ω)) x y z

private theorem widthOneInitializedCompactifiedChord_eq_summand (x y z : ℝ) :
    widthOneInitializedCompactifiedChord x y z =
      initializationCompactifiedChordSummand 1 0 x y z 0 := by
  funext ω
  rw [widthOneInitializedCompactifiedChord,
    innerKernelCompactifiedChord_initialization_eq_average]
  simp

private theorem integral_widthOneInitializedCompactifiedChord_eq (x y z : ℝ) :
    widthOneChordMeasure[widthOneInitializedCompactifiedChord x y z] =
      uniformSineFeatureLimitCompactifiedChordSection x y z := by
  rw [widthOneInitializedCompactifiedChord_eq_summand]
  exact integral_initializationCompactifiedChordSummand_eq 1 0 x y z 0

private theorem integrable_widthOneInitializedCompactifiedChord (x y z : ℝ) :
    Integrable (widthOneInitializedCompactifiedChord x y z) widthOneChordMeasure := by
  rw [widthOneInitializedCompactifiedChord_eq_summand]
  apply Integrable.of_bound
    (measurable_initializationCompactifiedChordSummand 1 0 x y z 0).aestronglyMeasurable 1
  filter_upwards [initializationCompactifiedChordSummand_mem_Icc 1 0 x y z 0] with ω hω
  simpa only [Real.norm_eq_abs] using (abs_le.mpr hω)

/-- The limiting compactified chord is one-Lipschitz in its source variable. -/
theorem abs_uniformSineFeatureLimitCompactifiedChordSection_sub_right_le
    (x y z w : ℝ) :
    |uniformSineFeatureLimitCompactifiedChordSection x y z -
        uniformSineFeatureLimitCompactifiedChordSection x y w| ≤ |z - w| := by
  let f := widthOneInitializedCompactifiedChord x y z
  let g := widthOneInitializedCompactifiedChord x y w
  have hf : Integrable f widthOneChordMeasure :=
    integrable_widthOneInitializedCompactifiedChord x y z
  have hg : Integrable g widthOneChordMeasure :=
    integrable_widthOneInitializedCompactifiedChord x y w
  have hpoint : ∀ᵐ ω ∂widthOneChordMeasure, |f ω - g ω| ≤ |z - w| := by
    filter_upwards [ae_mem_allInnerFrequencyUnitEvent 1 0] with ω hω
    have hfrequency : ∀ j : Fin 1,
        |(fixedParametersOfUniformFixedBlock (r := 0)
          (initializationUniformFixedBlock 1 0 ω)).innerFrequency j| ≤ 1 := by
      intro j
      exact hω j
    exact abs_innerKernelCompactifiedChord_sub_right_le_of_abs_innerFrequency_le_one
      _ (by norm_num) x y z w hfrequency
  rw [← integral_widthOneInitializedCompactifiedChord_eq x y z,
    ← integral_widthOneInitializedCompactifiedChord_eq x y w,
    ← integral_sub hf hg, ← Real.norm_eq_abs]
  calc
    ‖∫ ω, f ω - g ω ∂widthOneChordMeasure‖ ≤
        |z - w| * widthOneChordMeasure.real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [hpoint] with ω hω
      simpa only [Real.norm_eq_abs] using hω
    _ = |z - w| := by simp

/-- For fixed endpoints, failure of the limiting approximation somewhere on `[-1,1]`. -/
def initializationCompactifiedChordSourceUniformTailEvent
    (n r N : ℕ) (x y ε : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {ω | ∃ z ∈ Icc (-1 : ℝ) 1,
      ε + 4 / (N : ℝ) ≤
        |innerKernelCompactifiedChord
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y z -
          uniformSineFeatureLimitCompactifiedChordSection x y z|}

/-- The corresponding bad event on the finite source grid. -/
def initializationCompactifiedChordSourceGridTailEvent
    (n r N : ℕ) (x y ε : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  finiteSourceGridBadEvent (compactifiedChordSourceGrid N)
    (fun z (_ : Fin 1) ↦
      {ω | ε ≤
        |innerKernelCompactifiedChord
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y z -
          uniformSineFeatureLimitCompactifiedChordSection x y z|})

/-- On the unit-frequency support event, a continuum failure causes a grid failure. -/
theorem initializationCompactifiedChordSourceUniformTailEvent_subset_grid_of_frequency
    {n r N : ℕ} (hn : 0 < n) (hN : 0 < N) (x y ε : ℝ) :
    allInnerFrequencyUnitEvent n r ∩
        initializationCompactifiedChordSourceUniformTailEvent n r N x y ε ⊆
      initializationCompactifiedChordSourceGridTailEvent n r N x y ε := by
  intro ω hω
  rcases hω with ⟨hfrequencyEvent, z, hz, hbad⟩
  obtain ⟨q, hq, _, hzq⟩ := compactifiedChordSourceGrid_covers hN z hz
  have hfrequency : ∀ j : Fin n,
      |(fixedParametersOfUniformFixedBlock (r := r)
        (initializationUniformFixedBlock n r ω)).innerFrequency j| ≤ 1 := by
    intro j
    exact hfrequencyEvent j
  have hactual :
      |innerKernelCompactifiedChord
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y z -
        innerKernelCompactifiedChord
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y q| ≤ 2 / (N : ℝ) :=
    (abs_innerKernelCompactifiedChord_sub_right_le_of_abs_innerFrequency_le_one
      _ hn x y z q hfrequency).trans hzq
  have hlimit :
      |uniformSineFeatureLimitCompactifiedChordSection x y z -
        uniformSineFeatureLimitCompactifiedChordSection x y q| ≤ 2 / (N : ℝ) :=
    (abs_uniformSineFeatureLimitCompactifiedChordSection_sub_right_le x y z q).trans hzq
  refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, ?_⟩⟩
  refine Set.mem_iUnion.mpr ⟨(0 : Fin 1), ?_⟩
  change ε ≤
    |innerKernelCompactifiedChord
      (fixedParametersOfUniformFixedBlock (r := r)
        (initializationUniformFixedBlock n r ω)) x y q -
      uniformSineFeatureLimitCompactifiedChordSection x y q|
  have htriangle :
      |innerKernelCompactifiedChord
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y z -
        uniformSineFeatureLimitCompactifiedChordSection x y z| ≤
      2 / (N : ℝ) +
        |innerKernelCompactifiedChord
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y q -
          uniformSineFeatureLimitCompactifiedChordSection x y q| + 2 / (N : ℝ) := by
    calc
      _ ≤ |innerKernelCompactifiedChord
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y z -
        innerKernelCompactifiedChord
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y q| +
        |innerKernelCompactifiedChord
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y q -
          uniformSineFeatureLimitCompactifiedChordSection x y z| := abs_sub_le _ _ _
      _ ≤ 2 / (N : ℝ) +
        (|innerKernelCompactifiedChord
          (fixedParametersOfUniformFixedBlock (r := r)
            (initializationUniformFixedBlock n r ω)) x y q -
          uniformSineFeatureLimitCompactifiedChordSection x y q| + 2 / (N : ℝ)) := by
        apply add_le_add hactual
        calc
          _ ≤ |innerKernelCompactifiedChord
              (fixedParametersOfUniformFixedBlock (r := r)
                (initializationUniformFixedBlock n r ω)) x y q -
              uniformSineFeatureLimitCompactifiedChordSection x y q| +
              |uniformSineFeatureLimitCompactifiedChordSection x y q -
                uniformSineFeatureLimitCompactifiedChordSection x y z| := abs_sub_le _ _ _
          _ ≤ _ := by
            apply add_le_add le_rfl
            simpa [abs_sub_comm] using hlimit
      _ = _ := by ring
  rw [show 4 / (N : ℝ) = 2 / (N : ℝ) + 2 / (N : ℝ) by ring] at hbad
  linarith

/-- The one-dimensional grid costs exactly `N+1` pointwise Hoeffding charges. -/
theorem initializationCompactifiedChordSourceGridTailEvent_measureReal_le
    {n r N : ℕ} (hn : n ≠ 0) (hN : 0 < N) (x y ε : ℝ) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationCompactifiedChordSourceGridTailEvent n r N x y ε) ≤
      ((N + 1 : ℕ) : ℝ) *
        (2 * Real.exp (-((n : ℝ) * ε) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1))) := by
  let sites := compactifiedChordSourceGrid N
  let charge := 2 * Real.exp (-((n : ℝ) * ε) ^ 2 /
    (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
      boundedIntervalSubgaussianVariance (-1) 1))
  calc
    _ ≤ ∑ _z ∈ sites, ∑ _q : Fin 1, charge := by
      apply measureReal_finiteSourceGridBadEvent_le_of_site_bounds
      intro z hz q
      exact innerKernelCompactifiedChord_pointwise_absTail_measureReal_le
        hn x y z ε hε
    _ = (sites.card : ℝ) * charge := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = ((N + 1 : ℕ) : ℝ) * charge := by
      rw [card_compactifiedChordSourceGrid hN]

/-- Uniform-in-source compactified chord concentration for fixed endpoints. -/
theorem initializationCompactifiedChordSourceUniformTailEvent_measureReal_le
    {n r N : ℕ} (hn : 0 < n) (hN : 0 < N) (x y ε : ℝ) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationCompactifiedChordSourceUniformTailEvent n r N x y ε) ≤
      ((N + 1 : ℕ) : ℝ) *
        (2 * Real.exp (-((n : ℝ) * ε) ^ 2 /
          (2 * ∑ _j ∈ (Finset.univ : Finset (Fin n)),
            boundedIntervalSubgaussianVariance (-1) 1))) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let continuum := initializationCompactifiedChordSourceUniformTailEvent n r N x y ε
  let grid := initializationCompactifiedChordSourceGridTailEvent n r N x y ε
  let supported := allInnerFrequencyUnitEvent n r ∩ continuum
  have hae : continuum =ᵐ[μ] supported := by
    filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with ω hω
    apply propext
    constructor
    · exact fun h ↦ ⟨hω, h⟩
    · exact fun h ↦ h.2
  have hsubset : supported ⊆ grid :=
    initializationCompactifiedChordSourceUniformTailEvent_subset_grid_of_frequency hn hN x y ε
  change μ.real continuum ≤ _
  rw [measureReal_congr hae]
  calc
    μ.real supported ≤ μ.real grid :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ _ := initializationCompactifiedChordSourceGridTailEvent_measureReal_le
      hn.ne' hN x y ε hε

end

end MMNNTrain
