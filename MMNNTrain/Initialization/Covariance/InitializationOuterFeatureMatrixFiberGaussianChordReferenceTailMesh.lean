import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceModulus
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordReferenceTailGrid

/-!
The compactified source-square continuation of the reference-centered
Gaussian-chord tail.  This combines the finite reference grid with the actual
and averaged kernel moduli, retaining the all-row energy charge explicitly.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The two kernel mesh moduli and the averaged reference energy charge. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
    (n r N : ℕ) (tau : ℝ) : ℝ :=
  2 * ((outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N)) +
    2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))

/-- The actual Gaussian chord differs from its deterministic reference by
more than a grid deviation plus the explicit compactified mesh excess. -/
def initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
    (n r N : ℕ) (deviation tau : ℝ) : Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ x ∈ Icc (-1 : ℝ) 1, ∃ y ∈ Icc (-1 : ℝ) 1,
    deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N tau <
      |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y|}

/-- Outside the source-grid reference tail and the all-row energy tail, the
actual kernel stays within its reference by the grid deviation plus the two
mesh moduli. -/
theorem initialization_outerFeatureMatrixFiberGaussianChordReferenceAbsTail_le_meshExcess
    {n r N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (z : InitializationCoordinate n r → ℝ) {deviation tau : ℝ} (htau : 0 ≤ tau)
    (hfrequency : z ∈ allInnerFrequencyUnitEvent n r)
    (henergyTail : z ∉ allHiddenWeightRowEnergyTailEvent n r tau)
    (hgrid : z ∉ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailSourceGridEvent
      n r (compactifiedChordSourceGrid N) deviation)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
      deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N tau := by
  have hfixedFrequency : ∀ j : Fin n, |(decodeInitialization z).1.innerFrequency j| ≤ 1 :=
    decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z hfrequency
  have henergy : ∀ i : Fin r,
      ∑ j, |(decodeInitialization z).2.hiddenWeight i j| ^ 2 ≤ tau := by
    intro i
    have hrow : z ∉ hiddenWeightRowEnergyTailEvent n r i tau := by
      intro htail
      apply henergyTail
      exact Set.mem_iUnion.mpr ⟨i, htail⟩
    change ¬ tau ≤ ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 at hrow
    have hlt : ∑ j, z (.hiddenWeight i j : InitializationCoordinate n r) ^ 2 < tau :=
      lt_of_not_ge hrow
    simpa only [decodeInitialization_hiddenWeight, sq_abs] using hlt.le
  obtain ⟨q, hq, hq1, hq2, hqdist⟩ := compactifiedChordEndpointGrid_covers hN x hx y hy
  rcases Finset.mem_product.mp hq with ⟨hqSource1, hqSource2⟩
  have hactual : |outerFeatureMatrixFiberGaussianChordKernel
      (outerFeatureMatrixEnvironmentTuple n r z) x y -
        outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2| ≤
      (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N) := by
    calc
      |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2| ≤
        (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau *
          (|x - q.1| + |y - q.2|) :=
        initialization_outerFeatureMatrixFiberGaussianChordKernel_modulus_of_rowEnergy
          z htau hfixedFrequency henergy hx hy hq1 hq2
      _ ≤ (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N) := by
        gcongr
  have hnode : |outerFeatureMatrixFiberGaussianChordKernel
      (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2 -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2| ≤
      deviation := by
    apply le_of_not_gt
    intro hnode
    apply hgrid
    simp only [initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailSourceGridEvent,
      finiteSourceGridBadEvent, Set.mem_iUnion]
    refine ⟨q.1, hqSource1, (⟨q.2, hqSource2⟩ : compactifiedChordSourceGrid N), ?_⟩
    change deviation < |outerFeatureMatrixFiberGaussianChordKernel
      (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2 -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2|
    exact hnode
  have hreference : |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2 -
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| ≤
      (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N) +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
    calc
      |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2 -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| =
        |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2| := by
            rw [abs_sub_comm]
      _ ≤ (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau *
            (|x - q.1| + |y - q.2|) +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) :=
        initialization_outerFeatureMatrixFiberGaussianChordReference_modulus_of_rowEnergy
          hn htau hx hy hq1 hq2
      _ ≤ (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N) +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
        gcongr
  calc
    |outerFeatureMatrixFiberGaussianChordKernel
        (outerFeatureMatrixEnvironmentTuple n r z) x y -
      initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| =
        |(outerFeatureMatrixFiberGaussianChordKernel
            (outerFeatureMatrixEnvironmentTuple n r z) x y -
          outerFeatureMatrixFiberGaussianChordKernel
            (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2) +
          (outerFeatureMatrixFiberGaussianChordKernel
            (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2 -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2) +
          (initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2 -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)| := by
            congr 1
            ring
    _ ≤ |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) x y -
        outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2| +
        |outerFeatureMatrixFiberGaussianChordKernel
          (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2 -
        initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2| +
        |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2 -
          initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| := by
            calc
              _ ≤ |(outerFeatureMatrixFiberGaussianChordKernel
                    (outerFeatureMatrixEnvironmentTuple n r z) x y -
                  outerFeatureMatrixFiberGaussianChordKernel
                    (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2) +
                  (outerFeatureMatrixFiberGaussianChordKernel
                    (outerFeatureMatrixEnvironmentTuple n r z) q.1 q.2 -
                  initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2)| +
                  |initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r q.1 q.2 -
                    initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y| :=
                abs_add_le _ _
              _ ≤ _ := by gcongr; exact abs_add_le _ _
    _ ≤ (outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N) +
        deviation + ((outerWeightVariance r : ℝ) * (r : ℝ) * (n : ℝ) * tau * (4 / N) +
          2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2))) := by
            gcongr
    _ = deviation + initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess
        n r N tau := by
          simp only [initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailMeshExcess]
          ring

/-- The compactified reference-centered tail cannot occur outside the
simultaneous unit-frequency support, all-row energy tail, and finite grid
reference tail. -/
theorem not_mem_initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
    {n r N : ℕ} (hn : n ≠ 0) (hN : 0 < N)
    (z : InitializationCoordinate n r → ℝ) {deviation tau : ℝ} (htau : 0 ≤ tau)
    (hfrequency : z ∈ allInnerFrequencyUnitEvent n r)
    (henergyTail : z ∉ allHiddenWeightRowEnergyTailEvent n r tau)
    (hgrid : z ∉ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailSourceGridEvent
      n r (compactifiedChordSourceGrid N) deviation) :
    z ∉ initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
      n r N deviation tau := by
  intro htail
  rcases htail with ⟨x, hx, y, hy, hfar⟩
  exact (not_lt_of_ge
    (initialization_outerFeatureMatrixFiberGaussianChordReferenceAbsTail_le_meshExcess
      hn hN z htau hfrequency henergyTail hgrid hx hy)) hfar

/-- The compactified reference-centered Gaussian-chord tail is bounded by
the literal finite-grid charge plus the all-row energy charge. -/
theorem
    referenceAbsTail_compactified_measureReal_le
    {n r N : ℕ} (k : Fin n) (hn : n ≠ 0) (hr : 0 < r) (hN : 0 < N)
    (profileEpsilon deviation tau : ℝ) (hprofileEpsilon : 0 ≤ profileEpsilon)
    (hdeviation : 0 ≤ deviation)
    (hdeviation_lt_reference : ∀ x ∈ compactifiedChordSourceGrid N,
      ∀ y ∈ compactifiedChordSourceGrid N,
        deviation < initializationOuterFeatureMatrixFiberGaussianChordReferenceKernel n r x y)
    (htau : 0 ≤ tau) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
        n r N deviation tau) ≤
      ∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
          n r x y profileEpsilon deviation +
        2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let continuum :=
    initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent n r N
      deviation tau
  let grid := initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailSourceGridEvent
    n r (compactifiedChordSourceGrid N) deviation
  let energy := allHiddenWeightRowEnergyTailEvent n r tau
  let supported : Set (InitializationCoordinate n r → ℝ) :=
    Set.inter (allInnerFrequencyUnitEvent n r) continuum
  have hae : continuum =ᵐ[μ] supported := by
    filter_upwards [ae_mem_allInnerFrequencyUnitEvent n r] with z hz
    apply propext
    constructor
    · intro h
      exact ⟨hz, h⟩
    · exact fun h ↦ h.2
  have hsubset : supported ⊆ energy ∪ grid := by
    intro z hz
    rcases hz with ⟨hfrequency, hcontinuum⟩
    by_cases henergy : z ∈ energy
    · exact Or.inl henergy
    right
    by_contra hgrid
    exact
      not_mem_initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCompactifiedEvent
        hn hN z htau hfrequency henergy hgrid hcontinuum
  have hgridBound : μ.real grid ≤
      ∑ x ∈ compactifiedChordSourceGrid N, ∑ y : compactifiedChordSourceGrid N,
        initializationOuterFeatureMatrixFiberGaussianChordReferenceAbsTailCharge
          n r x y profileEpsilon deviation := by
    dsimp only [μ, grid]
    exact
      initialization_outerFeatureMatrixFiberGaussianChordReferenceAbsTail_grid_measureReal_le_sum
        k hn hr (compactifiedChordSourceGrid N) profileEpsilon deviation hprofileEpsilon
        hdeviation hdeviation_lt_reference
  have henergyBound : μ.real energy ≤
      2 * (r : ℝ) * (n : ℝ) * Real.exp (-(3 * tau / 2)) := by
    dsimp only [μ, energy]
    exact initialization_allHiddenWeight_row_energy_tail_measureReal_le_two_mul_r_mul_n_mul_exp
      n r hn htau
  change μ.real continuum ≤ _
  rw [measureReal_congr hae]
  calc
    μ.real supported ≤ μ.real (energy ∪ grid) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real energy + μ.real grid := measureReal_union_le _ _
    _ ≤ _ := by simpa only [add_comm] using add_le_add henergyBound hgridBound

end

end MMNNTrain
