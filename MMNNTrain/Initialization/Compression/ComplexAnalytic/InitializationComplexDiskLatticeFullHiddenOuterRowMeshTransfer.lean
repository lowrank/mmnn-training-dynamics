import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenAllOutputTail
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexHiddenMeshEnvelope
import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexInnerFeatureModulus

/-!
Deterministic mesh-to-disk transfer for initialized outer-row pairings.

The finite all-output tail controls the outer-weight pairing only at lattice
nodes.  This file records the separate deterministic extension mechanism:
an inner-feature modulus induces a hidden-coordinate modulus, which induces
an outer-row modulus.  No probability estimate is proved here.
-/

namespace MMNNTrain

open Set
open scoped BigOperators

noncomputable section

/-- The complex pairing of a real outer-weight row with hidden coordinates. -/
def complexOuterWeightRowHiddenPairing {n r : ℕ} (fixed : FixedParameters n r)
    (trainable : TrainableParameters n r) (outerWeight : Fin r → ℝ) (ζ : ℂ) : ℂ :=
  ∑ i, (outerWeight i : ℂ) * complexHiddenCoordinate fixed trainable i ζ

/-- A supplied coordinatewise hidden modulus transfers to the corresponding
outer-row pairing, with the literal weighted row modulus. -/
theorem norm_outerWeightRowComplexHiddenCoordinate_sub_le_of_hidden_modulus
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (outerWeight : Fin r → ℝ) (ζ ξ : ℂ) (L : Fin r → ℝ)
    (hhidden : ∀ i, ‖complexHiddenCoordinate fixed trainable i ζ -
      complexHiddenCoordinate fixed trainable i ξ‖ ≤ L i * ‖ζ - ξ‖) :
    ‖complexOuterWeightRowHiddenPairing fixed trainable outerWeight ζ -
      complexOuterWeightRowHiddenPairing fixed trainable outerWeight ξ‖ ≤
      (∑ i, |outerWeight i| * L i) * ‖ζ - ξ‖ := by
  unfold complexOuterWeightRowHiddenPairing
  have hsum :
      (∑ i, (outerWeight i : ℂ) * complexHiddenCoordinate fixed trainable i ζ) -
          ∑ i, (outerWeight i : ℂ) * complexHiddenCoordinate fixed trainable i ξ =
        ∑ i, (outerWeight i : ℂ) *
          (complexHiddenCoordinate fixed trainable i ζ -
            complexHiddenCoordinate fixed trainable i ξ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  calc
    ‖∑ i, (outerWeight i : ℂ) *
        (complexHiddenCoordinate fixed trainable i ζ -
          complexHiddenCoordinate fixed trainable i ξ)‖ ≤
        ∑ i, ‖(outerWeight i : ℂ) *
          (complexHiddenCoordinate fixed trainable i ζ -
            complexHiddenCoordinate fixed trainable i ξ)‖ :=
      norm_sum_le _ _
    _ = ∑ i, |outerWeight i| * ‖complexHiddenCoordinate fixed trainable i ζ -
          complexHiddenCoordinate fixed trainable i ξ‖ := by
      simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i, |outerWeight i| * (L i * ‖ζ - ξ‖) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hhidden i) (abs_nonneg _)
    _ = (∑ i, |outerWeight i| * L i) * ‖ζ - ξ‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- A finite mesh and a literal outer-row modulus bound control the pairing
on every covered point. -/
theorem norm_outerWeightRowComplexHiddenCoordinate_le_of_finite_mesh
    {n r : ℕ} (fixed : FixedParameters n r) (trainable : TrainableParameters n r)
    (outerWeight : Fin r → ℝ) (center : ℂ) (R : ℝ) (sites : Finset ℂ)
    (nodeBound modulusBound δ : ℝ) (L : Fin r → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hδ : 0 ≤ δ)
    (hmesh : ∀ ζ : ℂ, ‖ζ - center‖ ≤ R → ∃ ξ ∈ sites, ‖ζ - ξ‖ ≤ δ)
    (hsites : ∀ ξ ∈ sites, ‖ξ - center‖ ≤ R)
    (hnode : ∀ ξ ∈ sites,
      ‖complexOuterWeightRowHiddenPairing fixed trainable outerWeight ξ‖ ≤ nodeBound)
    (hhidden : ∀ ζ ξ : ℂ, ‖ζ - center‖ ≤ R → ‖ξ - center‖ ≤ R → ∀ i,
      ‖complexHiddenCoordinate fixed trainable i ζ -
        complexHiddenCoordinate fixed trainable i ξ‖ ≤ L i * ‖ζ - ξ‖)
    (hrow : ∑ i, |outerWeight i| * L i ≤ modulusBound)
    {ζ : ℂ} (hζ : ‖ζ - center‖ ≤ R) :
    ‖complexOuterWeightRowHiddenPairing fixed trainable outerWeight ζ‖ ≤
      nodeBound + modulusBound * δ := by
  obtain ⟨ξ, hξsites, hξdist⟩ := hmesh ζ hζ
  have hrow_nonneg : 0 ≤ ∑ i, |outerWeight i| * L i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hL i)
  have hmodulus :=
    norm_outerWeightRowComplexHiddenCoordinate_sub_le_of_hidden_modulus
      fixed trainable outerWeight ζ ξ L (hhidden ζ ξ hζ (hsites ξ hξsites))
  have htransfer : (∑ i, |outerWeight i| * L i) * ‖ζ - ξ‖ ≤
      modulusBound * δ := by
    calc
      (∑ i, |outerWeight i| * L i) * ‖ζ - ξ‖ ≤
          (∑ i, |outerWeight i| * L i) * δ :=
        mul_le_mul_of_nonneg_left hξdist hrow_nonneg
      _ ≤ modulusBound * δ := mul_le_mul_of_nonneg_right hrow hδ
  calc
    ‖complexOuterWeightRowHiddenPairing fixed trainable outerWeight ζ‖ =
        ‖complexOuterWeightRowHiddenPairing fixed trainable outerWeight ξ +
          (complexOuterWeightRowHiddenPairing fixed trainable outerWeight ζ -
            complexOuterWeightRowHiddenPairing fixed trainable outerWeight ξ)‖ := by
      congr 1
      ring
    _ ≤ ‖complexOuterWeightRowHiddenPairing fixed trainable outerWeight ξ‖ +
        ‖complexOuterWeightRowHiddenPairing fixed trainable outerWeight ζ -
          complexOuterWeightRowHiddenPairing fixed trainable outerWeight ξ‖ :=
      norm_add_le _ _
    _ ≤ nodeBound + (∑ i, |outerWeight i| * L i) * ‖ζ - ξ‖ :=
      add_le_add (hnode ξ hξsites) hmodulus
    _ ≤ nodeBound + modulusBound * δ := by
      simpa only [add_comm] using add_le_add_left htransfer nodeBound

/-- The existing inner sine modulus gives a two-layer weighted modulus for a
decoded initialized outer row on a finite disk mesh. -/
theorem norm_initializationOuterWeightRowComplexHiddenCoordinate_le_of_frequency_mesh
    {n r : ℕ} (R Ω : ℝ) (sites : Finset ℂ) (k : Fin n)
    (nodeBound δ : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hΩ : 0 ≤ Ω) (hδ : 0 ≤ δ)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ Ω)
    (hsites : ∀ ξ ∈ sites, ‖ξ‖ ≤ R)
    (hmesh : ∀ ζ : ℂ, ‖ζ‖ ≤ R → ∃ ξ ∈ sites, ‖ζ - ξ‖ ≤ δ)
    (hnode : ∀ ξ ∈ sites,
      ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
        (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ξ‖ ≤ nodeBound)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
      (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ζ‖ ≤
      nodeBound +
        (∑ i, |z (.outerWeight k i)| *
          (∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
            (Ω * Real.exp (Ω * R)))) * δ := by
  let L : Fin r → ℝ := fun i =>
    ∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
      (Ω * Real.exp (Ω * R))
  have hL : ∀ i, 0 ≤ L i := by
    intro i
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (abs_nonneg _) (mul_nonneg hΩ (Real.exp_pos _).le)
  have hhidden : ∀ ζ ξ : ℂ, ‖ζ - (0 : ℂ)‖ ≤ R → ‖ξ - (0 : ℂ)‖ ≤ R → ∀ i,
      ‖complexHiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i ζ -
        complexHiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i ξ‖ ≤
        L i * ‖ζ - ξ‖ := by
    intro ζ' ξ hζ' hξ i
    have hinner : ∀ j,
        ‖complexInnerFeature (decodeInitialization z).1 j ζ' -
          complexInnerFeature (decodeInitialization z).1 j ξ‖ ≤
          (Ω * Real.exp (Ω * R)) * ‖ζ' - ξ‖ := by
      intro j
      exact norm_complexInnerFeature_sub_le_of_norm_le_of_abs_innerFrequency_le
        (decodeInitialization z).1 j ζ' ξ hΩ
        (by simpa only [sub_zero] using hζ') (by simpa only [sub_zero] using hξ)
        (hfrequency j)
    have hcentered :=
      norm_initializationCenteredComplexHiddenCoordinate_sub_le_of_inner_modulus
        (decodeInitialization z).1 i ζ' ξ z
        (fun _ => Ω * Real.exp (Ω * R)) hinner
    have heq :
        complexHiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i ζ' -
            complexHiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i ξ =
          initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ζ' z -
            initializationCenteredComplexHiddenCoordinate (decodeInitialization z).1 i ξ z := by
      rw [complexHiddenCoordinate_decoded_eq_initializationCentered_add_hiddenBias,
        complexHiddenCoordinate_decoded_eq_initializationCentered_add_hiddenBias]
      ring
    rw [heq]
    simpa only [L] using hcentered
  have hrow : ∑ i, |z (.outerWeight k i)| * L i ≤
      ∑ i, |z (.outerWeight k i)| *
        (∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
          (Ω * Real.exp (Ω * R))) := by rfl
  have hbase := norm_outerWeightRowComplexHiddenCoordinate_le_of_finite_mesh
    (decodeInitialization z).1 (decodeInitialization z).2
    (fun i => z (.outerWeight k i)) (0 : ℂ) R sites nodeBound
    (∑ i, |z (.outerWeight k i)| * L i) δ L hL hδ
    (fun w hw => hmesh w (by simpa only [sub_zero] using hw))
    (fun ξ hξ => by simpa only [sub_zero] using hsites ξ hξ)
    hnode hhidden hrow (by simpa only [sub_zero] using hζ)
  simpa only [sub_zero, L] using hbase

/-- The explicit complex disk lattice supplies the covering and site-in-disk
conditions required by the preceding frequency-mesh transfer. -/
theorem norm_initializationOuterWeightRowComplexHiddenCoordinate_le_of_frequency_complexDiskLattice
    {n r : ℕ} (R Ω : ℝ) (N : ℕ) (k : Fin n)
    (nodeBound : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N) (hΩ : 0 ≤ Ω)
    (hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ Ω)
    (hnode : ∀ ξ ∈ complexDiskLatticeMesh R N,
      ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
        (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ξ‖ ≤ nodeBound)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
      (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ζ‖ ≤
      nodeBound +
        (∑ i, |z (.outerWeight k i)| *
          (∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
            (Ω * Real.exp (Ω * R)))) * (2 * R / N) := by
  have hδ : 0 ≤ 2 * R / (N : ℝ) := by positivity
  exact norm_initializationOuterWeightRowComplexHiddenCoordinate_le_of_frequency_mesh
    R Ω (complexDiskLatticeMesh R N) k nodeBound (2 * R / N) hΩ hδ
    hfrequency (fun ξ hξ => norm_le_of_mem_complexDiskLatticeMesh hξ)
    (complexDiskLatticeMesh_covers hR hN) hnode hζ

/-- On the full hidden event, avoiding the existing simultaneous finite
output-row lattice tail gives disk control of every outer-row pairing once an
explicit two-layer weighted modulus is supplied.  This is deterministic and
contains neither a new probability bound nor an outer-sine estimate. -/
theorem norm_initializationOuterWeightRowComplexHiddenCoordinate_le_of_mem_fullHiddenGoodEvent_of_not_mem_allOutputNormTail
    {n r : ℕ} (R : ℝ) (N : ℕ) (nodeBound energyBound biasBound ε M : ℝ)
    {z : InitializationCoordinate n r → ℝ}
    (hR : 0 < R) (hN : 0 < N)
    (hgood : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    (hnot : z ∉ initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent
      n r R N nodeBound energyBound biasBound ε)
    (hrow : ∀ k : Fin n, ∑ i, |z (.outerWeight k i)| *
      (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * Real.exp R) ≤ M)
    (k : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) :
    ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
      (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ζ‖ ≤
      ε + M * (2 * R / N) := by
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    change ∀ j, |z (.innerFrequency j)| ≤ 1
    exact hgood.1.1
  have hnode : ∀ ξ ∈ complexDiskLatticeMesh R N,
      ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
        (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ξ‖ ≤ ε := by
    intro ξ hξ
    have hnotge : ¬ ε ≤
        ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
          (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ξ‖ := by
      intro hge
      apply hnot
      apply mem_initializationComplexDiskLatticeFullHiddenAllOutputNormTailEvent_iff
        n r R N nodeBound energyBound biasBound ε z |>.mpr
      refine ⟨k, ξ, hξ, hgood, ?_⟩
      simpa only [complexOuterWeightRowHiddenPairing] using hge
    exact le_of_lt (lt_of_not_ge hnotge)
  have hbase :=
    norm_initializationOuterWeightRowComplexHiddenCoordinate_le_of_frequency_complexDiskLattice
      R 1 N k ε hR hN (by norm_num) hfrequency hnode hζ
  calc
    ‖complexOuterWeightRowHiddenPairing (decodeInitialization z).1
        (decodeInitialization z).2 (fun i => z (.outerWeight k i)) ζ‖ ≤
        ε + (∑ i, |z (.outerWeight k i)| *
          (∑ j, |(decodeInitialization z).2.hiddenWeight i j| *
            (1 * Real.exp (1 * R)))) * (2 * R / N) := hbase
    _ = ε + (∑ i, |z (.outerWeight k i)| *
          (∑ j, |(decodeInitialization z).2.hiddenWeight i j| * Real.exp R)) *
            (2 * R / N) := by simp only [one_mul]
    _ ≤ ε + M * (2 * R / N) := by
      gcongr
      exact hrow k

end

end MMNNTrain
