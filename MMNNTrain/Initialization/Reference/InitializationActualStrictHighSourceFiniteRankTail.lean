import MMNNTrain.Initialization.Reference.InitializationActualStrictHighProjectedGaussianGlobalTail
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighSourceTail
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskStrictLocalizedSharpTail

/-!
# Finite-rank tail for the actual strict-high source field

On full entry, the complete source map has a width-free operator bound.
Combining this with the unconditional rank-sized amplitude tail controls the
actual high source field without using a full-width Gaussian radius.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The full source-field tail at the sum of two radii is contained in the
union of the actual strict-high and strict-complement field tails.  This is
the converse triangle-inequality direction needed to replace a coarse full
source radius by the finite-rank high-field radius plus the complement radius.
-/
theorem initializationSourceInitialAmplitudeL2HilbertTailEvent_subset_actualStrictHigh_or_complement
    {n r M : ℕ} (tau fullRadius complementRadius : ℝ) :
    initializationSourceInitialAmplitudeL2HilbertTailEvent n r
      (fullRadius + complementRadius) ⊆
      initializationActualStrictHighSourceTailEvent n r M tau fullRadius ∪
        initializationActualStrictComplementSourceTailEvent n r M tau complementRadius := by
  intro z hz
  by_contra hnot
  rw [Set.mem_union] at hnot
  rcases not_or.mp hnot with ⟨hhigh, hcomplement⟩
  change ¬ fullRadius ≤
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ at hhigh
  change ¬ complementRadius ≤
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ at hcomplement
  change fullRadius + complementRadius ≤
    ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ at hz
  let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
  let xi : InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r z
  let high : InitialAmplitudeEuclideanSpace n :=
    (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
  let complement : InitialAmplitudeEuclideanSpace n :=
    initializationActualStrictComplement (n := n) (r := r) M tau z
  let L := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
  have hsplit : high + complement = xi := by
    change (sourceActualCompressionStrictProjectedAmplitudePair e M tau xi).fst +
      (sourceActualCompressionStrictProjectedAmplitudePair e M tau xi).snd = xi
    rw [sourceActualCompressionStrictProjectedAmplitudePair_eq_toEuclideanLin]
    exact sourceActualCompressionStrictHighProjection_add_complement_apply (M := M) e tau xi
  have hmap : L high + L complement = L xi := by
    rw [← L.map_add, hsplit]
  have hhigh' : ‖L high‖ < fullRadius := lt_of_not_ge hhigh
  have hcomplement' : ‖L complement‖ < complementRadius :=
    lt_of_not_ge hcomplement
  have hnorm : ‖L xi‖ ≤ ‖L high‖ + ‖L complement‖ := by
    rw [← hmap]
    exact norm_add_le _ _
  linarith

/-- Measure form of the source-field tail decomposition; the two component
tail bounds can be supplied independently and their charges add directly. -/
theorem measure_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_actualStrictHigh_and_complement
    {n r M : ℕ} (tau fullRadius complementRadius : ℝ)
    {highFailure complementFailure : ℝ≥0∞}
    (hhigh : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictHighSourceTailEvent n r M tau fullRadius) ≤ highFailure)
    (hcomplement : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) ≤
          complementFailure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationSourceInitialAmplitudeL2HilbertTailEvent n r
        (fullRadius + complementRadius)) ≤ highFailure + complementFailure := by
  calc
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictHighSourceTailEvent n r M tau fullRadius ∪
          initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) :=
      measure_mono
        (initializationSourceInitialAmplitudeL2HilbertTailEvent_subset_actualStrictHigh_or_complement
          tau fullRadius complementRadius)
    _ ≤ (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictHighSourceTailEvent n r M tau fullRadius) +
        (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          (initializationActualStrictComplementSourceTailEvent n r M tau complementRadius) :=
      measure_union_le _ _
    _ ≤ highFailure + complementFailure := add_le_add hhigh hcomplement

#print axioms initializationSourceInitialAmplitudeL2HilbertTailEvent_subset_actualStrictHigh_or_complement
#print axioms measure_initializationSourceInitialAmplitudeL2HilbertTailEvent_le_of_actualStrictHigh_and_complement

/-- A rank-sized amplitude radius and the full-entry source-map bound yield
the literal high-source tail with only the full-entry and Gaussian charges.
The scalar hypotheses leave the eventual polylogarithmic schedule explicit. -/
theorem measure_initializationActualStrictHighSourceTailEvent_le_finiteRankGaussian
    {n r M : ℕ} (hn : n ≠ 0) (tau : ℝ)
    (B A W H R radius : ℝ) (hW : 0 ≤ W) (hR : 0 ≤ R)
    {delta : ℝ} (hdelta : 0 < delta)
    (hgaussian :
      (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2) ≤ R ^ 2)
    (hscale : Real.sqrt (1 + (r : ℝ) * W ^ 2) * R < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictHighSourceTailEvent n r M tau radius) ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ + ENNReal.ofReal delta := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let high := fun z : InitializationCoordinate n r → ℝ ↦
    (sourceActualCompressionStrictHighProjectionMatrix
      (M := M) (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  let q : ℝ := (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
    (Real.log delta⁻¹ + 1 / 2)
  have hsubset : initializationActualStrictHighSourceTailEvent n r M tau radius ⊆
      (fullEntryEvent n r B A W H)ᶜ ∪ {z | q ≤ ‖high z‖ ^ 2} := by
    intro z hz
    by_cases hentry : z ∈ fullEntryEvent n r B A W H
    · right
      by_contra hbad
      have hsmall : ‖high z‖ ^ 2 < q := lt_of_not_ge hbad
      have hnorm : ‖high z‖ ≤ R := by
        apply (sq_le_sq₀ (norm_nonneg _) hR).mp
        exact hsmall.le.trans hgaussian
      have hsource := fullEntryEvent_norm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_le
        hn B A W H z hentry (high z) hW
      have hfactor : 0 ≤ Real.sqrt (1 + (r : ℝ) * W ^ 2) := Real.sqrt_nonneg _
      have hbound : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z) (high z)‖ < radius :=
        (hsource.trans (mul_le_mul_of_nonneg_left hnorm hfactor)).trans_lt hscale
      change radius ≤ ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z) (high z)‖ at hz
      exact (not_lt_of_ge hz) hbound
    · exact Or.inl hentry
  have htail := measure_initializationActualStrictHighAmplitude_norm_sq_ge_of_failureBudget
    (r := r) (M := M) hn tau hdelta
  calc
    μ (initializationActualStrictHighSourceTailEvent n r M tau radius) ≤
        μ ((fullEntryEvent n r B A W H)ᶜ ∪ {z | q ≤ ‖high z‖ ^ 2}) :=
      measure_mono hsubset
    _ ≤ μ (fullEntryEvent n r B A W H)ᶜ + μ {z | q ≤ ‖high z‖ ^ 2} :=
      measure_union_le _ _
    _ ≤ μ (fullEntryEvent n r B A W H)ᶜ + ENNReal.ofReal delta := by
      have htail' : μ {z | q ≤ ‖high z‖ ^ 2} ≤ ENNReal.ofReal delta := htail
      exact add_le_add le_rfl htail'

#print axioms measure_initializationActualStrictHighSourceTailEvent_le_finiteRankGaussian

/-- Charging full entry by its existing Gaussian budget makes the finite-rank
high-source estimate entirely unconditional once the scalar radius fits. -/
theorem measure_initializationActualStrictHighSourceTailEvent_le_finiteRankBudget
    {n r M : ℕ} (hn : n ≠ 0) (tau : ℝ)
    (B A W H R radius : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hR : 0 ≤ R)
    {delta : ℝ} (hdelta : 0 < delta)
    (hgaussian :
      (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2) ≤ R ^ 2)
    (hscale : Real.sqrt (1 + (r : ℝ) * W ^ 2) * R < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictHighSourceTailEvent n r M tau radius) ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal delta := by
  exact (measure_initializationActualStrictHighSourceTailEvent_le_finiteRankGaussian
    hn tau B A W H R radius hW hR hdelta hgaussian hscale).trans
      (add_le_add_left
        (measure_fullEntryEvent_compl_le_gaussianBudget n r B A W H hB hA hW hH) _)

#print axioms measure_initializationActualStrictHighSourceTailEvent_le_finiteRankBudget

/-- Explicit finite-rank Gaussian radius for a failure allocation `delta`. -/
noncomputable def initializationStrictHighFiniteRankGaussianAmplitudeRadius
    (r M : ℕ) (delta : ℝ) : ℝ :=
  Real.sqrt ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
    (Real.log delta⁻¹ + 1 / 2))

/-- The high-source radius obtained by applying the full-entry source-map
factor to the finite-rank amplitude radius, with one unit of strict slack. -/
noncomputable def initializationStrictHighFiniteRankGaussianSourceRadius
    (r M : ℕ) (W delta : ℝ) : ℝ :=
  Real.sqrt (1 + (r : ℝ) * W ^ 2) *
    initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta + 1

/-- The fully explicit high-source tail needs only positive full-entry caps
and a failure allocation `delta ≤ 1`; no radius-fitting hypotheses remain. -/
theorem measure_initializationActualStrictHighSourceTailEvent_le_explicitFiniteRankBudget
    {n r M : ℕ} (hn : n ≠ 0) (tau : ℝ)
    (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictHighSourceTailEvent n r M tau
        (initializationStrictHighFiniteRankGaussianSourceRadius r M W delta)) ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H) +
        ENNReal.ofReal delta := by
  let q : ℝ := (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
    (Real.log delta⁻¹ + 1 / 2)
  have hinv : (1 : ℝ) ≤ delta⁻¹ := (one_le_inv₀ hdelta).2 hdeltaOne
  have hlog : 0 ≤ Real.log delta⁻¹ := Real.log_nonneg hinv
  have hq : 0 ≤ q := by
    dsimp only [q]
    positivity
  have hR : 0 ≤ initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta := by
    unfold initializationStrictHighFiniteRankGaussianAmplitudeRadius
    exact Real.sqrt_nonneg _
  have hgaussian : q ≤
      (initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta) ^ 2 := by
    unfold initializationStrictHighFiniteRankGaussianAmplitudeRadius
    exact (Real.sq_sqrt hq).ge
  have hscale : Real.sqrt (1 + (r : ℝ) * W ^ 2) *
      initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta <
        initializationStrictHighFiniteRankGaussianSourceRadius r M W delta := by
    unfold initializationStrictHighFiniteRankGaussianSourceRadius
    linarith
  exact measure_initializationActualStrictHighSourceTailEvent_le_finiteRankBudget
    hn tau B A W H
    (initializationStrictHighFiniteRankGaussianAmplitudeRadius r M delta)
    (initializationStrictHighFiniteRankGaussianSourceRadius r M W delta)
    hB hA hW hH hR hdelta hgaussian hscale

#print axioms measure_initializationActualStrictHighSourceTailEvent_le_explicitFiniteRankBudget

end

end MMNNTrain
