import MMNNTrain.Model.Analysis.SourceCellAveragePoincare
import MMNNTrain.Initialization.Compression.Spectral.InitializationAmplitudeCompressionApproximation
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Equal-cell source projection in normalized `L²`

This file constructs the concrete finite-dimensional space of functions that
are constant on the equal cells of `[-1,1]`.  Cells are represented by `Ioc`
sets, so distinct generators overlap only on no points at all; the local
Poincare estimate continues to use `Icc`, whose endpoint difference is null.

The norm of the explicit cell-average candidate is written as the sum of its
cell residual integrals.  Orthogonal best approximation and
`sourceCellProjectionResidual_le_of_pairwiseEnergy` then give the manuscript's
global residual bound.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped BigOperators ENNReal Function

noncomputable section

private instance sourceEqualCell_normalizedIntervalMeasure_isFinite :
    IsFiniteMeasure normalizedIntervalMeasure :=
  ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩

/-- Endpoint number `k` in the equal subdivision of `[-1,1]` into `J`
cells. -/
def sourceEqualCellEndpoint (J k : ℕ) : ℝ :=
  -1 + 2 * (k : ℝ) / J

/-- The `k`th equal source cell.  The half-open convention makes the finite
family disjoint; omission of the left endpoint `-1` is null for the source
measure. -/
def sourceEqualCell (J : ℕ) (k : Fin J) : Set ℝ :=
  Ioc (sourceEqualCellEndpoint J k)
    (sourceEqualCellEndpoint J (k + 1))

theorem sourceEqualCellEndpoint_zero (J : ℕ) :
    sourceEqualCellEndpoint J 0 = -1 := by
  simp [sourceEqualCellEndpoint]

theorem sourceEqualCellEndpoint_eq_one {J : ℕ} (hJ : 0 < J) :
    sourceEqualCellEndpoint J J = 1 := by
  unfold sourceEqualCellEndpoint
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  field_simp [hJ']
  ring

theorem sourceEqualCellEndpoint_mem_sourceIcc {J : ℕ} (hJ : 0 < J)
    (k : Fin J) :
    sourceEqualCellEndpoint J k ∈ Icc (-1 : ℝ) 1 := by
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkJ : (k : ℝ) ≤ J := by
    exact_mod_cast (Nat.le_of_lt k.isLt)
  constructor
  · unfold sourceEqualCellEndpoint
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hk0)
      (Nat.cast_nonneg J))
  · unfold sourceEqualCellEndpoint
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    have hratio : (k : ℝ) / J ≤ 1 := by
      apply (div_le_iff₀ hJ0).2
      nlinarith [hkJ]
    have htwice : 2 * ((k : ℝ) / J) ≤ 2 :=
      by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 2)
    calc
      -1 + 2 * (k : ℝ) / J = -1 + 2 * ((k : ℝ) / J) := by ring
      _ ≤ -1 + 2 := by linarith
      _ = 1 := by norm_num

theorem sourceEqualCellEndpoint_succ_mem_sourceIcc {J : ℕ} (hJ : 0 < J)
    (k : Fin J) :
    sourceEqualCellEndpoint J (k + 1) ∈ Icc (-1 : ℝ) 1 := by
  have hk0 : (0 : ℝ) ≤ (k : ℕ) + 1 := by positivity
  have hkJ : (k : ℕ) + 1 ≤ J := k.isLt
  constructor
  · unfold sourceEqualCellEndpoint
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num)
      (by exact_mod_cast hk0)) (Nat.cast_nonneg J))
  · unfold sourceEqualCellEndpoint
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    have hkJ' : ((k : ℕ) + 1 : ℝ) ≤ J := by exact_mod_cast hkJ
    have hkcast : (((k : ℕ) + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
    have hratio : ((k : ℕ) + 1 : ℝ) / J ≤ 1 := by
      apply (div_le_iff₀ hJ0).2
      simpa using hkJ'
    have htwice : 2 * (((k : ℕ) + 1 : ℝ) / J) ≤ 2 :=
      by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 2)
    calc
      -1 + 2 * (((k : ℕ) + 1 : ℕ) : ℝ) / J =
          -1 + 2 * (((k : ℕ) + 1 : ℝ) / J) := by rw [hkcast]; ring
      _ ≤ -1 + 2 := by linarith
      _ = 1 := by norm_num

theorem sourceEqualCellEndpoint_lt_succ {J : ℕ} (hJ : 0 < J)
    (k : Fin J) :
    sourceEqualCellEndpoint J k < sourceEqualCellEndpoint J (k + 1) := by
  unfold sourceEqualCellEndpoint
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hk : (((k : ℕ) + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
  rw [hk]
  have hmul : (2 : ℝ) * (k : ℝ) < 2 * ((k : ℝ) + 1) := by nlinarith
  have hdiv := div_lt_div_of_pos_right hmul hJ0
  linarith [hdiv]

theorem monotone_sourceEqualCellEndpoint {J : ℕ} (hJ : 0 < J) :
    Monotone (sourceEqualCellEndpoint J) := by
  intro k l hkl
  unfold sourceEqualCellEndpoint
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have hmul : (2 : ℝ) * (k : ℝ) ≤ 2 * (l : ℝ) :=
    mul_le_mul_of_nonneg_left hkl' (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hmul hJ0.le
  linarith [hdiv]

theorem pairwise_disjoint_sourceEqualCell {J : ℕ} (hJ : 0 < J) :
    Pairwise (Disjoint on fun k : Fin J ↦ sourceEqualCell J k) := by
  intro k l hkl
  have hval : (k : ℕ) ≠ l := by
    intro h
    apply hkl
    exact Fin.ext h
  have hdis :=
    (monotone_sourceEqualCellEndpoint hJ).pairwise_disjoint_on_Ioc_succ hval
  change Disjoint
    (Ioc (sourceEqualCellEndpoint J (k : ℕ))
      (sourceEqualCellEndpoint J ((k : ℕ) + 1)))
    (Ioc (sourceEqualCellEndpoint J (l : ℕ))
      (sourceEqualCellEndpoint J ((l : ℕ) + 1)))
  exact hdis

theorem iUnion_sourceEqualCell {J : ℕ} (hJ : 0 < J) :
    (⋃ k : Fin J, sourceEqualCell J k) = Ioc (-1 : ℝ) 1 := by
  have hpartition :=
    (monotone_sourceEqualCellEndpoint hJ).biUnion_Ico_Ioc_map_succ 0 J
  rw [sourceEqualCellEndpoint_zero, sourceEqualCellEndpoint_eq_one hJ] at hpartition
  rw [← hpartition]
  ext x
  constructor
  · intro hx
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, ⟨Nat.zero_le k, k.isLt⟩, by simpa [sourceEqualCell] using hk⟩
  · intro hx
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨k, hkRange, hk⟩ := hx
    exact ⟨⟨k, hkRange.2⟩, by simpa [sourceEqualCell] using hk⟩

theorem normalizedIntervalMeasure_restrict_sourceIoc :
    normalizedIntervalMeasure.restrict (Ioc (-1 : ℝ) 1) =
      normalizedIntervalMeasure := by
  unfold normalizedIntervalMeasure
  rw [Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Icc_self,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- The normalized-`L²` indicator of one equal source cell. -/
def sourceEqualCellIndicator (J : ℕ) (k : Fin J) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  indicatorConstLp (μ := normalizedIntervalMeasure)
    (s := sourceEqualCell J k) 2 measurableSet_Ioc (measure_ne_top _ _) 1

/-- The concrete piecewise-constant source subspace on `J` equal cells. -/
def sourceEqualCellL2Subspace (J : ℕ) :
    Submodule ℝ (Lp ℝ 2 normalizedIntervalMeasure) :=
  Submodule.span ℝ (Set.range (sourceEqualCellIndicator J))

theorem sourceEqualCellIndicator_mem (J : ℕ) (k : Fin J) :
    sourceEqualCellIndicator J k ∈ sourceEqualCellL2Subspace J :=
  Submodule.subset_span ⟨k, rfl⟩

theorem finiteDimensional_sourceEqualCellL2Subspace (J : ℕ) :
    FiniteDimensional ℝ (sourceEqualCellL2Subspace J) :=
  FiniteDimensional.span_of_finite ℝ
    (Set.finite_range (sourceEqualCellIndicator J))

private instance sourceEqualCellL2Subspace_hasOrthogonalProjection (J : ℕ) :
    (sourceEqualCellL2Subspace J).HasOrthogonalProjection := by
  letI : FiniteDimensional ℝ (sourceEqualCellL2Subspace J) :=
    finiteDimensional_sourceEqualCellL2Subspace J
  letI : CompleteSpace (sourceEqualCellL2Subspace J) :=
    FiniteDimensional.complete ℝ (sourceEqualCellL2Subspace J)
  infer_instance

/-- The equal-cell space has dimension at most the number of cells; no
linear-independence calculation is required. -/
theorem finrank_sourceEqualCellL2Subspace_le (J : ℕ) :
    Module.finrank ℝ (sourceEqualCellL2Subspace J) ≤ J := by
  change (Set.range (sourceEqualCellIndicator J)).finrank ℝ ≤ J
  simpa using (finrank_range_le_card (sourceEqualCellIndicator J))

/-- The explicit cell-average approximant to a scalar source function. -/
def sourceEqualCellAverageL2Candidate (J : ℕ) (f : ℝ → ℝ) :
    Lp ℝ 2 normalizedIntervalMeasure :=
  ∑ k : Fin J,
    sourceCellAverage (sourceEqualCellEndpoint J k)
        (sourceEqualCellEndpoint J (k + 1)) f •
      sourceEqualCellIndicator J k

/-- Pointwise representative of the explicit equal-cell candidate. -/
def sourceEqualCellAverageCandidate (J : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin J,
    (sourceEqualCell J k).indicator
      (fun _ ↦ sourceCellAverage (sourceEqualCellEndpoint J k)
        (sourceEqualCellEndpoint J (k + 1)) f) x

theorem sourceEqualCellAverageL2Candidate_coeFn_ae (J : ℕ) (f : ℝ → ℝ) :
    sourceEqualCellAverageL2Candidate J f =ᵐ[normalizedIntervalMeasure]
      sourceEqualCellAverageCandidate J f := by
  unfold sourceEqualCellAverageL2Candidate sourceEqualCellAverageCandidate
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  have hterms : ∀ᵐ x ∂normalizedIntervalMeasure, ∀ k : Fin J,
      (sourceCellAverage (sourceEqualCellEndpoint J k)
          (sourceEqualCellEndpoint J (k + 1)) f •
        sourceEqualCellIndicator J k) x =
      (sourceEqualCell J k).indicator
        (fun _ ↦ sourceCellAverage (sourceEqualCellEndpoint J k)
          (sourceEqualCellEndpoint J (k + 1)) f) x := by
    rw [ae_all_iff]
    intro k
    refine (Lp.coeFn_smul
      (sourceCellAverage (sourceEqualCellEndpoint J k)
        (sourceEqualCellEndpoint J (k + 1)) f)
      (sourceEqualCellIndicator J k)).trans ?_
    filter_upwards [indicatorConstLp_coeFn
      (μ := normalizedIntervalMeasure) (s := sourceEqualCell J k)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _)
      (p := 2) (c := (1 : ℝ))] with x hx
    have hx' : sourceEqualCellIndicator J k x =
        (sourceEqualCell J k).indicator (fun _ ↦ (1 : ℝ)) x := by
      simpa [sourceEqualCellIndicator] using hx
    change sourceCellAverage (sourceEqualCellEndpoint J k)
      (sourceEqualCellEndpoint J (k + 1)) f * sourceEqualCellIndicator J k x = _
    rw [hx']
    by_cases hxc : x ∈ sourceEqualCell J k
    · simp [hxc, smul_eq_mul]
    · simp [hxc, smul_eq_mul]
  filter_upwards [hterms] with x hx
  exact Finset.sum_congr rfl fun k _ ↦ hx k

/-- On its own cell, the pointwise candidate is the corresponding cell
average. -/
theorem sourceEqualCellAverageCandidate_eq_on_cell {J : ℕ} (hJ : 0 < J)
    (f : ℝ → ℝ) (k : Fin J) {x : ℝ} (hx : x ∈ sourceEqualCell J k) :
    sourceEqualCellAverageCandidate J f x =
      sourceCellAverage (sourceEqualCellEndpoint J k)
        (sourceEqualCellEndpoint J (k + 1)) f := by
  unfold sourceEqualCellAverageCandidate
  rw [Finset.sum_eq_single k]
  · simp [hx]
  · intro l _ hlk
    have hdis : Disjoint (sourceEqualCell J l) (sourceEqualCell J k) :=
      pairwise_disjoint_sourceEqualCell hJ hlk
    have hxl : x ∉ sourceEqualCell J l := by
      intro hxl
      exact Set.disjoint_left.1 hdis hxl hx
    simp [hxl]
  · simp

/-- The squared normalized-`L²` error of the explicit candidate is exactly
the sum of the closed-cell residual energies.  The proof uses the disjoint
`Ioc` partition; changing each `Ioc` back to `Icc` costs only null
endpoints. -/
theorem norm_sub_sourceEqualCellAverageL2Candidate_sq_eq_sum
    {J : ℕ} (hJ : 0 < J) (f : ℝ → ℝ)
    (hf : MemLp f 2 normalizedIntervalMeasure) :
    ‖hf.toLp f - sourceEqualCellAverageL2Candidate J f‖ ^ 2 =
      ∑ k : Fin J,
        ∫ x, (f x - sourceCellAverage (sourceEqualCellEndpoint J k)
          (sourceEqualCellEndpoint J (k + 1)) f) ^ 2
          ∂sourceCellMeasure (sourceEqualCellEndpoint J k)
            (sourceEqualCellEndpoint J (k + 1)) := by
  let g : ℝ → ℝ := fun x ↦ f x - sourceEqualCellAverageCandidate J f x
  have hcoe :
      (↑(hf.toLp f - sourceEqualCellAverageL2Candidate J f) : ℝ → ℝ)
        =ᵐ[normalizedIntervalMeasure] g := by
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [hf.coeFn_toLp,
      sourceEqualCellAverageL2Candidate_coeFn_ae J f] with x hfx hcx
    simp only [Pi.sub_apply, g, hfx, hcx]
  have hg : MemLp g 2 normalizedIntervalMeasure :=
    (Lp.memLp (hf.toLp f - sourceEqualCellAverageL2Candidate J f)).ae_eq hcoe
  have hnorm :
      ‖hf.toLp f - sourceEqualCellAverageL2Candidate J f‖ ^ 2 =
        ∫ x, g x ^ 2 ∂normalizedIntervalMeasure := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hcoe] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hsplit := integral_iUnion_fintype
    (μ := normalizedIntervalMeasure) (f := fun x ↦ g x ^ 2)
    (fun k : Fin J ↦ (measurableSet_Ioc : MeasurableSet (sourceEqualCell J k)))
    (pairwise_disjoint_sourceEqualCell hJ)
    (fun _ ↦ hg.integrable_sq.integrableOn)
  change (∫ x in (⋃ k : Fin J, sourceEqualCell J k), g x ^ 2
      ∂normalizedIntervalMeasure) = _ at hsplit
  rw [iUnion_sourceEqualCell hJ] at hsplit
  have hglobal :
      (∫ x, g x ^ 2 ∂normalizedIntervalMeasure) =
        ∫ x in Ioc (-1 : ℝ) 1, g x ^ 2 ∂normalizedIntervalMeasure := by
    change (∫ x, g x ^ 2 ∂normalizedIntervalMeasure) =
      ∫ x, g x ^ 2
        ∂normalizedIntervalMeasure.restrict (Ioc (-1 : ℝ) 1)
    rw [normalizedIntervalMeasure_restrict_sourceIoc]
  haveI : NullSingletonClass normalizedIntervalMeasure := by
    refine ⟨fun x ↦ ?_⟩
    rw [normalizedIntervalMeasure, Measure.smul_apply]
    simp
  rw [hglobal, hsplit]
  apply Finset.sum_congr rfl
  intro k _
  calc
    (∫ x, g x ^ 2
        ∂normalizedIntervalMeasure.restrict (sourceEqualCell J k)) =
        ∫ x, (f x - sourceCellAverage (sourceEqualCellEndpoint J k)
          (sourceEqualCellEndpoint J (k + 1)) f) ^ 2
          ∂normalizedIntervalMeasure.restrict (sourceEqualCell J k) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      dsimp [g]
      rw [sourceEqualCellAverageCandidate_eq_on_cell hJ f k hx]
    _ = ∫ x, (f x - sourceCellAverage (sourceEqualCellEndpoint J k)
          (sourceEqualCellEndpoint J (k + 1)) f) ^ 2
          ∂sourceCellMeasure (sourceEqualCellEndpoint J k)
            (sourceEqualCellEndpoint J (k + 1)) := by
      unfold sourceEqualCell sourceCellMeasure
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem sourceEqualCellAverageL2Candidate_mem (J : ℕ) (f : ℝ → ℝ) :
    sourceEqualCellAverageL2Candidate J f ∈ sourceEqualCellL2Subspace J := by
  unfold sourceEqualCellAverageL2Candidate
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (sourceEqualCellIndicator_mem J k)

/-- Orthogonal projection is no worse than the explicit equal-cell-average
candidate. -/
theorem norm_sub_sourceEqualCell_starProjection_le (J : ℕ)
    (F : Lp ℝ 2 normalizedIntervalMeasure) (f : ℝ → ℝ) :
    ‖F - (sourceEqualCellL2Subspace J).starProjection F‖ ≤
      ‖F - sourceEqualCellAverageL2Candidate J f‖ := by
  haveI : FiniteDimensional ℝ (sourceEqualCellL2Subspace J) :=
    finiteDimensional_sourceEqualCellL2Subspace J
  haveI : CompleteSpace (sourceEqualCellL2Subspace J) :=
    FiniteDimensional.complete ℝ (sourceEqualCellL2Subspace J)
  exact norm_sub_starProjection_le (sourceEqualCellL2Subspace J) F
    ⟨sourceEqualCellAverageL2Candidate J f,
      sourceEqualCellAverageL2Candidate_mem J f⟩

/-- Summing the already-proved sharp source-cell Poincare estimates over an
equal subdivision. -/
theorem sum_sourceEqualCellProjectionResidual_le_of_pairwiseEnergy
    {J : ℕ} (hJ : 0 < J) (f derivative : ℝ → ℝ)
    (hfderiv : ∀ t, HasDerivAt f (derivative t) t)
    (hderivative : Continuous derivative) :
    (∑ k : Fin J,
      ∫ x, (f x - sourceCellAverage (sourceEqualCellEndpoint J k)
        (sourceEqualCellEndpoint J (k + 1)) f) ^ 2
        ∂sourceCellMeasure (sourceEqualCellEndpoint J k)
          (sourceEqualCellEndpoint J (k + 1))) ≤
      ∑ k : Fin J,
        (sourceEqualCellEndpoint J (k + 1) -
            sourceEqualCellEndpoint J k) ^ 2 / 6 *
          ∫ x, derivative x ^ 2
            ∂sourceCellMeasure (sourceEqualCellEndpoint J k)
              (sourceEqualCellEndpoint J (k + 1)) := by
  apply Finset.sum_le_sum
  intro k _
  exact sourceCellProjectionResidual_le_of_pairwiseEnergy
    (sourceEqualCellEndpoint J k)
    (sourceEqualCellEndpoint J (k + 1))
    (sourceEqualCellEndpoint_mem_sourceIcc hJ k).1
    (sourceEqualCellEndpoint_lt_succ hJ k)
    (sourceEqualCellEndpoint_succ_mem_sourceIcc hJ k).2
    f derivative hfderiv hderivative

/-- Final global equal-cell projection estimate.  Best approximation reduces
the orthogonal-projection residual to the explicit cell-average candidate;
the disjoint partition identity and the sharp local Poincare bound finish the
estimate. -/
theorem sourceEqualCell_starProjection_residual_sq_le
    {J : ℕ} (hJ : 0 < J) (f derivative : ℝ → ℝ)
    (hf : MemLp f 2 normalizedIntervalMeasure)
    (hfderiv : ∀ t, HasDerivAt f (derivative t) t)
    (hderivative : Continuous derivative) :
    ‖hf.toLp f - (sourceEqualCellL2Subspace J).starProjection (hf.toLp f)‖ ^ 2 ≤
      ∑ k : Fin J,
        (sourceEqualCellEndpoint J (k + 1) -
            sourceEqualCellEndpoint J k) ^ 2 / 6 *
          ∫ x, derivative x ^ 2
            ∂sourceCellMeasure (sourceEqualCellEndpoint J k)
              (sourceEqualCellEndpoint J (k + 1)) := by
  have hbest := norm_sub_sourceEqualCell_starProjection_le J (hf.toLp f) f
  have hsquare :
      ‖hf.toLp f - (sourceEqualCellL2Subspace J).starProjection (hf.toLp f)‖ ^ 2 ≤
        ‖hf.toLp f - sourceEqualCellAverageL2Candidate J f‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hbest
  rw [norm_sub_sourceEqualCellAverageL2Candidate_sq_eq_sum hJ f hf] at hsquare
  exact hsquare.trans
    (sum_sourceEqualCellProjectionResidual_le_of_pairwiseEnergy
      hJ f derivative hfderiv hderivative)

end

end MMNNTrain
