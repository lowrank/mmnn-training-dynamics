import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowFourthL4NetInterpolation
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowTruncatedFourthFiniteNetTail
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowUniformTruncationEvent

/-!
# A direction-uniform fourth-moment tail for initialized outer rows

On the single row-energy good event, truncation is inactive for every unit
direction.  A fixed finite grid therefore controls the complete row-fourth
form; linear ℓ⁴ interpolation extends this to all Euclidean unit directions.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The Gaussian fourth-moment baseline plus the finite-net tolerance. -/
private def outerRowFourthNetLevel (n r : ℕ) (ε : ℝ) : ℝ :=
  (n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε

/-- The corresponding nonnegative fourth root. -/
private def outerRowFourthNetRoot (n r : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (outerRowFourthNetLevel n r ε))

/-- Failure of the all-unit-direction row-fourth bound after ℓ⁴
interpolation from the explicit sphere grid. -/
def initializationOuterRowAllUnitFourthBadEvent (n r : ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∃ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 ∧
    ((8 / 7 : ℝ) * outerRowFourthNetRoot n r ε) ^ 4 <
      ∑ k : Fin n,
        (∑ i : Fin r, u i * z (.outerWeight k i : InitializationCoordinate n r)) ^ 4}

/-- The all-direction failure is covered by one row-energy failure or one
finite-grid truncated-fourth failure. -/
theorem initializationOuterRowAllUnitFourthBadEvent_subset_union
    (n r : ℕ) (hr : 16 ≤ r) (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    initializationOuterRowAllUnitFourthBadEvent n r ε ⊆
      allOuterWeightRowEnergyTailEvent n r (T ^ 2) ∪
        initializationOuterRowTruncatedFourthFiniteNetBadEvent n r T ε := by
  intro z hz
  by_contra hnot
  have henergy : z ∉ allOuterWeightRowEnergyTailEvent n r (T ^ 2) := by
    intro h
    exact hnot (Set.mem_union_left _ h)
  have hnet : z ∉ initializationOuterRowTruncatedFourthFiniteNetBadEvent n r T ε := by
    intro h
    exact hnot (Set.mem_union_right _ h)
  let W : Fin n → Fin r → ℝ :=
    fun k i ↦ z (.outerWeight k i : InitializationCoordinate n r)
  let M := outerRowFourthNetLevel n r ε
  let B := outerRowFourthNetRoot n r ε
  have hM : 0 ≤ M := by
    dsimp [M, outerRowFourthNetLevel]
    positivity
  have hB : 0 ≤ B := by
    dsimp [B, outerRowFourthNetRoot]
    positivity
  have hBfourth : B ^ 4 = M := by
    calc
      B ^ 4 = (Real.sqrt (Real.sqrt M) ^ 2) ^ 2 := by
        dsimp [B, outerRowFourthNetRoot, M]
        ring
      _ = (Real.sqrt M) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg M)]
      _ = M := Real.sq_sqrt hM
  have hgrid (v : Fin r → ℝ) (hv : v ∈ finiteUnitSphereGridFunctions r) :
      (∑ k, (∑ i, v i * W k i) ^ 4) ≤ B ^ 4 := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    have htrunc : (∑ k : Fin n,
        outerRowTruncatedFourth T
          (initializationOuterWeightProjectedRowVector n r
            (finiteUnitSphereGridFunction r a) z k)) < M := by
      have hnotA : ¬ M ≤ ∑ k : Fin n,
          outerRowTruncatedFourth T
            (initializationOuterWeightProjectedRowVector n r
              (finiteUnitSphereGridFunction r a) z k) := by
        intro hbad
        apply hnet
        exact Set.mem_iUnion.mpr ⟨a, hbad⟩
      exact lt_of_not_ge hnotA
    have hfull :=
      initializationOuterRowProjection_sum_fourth_eq_truncated_of_not_mem_energyTail
        n r T hT henergy (finiteUnitSphereGridFunction r a)
        (finiteUnitSphereGridFunction_unit a)
    rw [hBfourth]
    have hident : (∑ k : Fin n,
        (∑ i, finiteUnitSphereGridFunction r a i * W k i) ^ 4) =
        ∑ k : Fin n,
          initializationOuterWeightProjectedRowVector n r
            (finiteUnitSphereGridFunction r a) z k ^ 4 := by
      simp [W, initializationOuterWeightProjectedRowVector,
        outerWeightRowLinearFunctional, initializationOuterWeightRowVector]
    rw [hident, hfull]
    exact htrunc.le
  rcases hz with ⟨u, hu, hbad⟩
  have huSq : ∑ i, u i ^ 2 = 1 := by
    have hnorm : ‖u‖ ^ 2 = ∑ i, u i ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [← hnorm, hu]
    norm_num
  have hfourthBound := outerRowFourth_le_of_finite_net_homogeneous
    hr W B hB hgrid (fun i ↦ u i)
  have hfourthBound' :
      (∑ k : Fin n,
        (∑ i : Fin r, u i * z (.outerWeight k i : InitializationCoordinate n r)) ^ 4) ≤
          ((8 / 7 : ℝ) * B) ^ 4 := by
    simpa only [W, huSq, one_pow, mul_one] using hfourthBound
  exact (not_lt_of_ge hfourthBound') hbad

/-- An unconditional probability bound for failure of the row-fourth
moment estimate in any Euclidean unit direction. -/
theorem initializationOuterRowAllUnitFourthBadEvent_measureReal_le
    (n r : ℕ) (hr : 16 ≤ r) (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterRowAllUnitFourthBadEvent n r ε) ≤
      (((8 * r + 1) ^ r : ℕ) : ℝ) *
        Real.exp (-ε ^ 2 /
          (2 * (n : ℝ) *
            (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ))) +
      2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * T ^ 2 / 2)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hsubset := initializationOuterRowAllUnitFourthBadEvent_subset_union
    n r hr T ε hT hε
  calc
    μ.real (initializationOuterRowAllUnitFourthBadEvent n r ε) ≤
        μ.real (allOuterWeightRowEnergyTailEvent n r (T ^ 2) ∪
          initializationOuterRowTruncatedFourthFiniteNetBadEvent n r T ε) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real (allOuterWeightRowEnergyTailEvent n r (T ^ 2)) +
        μ.real (initializationOuterRowTruncatedFourthFiniteNetBadEvent n r T ε) :=
      measureReal_union_le _ _
    _ ≤ _ := by
      have hrow := initializationOuterRowUniformTruncationEvent_measureReal_le
        n r (by omega) T hT
      have hgrid := initializationOuterRowTruncatedFourthFiniteNetBadEvent_measureReal_le
        n r (by omega) T ε hT hε
      linarith

#print axioms initializationOuterRowAllUnitFourthBadEvent_measureReal_le

end

end MMNNTrain
