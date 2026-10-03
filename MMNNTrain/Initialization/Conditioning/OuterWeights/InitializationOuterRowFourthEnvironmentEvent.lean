import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterRowAllUnitFourthManuscriptThreshold
import MMNNTrain.Model.Network.InitialFeatureEnvironmentMeasurability

/-!
# Outer-row fourth-moment environment event

This is the non-amplitude event carrying row-energy and all-direction fourth
moments.  The existing row-energy union bound at level one is retained
literally; a sharper chi-square row tail is needed for inverse-log failure.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The row-norm and manuscript fourth-moment caps, expressed entirely in the
non-amplitude initialization environment. -/
def outerRowFourthEnvironmentGoodEvent (n r : ℕ) :
    Set (NonAmplitudeEnvironment n r) :=
  {e | (∀ k : Fin n,
      (∑ i : Fin r, initialOuterWeightFromEnvironment e k i ^ 2) ≤ 1) ∧
    (∀ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 →
      (∑ k : Fin n,
        (∑ i : Fin r, u i * initialOuterWeightFromEnvironment e k i) ^ 4) ≤
        2 * (n : ℝ) / (r : ℝ) ^ 2)}

/-- The identical conditions in raw initialization coordinates. -/
def initializationOuterRowFourthConcreteGoodEvent (n r : ℕ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | (∀ k : Fin n,
      (∑ i : Fin r, z (.outerWeight k i : InitializationCoordinate n r) ^ 2) ≤ 1) ∧
    (∀ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 →
      (∑ k : Fin n,
        (∑ i : Fin r, u i * z (.outerWeight k i : InitializationCoordinate n r)) ^ 4) ≤
        2 * (n : ℝ) / (r : ℝ) ^ 2)}

private theorem continuous_outerWeight_environment_coordinate
    {n r : ℕ} (k : Fin n) (i : Fin r) :
    Continuous (fun e : NonAmplitudeEnvironment n r =>
      initialOuterWeightFromEnvironment e k i) := by
  exact continuous_apply _

private theorem continuous_outerRow_environment_energy
    {n r : ℕ} (k : Fin n) :
    Continuous (fun e : NonAmplitudeEnvironment n r =>
      ∑ i : Fin r, initialOuterWeightFromEnvironment e k i ^ 2) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_outerWeight_environment_coordinate k i).pow 2

private theorem continuous_outerRow_environment_fourth
    {n r : ℕ} (u : EuclideanSpace ℝ (Fin r)) :
    Continuous (fun e : NonAmplitudeEnvironment n r =>
      ∑ k : Fin n,
        (∑ i : Fin r, u i * initialOuterWeightFromEnvironment e k i) ^ 4) := by
  apply continuous_finsetSum
  intro k _
  apply Continuous.pow
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (continuous_outerWeight_environment_coordinate k i)

/-- The good environment event is closed, hence measurable, despite the
universal quantifier over all Euclidean unit directions. -/
theorem isClosed_outerRowFourthEnvironmentGoodEvent (n r : ℕ) :
    IsClosed (outerRowFourthEnvironmentGoodEvent n r) := by
  have hrow : IsClosed {e : NonAmplitudeEnvironment n r |
      ∀ k : Fin n,
        (∑ i : Fin r, initialOuterWeightFromEnvironment e k i ^ 2) ≤ 1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun k =>
      isClosed_le (continuous_outerRow_environment_energy k) continuous_const
  have hfourth : IsClosed {e : NonAmplitudeEnvironment n r |
      ∀ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 →
        (∑ k : Fin n,
          (∑ i : Fin r, u i * initialOuterWeightFromEnvironment e k i) ^ 4) ≤
          2 * (n : ℝ) / (r : ℝ) ^ 2} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    by_cases hu : ‖u‖ = 1
    · simpa only [hu, true_implies] using
        (isClosed_le (continuous_outerRow_environment_fourth u) continuous_const)
    · simpa [hu] using
        (isClosed_univ : IsClosed (Set.univ : Set (NonAmplitudeEnvironment n r)))
  change IsClosed ({e : NonAmplitudeEnvironment n r |
      ∀ k : Fin n,
        (∑ i : Fin r, initialOuterWeightFromEnvironment e k i ^ 2) ≤ 1} ∩
      {e : NonAmplitudeEnvironment n r |
        ∀ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 →
          (∑ k : Fin n,
            (∑ i : Fin r, u i * initialOuterWeightFromEnvironment e k i) ^ 4) ≤
            2 * (n : ℝ) / (r : ℝ) ^ 2})
  exact hrow.inter hfourth

theorem measurableSet_outerRowFourthEnvironmentGoodEvent (n r : ℕ) :
    MeasurableSet (outerRowFourthEnvironmentGoodEvent n r) :=
  (isClosed_outerRowFourthEnvironmentGoodEvent n r).measurableSet

/-- Pullback is exactly the raw-coordinate event, with no probabilistic
qualification or almost-everywhere exception. -/
theorem outerRowFourthEnvironmentGoodEvent_preimage_eq (n r : ℕ) :
    (nonAmplitudeEnvironmentTuple n r) ⁻¹'
      outerRowFourthEnvironmentGoodEvent n r =
      initializationOuterRowFourthConcreteGoodEvent n r := by
  ext z
  rfl

/-- At every width, the concrete bad event is covered by the level-one row
energy tail and the manuscript all-unit fourth bad event. -/
theorem initializationOuterRowFourthConcreteGoodEvent_compl_subset (n r : ℕ) :
    (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ ⊆
      allOuterWeightRowEnergyTailEvent n r 1 ∪
        initializationOuterRowAllUnitFourthManuscriptBadEvent n r := by
  intro z hz
  by_cases hrow : ∀ k : Fin n,
      (∑ i : Fin r, z (.outerWeight k i : InitializationCoordinate n r) ^ 2) ≤ 1
  · have hfourth : ¬ ∀ u : EuclideanSpace ℝ (Fin r), ‖u‖ = 1 →
        (∑ k : Fin n,
          (∑ i : Fin r, u i * z (.outerWeight k i : InitializationCoordinate n r)) ^ 4) ≤
          2 * (n : ℝ) / (r : ℝ) ^ 2 := by
      intro h
      exact hz ⟨hrow, h⟩
    push_neg at hfourth
    rcases hfourth with ⟨u, hu, hbad⟩
    exact Or.inr ⟨u, hu, hbad⟩
  · push_neg at hrow
    rcases hrow with ⟨k, hk⟩
    exact Or.inl (Set.mem_iUnion.mpr ⟨k, hk.le⟩)

/-- The exact available finite-width failure ledger.  The first charge is
not inverse-logarithmic at threshold one, so it must not be hidden. -/
theorem initializationOuterRowFourthConcreteGoodEvent_failure_measureReal_le
    (n r : ℕ) (hr : r ≠ 0) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ ≤
      2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 / 2 : ℝ)) +
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
          (initializationOuterRowAllUnitFourthManuscriptBadEvent n r) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  calc
    μ.real (initializationOuterRowFourthConcreteGoodEvent n r)ᶜ ≤
        μ.real (allOuterWeightRowEnergyTailEvent n r 1 ∪
          initializationOuterRowAllUnitFourthManuscriptBadEvent n r) :=
      measureReal_mono (initializationOuterRowFourthConcreteGoodEvent_compl_subset n r)
        (measure_ne_top _ _)
    _ ≤ μ.real (allOuterWeightRowEnergyTailEvent n r 1) +
        μ.real (initializationOuterRowAllUnitFourthManuscriptBadEvent n r) :=
      measureReal_union_le _ _
    _ ≤ _ := by
      have htail :=
        initialization_allOuterWeight_row_energy_tail_measureReal_le_two_mul_n_mul_r_mul_exp
          n r hr (show 0 ≤ (1 : ℝ) by norm_num)
      simpa only [μ, show -(3 * (1 : ℝ) / 2) = -(3 / 2 : ℝ) by ring] using
        add_le_add htail
          (le_refl ((initializationProbabilitySpace n r :
            Measure (InitializationCoordinate n r → ℝ)).real
              (initializationOuterRowAllUnitFourthManuscriptBadEvent n r)))

/-- The row-energy and all-direction fourth-moment consequences shared by
the regularity-ball and entry-amplitude paper results. -/
theorem initializationOuterRowFourthConcreteGoodEvent_bounds
    {n r : ℕ} (sample : InitializationCoordinate n r → ℝ)
    (hgood : sample ∈ initializationOuterRowFourthConcreteGoodEvent n r) :
    (∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2) ≤
        (n : ℝ) * ∑ i, u i ^ 2) ∧
    (∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 4) ≤
        (2 * (n : ℝ) / (r : ℝ) ^ 2) * (∑ i, u i ^ 2) ^ 2) := by
  constructor
  · intro u
    have hrow (k : Fin n) :
        (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 2 ≤
          ∑ i, u i ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
        u (fun i ↦ (decodeInitialization sample).1.outerWeight k i)
      have henergy := hgood.1 k
      have hu : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      calc
        _ ≤ (∑ i, u i ^ 2) *
            (∑ i, (decodeInitialization sample).1.outerWeight k i ^ 2) := hcs
        _ ≤ (∑ i, u i ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left henergy hu
        _ = ∑ i, u i ^ 2 := by ring
    calc
      _ ≤ ∑ _k : Fin n, ∑ i, u i ^ 2 := Finset.sum_le_sum fun k _ ↦ hrow k
      _ = (n : ℝ) * ∑ i, u i ^ 2 := by simp
  · intro u
    let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 u
    have hnormSq : ‖x‖ ^ 2 = ∑ i, u i ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    by_cases hzero : ‖x‖ = 0
    · have hx : x = 0 := norm_eq_zero.mp hzero
      have hu : ∀ i, u i = 0 := by
        intro i
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v i) hx
        simpa [x] using hi
      simp [hu]
    · let v : EuclideanSpace ℝ (Fin r) := ‖x‖⁻¹ • x
      have hv : ‖v‖ = 1 := by
        simp [v, norm_smul, inv_mul_cancel₀ hzero]
      have hxrep : x = ‖x‖ • v := by
        simp [v, smul_smul, mul_inv_cancel₀ hzero]
      have hcoord (i : Fin r) : u i = ‖x‖ * v i := by
        have hi := congrArg (fun z : EuclideanSpace ℝ (Fin r) ↦ z i) hxrep
        simpa [x] using hi
      have hdot (k : Fin n) :
          (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) =
            ‖x‖ * (∑ i, v i * (decodeInitialization sample).1.outerWeight k i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hcoord i]
        ring
      have hscaled :
          (∑ k, (∑ i, u i * (decodeInitialization sample).1.outerWeight k i) ^ 4) =
            ‖x‖ ^ 4 *
              (∑ k, (∑ i, v i * (decodeInitialization sample).1.outerWeight k i) ^ 4) := by
        simp_rw [hdot]
        simp only [mul_pow, ← Finset.mul_sum]
      have hunit := hgood.2 v hv
      calc
        _ = ‖x‖ ^ 4 *
            (∑ k, (∑ i, v i * (decodeInitialization sample).1.outerWeight k i) ^ 4) := hscaled
        _ ≤ ‖x‖ ^ 4 * (2 * (n : ℝ) / (r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hunit (by positivity)
        _ = (2 * (n : ℝ) / (r : ℝ) ^ 2) * (∑ i, u i ^ 2) ^ 2 := by
          rw [← hnormSq]
          ring

#print axioms initializationOuterRowFourthConcreteGoodEvent_bounds

end

end MMNNTrain
