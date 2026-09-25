import MMNNTrain.InitializationOuterRowAllUnitFourthTail
import MMNNTrain.InitializationPostKickAmplitudeSplitMatrixFieldBridge

/-!
# Fourth-moment good event for the adaptive-amplitude matrix field

The probability theorem controls the complete fourth row form on Euclidean
unit directions. Homogeneity gives the exact all-direction hypothesis used by
the post-kick amplitude-split matrix cap, without conditioning on adaptive
amplitudes.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Explicit homogeneous row-fourth coefficient on the good event. -/
def initializationOuterRowFourthHomogeneousCap (n r : ℕ) (ε : ℝ) : ℝ :=
  ((8 / 7 : ℝ) *
    Real.sqrt (Real.sqrt
      ((n : ℝ) * (3 * (outerWeightVariance r : ℝ) ^ 2) + ε))) ^ 4

/-- The complement of the all-unit bad event is the fourth-moment good
event consumed by the adaptive-amplitude matrix cap. -/
def initializationOuterRowFourthGoodEvent (n r : ℕ) (ε : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  (initializationOuterRowAllUnitFourthBadEvent n r ε)ᶜ

/-- The bad complement of the fourth-moment good event inherits the explicit
finite-net plus row-truncation probability bound. -/
theorem initializationOuterRowFourthGoodEvent_compl_measureReal_le
    (n r : ℕ) (hr : 16 ≤ r) (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationOuterRowFourthGoodEvent n r ε)ᶜ ≤
      (((8 * r + 1) ^ r : ℕ) : ℝ) *
        Real.exp (-ε ^ 2 /
          (2 * (n : ℝ) *
            (boundedIntervalSubgaussianVariance 0 (T ^ 4) : ℝ))) +
      2 * (n : ℝ) * (r : ℝ) * Real.exp (-(3 * T ^ 2 / 2)) := by
  simpa only [initializationOuterRowFourthGoodEvent, compl_compl] using
    initializationOuterRowAllUnitFourthBadEvent_measureReal_le n r hr T ε hT hε

/-- A fourth-power bound on every Euclidean unit direction extends to all
directions with exactly the squared Euclidean energy factor. -/
private theorem rowFourth_le_homogeneous_of_unit_bound
    {n r : ℕ} (W : Fin n → Fin r → ℝ) (F : ℝ)
    (hunit : ∀ v : EuclideanSpace ℝ (Fin r), ‖v‖ = 1 →
      (∑ k, (∑ i, v i * W k i) ^ 4) ≤ F)
    (u : Fin r → ℝ) :
    (∑ k, (∑ i, u i * W k i) ^ 4) ≤ F * (∑ i, u i ^ 2) ^ 2 := by
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 u
  have hsq : ‖x‖ ^ 2 = ∑ i, u i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  by_cases hx : ‖x‖ = 0
  · have hzero : x = 0 := norm_eq_zero.mp hx
    have hu : ∀ i, u i = 0 := by
      intro i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v i) hzero
      simpa [x] using hi
    simp [hu]
  · let v : EuclideanSpace ℝ (Fin r) := ‖x‖⁻¹ • x
    have hv : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ hx]
    have hxrep : x = ‖x‖ • v := by
      simp [v, smul_smul, mul_inv_cancel₀ hx]
    have hcoord (i : Fin r) : u i = ‖x‖ * v i := by
      have hi := congrArg (fun y : EuclideanSpace ℝ (Fin r) ↦ y i) hxrep
      simpa [x] using hi
    have hscaled : (∑ k, (∑ i, u i * W k i) ^ 4) =
        ‖x‖ ^ 4 * (∑ k, (∑ i, v i * W k i) ^ 4) := by
      simp_rw [hcoord]
      simp only [mul_assoc, ← Finset.mul_sum, mul_pow, ← Finset.mul_sum]
    calc
      (∑ k, (∑ i, u i * W k i) ^ 4) =
          ‖x‖ ^ 4 * (∑ k, (∑ i, v i * W k i) ^ 4) := hscaled
      _ ≤ ‖x‖ ^ 4 * F :=
        mul_le_mul_of_nonneg_left (hunit v hv) (by positivity)
      _ = F * (∑ i, u i ^ 2) ^ 2 := by rw [← hsq]; ring

/-- The good event gives the exact homogeneous `hfourth` premise for the
literal initialized outer-weight matrix. -/
theorem initializationOuterRowFourthGoodEvent_hfourth
    {n r : ℕ} (ε : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationOuterRowFourthGoodEvent n r ε) :
    ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * (decodeInitialization z).1.outerWeight k i) ^ 4) ≤
        initializationOuterRowFourthHomogeneousCap n r ε *
          (∑ i, u i ^ 2) ^ 2 := by
  let W : Fin n → Fin r → ℝ := fun k i ↦ z (.outerWeight k i)
  let F := initializationOuterRowFourthHomogeneousCap n r ε
  have hunit (v : EuclideanSpace ℝ (Fin r)) (hv : ‖v‖ = 1) :
      (∑ k, (∑ i, v i * W k i) ^ 4) ≤ F := by
    have hnot : z ∉ initializationOuterRowAllUnitFourthBadEvent n r ε := hz
    by_contra hh
    apply hnot
    refine ⟨v, hv, ?_⟩
    exact lt_of_not_ge hh
  intro u
  have hbound := rowFourth_le_homogeneous_of_unit_bound W F hunit u
  simpa only [W, F, decodeInitialization_outerWeight] using hbound

/-- On the fourth-moment good event, the adaptive amplitude increment is
charged by the explicit scalar `F` in the post-kick matrix field cap. -/
theorem initializationOuterRowFourthGoodEvent_postKick_matrixFieldSegment_cap
    {n r : ℕ} (ε : ℝ) (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ initializationOuterRowFourthGoodEvent n r ε)
    (center parameters : TrainableParameters n r) (A₀ : Fin n → ℝ)
    (M₀ MΔ : ℝ) (hMΔ : 0 ≤ MΔ)
    (hinitialized : ∀ y u : Fin r → ℝ,
      |postKickAnchoredMatrixFieldQuadratic
        (decodeInitialization z).1.outerWeight (decodeInitialization z).1.outerBias
          y u A₀| ≤ M₀ * ∑ i, u i ^ 2)
    (hamplitude : initializationOuterRowFourthHomogeneousCap n r ε *
      (∑ k, (center.outputAmplitude k - A₀ k) ^ 2) ≤ MΔ ^ 2) :
    ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ u : Fin r → ℝ,
        |rowQuadratic (decodeInitialization z).1.outerWeight
          (fun k ↦ center.outputAmplitude k *
            Real.sin ((decodeInitialization z).1.outerBias k +
              ∑ i, (decodeInitialization z).1.outerWeight k i *
                (hiddenCoordinate (decodeInitialization z).1 center i x + t *
                  (hiddenCoordinate (decodeInitialization z).1 parameters i x -
                    hiddenCoordinate (decodeInitialization z).1 center i x)))) u| ≤
          (M₀ + MΔ) * ∑ i, u i ^ 2 := by
  exact postKick_centerAmplitude_matrixFieldSegment_quadratic_le_of_split
    (decodeInitialization z).1 center parameters A₀
    (initializationOuterRowFourthHomogeneousCap n r ε) M₀ MΔ hMΔ
    hinitialized (initializationOuterRowFourthGoodEvent_hfourth ε z hz) hamplitude

#print axioms initializationOuterRowFourthGoodEvent_hfourth
#print axioms initializationOuterRowFourthGoodEvent_postKick_matrixFieldSegment_cap

end

end MMNNTrain
