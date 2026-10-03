import MMNNTrain.Initialization.EntryKick.Output.InitializationFirstKickHiddenMovement
import MMNNTrain.Model.Operators.OuterFeatureL2

/-!
The deterministic transfer from first-kick hidden-coordinate movement to
moving outer-feature movement.  This is an upper estimate on the literal
first population-gradient update; it does not provide a covariance lower
bound or any uniform-in-time stability statement.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Changing the trainable hidden curve changes an outer affine phase by the
outer-row weighted sum of the hidden-coordinate changes. -/
theorem abs_outerPhase_sub_le_sum_hiddenCoordinate_parameter_differences
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters₀ parameters₁ : TrainableParameters n r) (k : Fin n) (x : ℝ) :
    |outerPhase fixed parameters₁ k x - outerPhase fixed parameters₀ k x| ≤
      ∑ i, |fixed.outerWeight k i| *
        |hiddenCoordinate fixed parameters₁ i x -
          hiddenCoordinate fixed parameters₀ i x| := by
  have hsub :
      outerPhase fixed parameters₁ k x - outerPhase fixed parameters₀ k x =
        ∑ i, fixed.outerWeight k i *
          (hiddenCoordinate fixed parameters₁ i x -
            hiddenCoordinate fixed parameters₀ i x) := by
    unfold outerPhase hiddenCurve
    calc
      fixed.outerBias k + ∑ i, fixed.outerWeight k i *
          hiddenCoordinate fixed parameters₁ i x -
          (fixed.outerBias k + ∑ i, fixed.outerWeight k i *
            hiddenCoordinate fixed parameters₀ i x) =
          (∑ i, fixed.outerWeight k i * hiddenCoordinate fixed parameters₁ i x) -
            ∑ i, fixed.outerWeight k i * hiddenCoordinate fixed parameters₀ i x := by
              ring
      _ = ∑ i, (fixed.outerWeight k i * hiddenCoordinate fixed parameters₁ i x -
          fixed.outerWeight k i * hiddenCoordinate fixed parameters₀ i x) := by
            rw [Finset.sum_sub_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  calc
    |outerPhase fixed parameters₁ k x - outerPhase fixed parameters₀ k x| =
        |∑ i, fixed.outerWeight k i *
          (hiddenCoordinate fixed parameters₁ i x -
            hiddenCoordinate fixed parameters₀ i x)| := by rw [hsub]
    _ ≤ ∑ i, |fixed.outerWeight k i *
          (hiddenCoordinate fixed parameters₁ i x -
            hiddenCoordinate fixed parameters₀ i x)| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = _ := by simp only [abs_mul]

/-- The outer sine is one-Lipschitz also when the hidden parameters, rather
than the source point, are varied. -/
theorem abs_outerFeature_sub_le_sum_hiddenCoordinate_parameter_differences
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters₀ parameters₁ : TrainableParameters n r) (k : Fin n) (x : ℝ) :
    |outerFeature fixed parameters₁ k x - outerFeature fixed parameters₀ k x| ≤
      ∑ i, |fixed.outerWeight k i| *
        |hiddenCoordinate fixed parameters₁ i x -
          hiddenCoordinate fixed parameters₀ i x| := by
  calc
    |outerFeature fixed parameters₁ k x - outerFeature fixed parameters₀ k x| ≤
        |outerPhase fixed parameters₁ k x - outerPhase fixed parameters₀ k x| := by
          unfold outerFeature
          exact Real.abs_sin_sub_sin_le _ _
    _ ≤ _ := abs_outerPhase_sub_le_sum_hiddenCoordinate_parameter_differences
      fixed parameters₀ parameters₁ k x

/-- A uniform hidden-coordinate displacement transfers to normalized source
`L²` outer-feature displacement with the exact `ell¹` outer-row factor. -/
theorem norm_sub_outerFeatureL2_le_of_uniform_hiddenCoordinate_parameter_difference
    {n r : ℕ} (fixed : FixedParameters n r)
    (parameters₀ parameters₁ : TrainableParameters n r) (k : Fin n) (E : ℝ)
    (hE : 0 ≤ E)
    (hhidden : ∀ i x,
      |hiddenCoordinate fixed parameters₁ i x - hiddenCoordinate fixed parameters₀ i x| ≤ E) :
    ‖outerFeatureL2 fixed parameters₁ k - outerFeatureL2 fixed parameters₀ k‖ ≤
      (∑ i, |fixed.outerWeight k i|) * E := by
  let _ : IsFiniteMeasure normalizedIntervalMeasure :=
    ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩
  have hpoint (x : ℝ) :
      |outerFeature fixed parameters₁ k x - outerFeature fixed parameters₀ k x| ≤
        (∑ i, |fixed.outerWeight k i|) * E := by
    calc
      |outerFeature fixed parameters₁ k x - outerFeature fixed parameters₀ k x| ≤
          ∑ i, |fixed.outerWeight k i| *
            |hiddenCoordinate fixed parameters₁ i x -
              hiddenCoordinate fixed parameters₀ i x| :=
        abs_outerFeature_sub_le_sum_hiddenCoordinate_parameter_differences
          fixed parameters₀ parameters₁ k x
      _ ≤ ∑ i, |fixed.outerWeight k i| * E := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hhidden i x) (abs_nonneg _)
      _ = (∑ i, |fixed.outerWeight k i|) * E := by
        rw [Finset.sum_mul]
  change ‖(outerFeature_memLpTwo fixed parameters₁ k).toLp
      (outerFeature fixed parameters₁ k) -
      (outerFeature_memLpTwo fixed parameters₀ k).toLp
        (outerFeature fixed parameters₀ k)‖ ≤ _
  rw [← MemLp.toLp_sub]
  refine (Lp.norm_le_of_ae_bound
    (f := ((outerFeature_memLpTwo fixed parameters₁ k).sub
      (outerFeature_memLpTwo fixed parameters₀ k)).toLp
        (outerFeature fixed parameters₁ k - outerFeature fixed parameters₀ k))
    (C := (∑ i : Fin r, |fixed.outerWeight k i|) * E)
    (mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (fixed.outerWeight k i)) hE) ?_).trans_eq ?_
  · filter_upwards [
      (outerFeature_memLpTwo fixed parameters₁ k).sub
        (outerFeature_memLpTwo fixed parameters₀ k) |>.coeFn_toLp] with x hx
    rw [hx]
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hpoint x
  · have hmass : measureUnivNNReal normalizedIntervalMeasure = 1 := by
      change (normalizedIntervalMeasure Set.univ).toNNReal = 1
      rw [normalizedIntervalMeasure_univ]
      norm_num
    simp [hmass]

/-- On full entry, the literal first population-gradient update moves each
outer feature in normalized `L²` by the displayed explicit scalar. -/
theorem fullEntryEvent_norm_sub_outerFeatureL2_populationGradientStep_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (eta : ℝ) (k : Fin n) :
    ‖outerFeatureL2 (decodeInitialization z).1 (decodeInitialization z).2 k -
      outerFeatureL2 (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) k‖ ≤
      (r : ℝ) * W *
        (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum)) := by
  let movement : ℝ :=
    2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
      (B + (n : ℝ) * A + target.coefficientSum)
  have hrow : ∀ i : Fin r,
      |(decodeInitialization z).1.outerWeight k i| ≤ W :=
    fullEntryEvent_decoded_outerWeight_bounds B A W H z hz k
  have hresidualEnvelope : 0 ≤ B + (n : ℝ) * A + target.coefficientSum := by
    exact add_nonneg (add_nonneg hB (mul_nonneg (by positivity) hA))
      target.coefficientSum_nonneg
  have hhiddenTangentEnvelope : 0 ≤ (n : ℝ) * A * W := by
    exact mul_nonneg (mul_nonneg (by positivity) hA) hW
  have hmovement : 0 ≤ movement := by
    dsimp only [movement]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num) (by positivity))
          (abs_nonneg _))
        hhiddenTangentEnvelope)
      hresidualEnvelope
  have hhidden (i : Fin r) (x : ℝ) :
      |hiddenCoordinate (decodeInitialization z).1
          (simultaneousStep (decodeInitialization z).2
            (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
            eta) i x -
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x| ≤ movement := by
    simpa only [movement] using
      fullEntryEvent_abs_hiddenCoordinate_populationGradientStep_sub_le
        B A W H hB hA hW z hz target hn eta x i
  have hfeature :=
    norm_sub_outerFeatureL2_le_of_uniform_hiddenCoordinate_parameter_difference
      (decodeInitialization z).1 (decodeInitialization z).2
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
        eta) k movement hmovement hhidden
  have houter : (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤ (r : ℝ) * W := by
    calc
      (∑ i, |(decodeInitialization z).1.outerWeight k i|) ≤ ∑ _i : Fin r, W := by
        apply Finset.sum_le_sum
        intro i _
        exact hrow i
      _ = (r : ℝ) * W := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [norm_sub_rev]
  calc
    ‖outerFeatureL2 (decodeInitialization z).1
        (simultaneousStep (decodeInitialization z).2
          (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
          eta) k -
      outerFeatureL2 (decodeInitialization z).1 (decodeInitialization z).2 k‖ ≤
        (∑ i, |(decodeInitialization z).1.outerWeight k i|) * movement := hfeature
    _ ≤ ((r : ℝ) * W) * movement :=
      mul_le_mul_of_nonneg_right houter hmovement
    _ = (r : ℝ) * W *
        (2 * (n : ℝ) * |eta| * ((n : ℝ) * A * W) *
          (B + (n : ℝ) * A + target.coefficientSum)) := by
      rfl

end

end MMNNTrain
