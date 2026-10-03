import MMNNTrain.Model.Analysis.CompactifiedChartJetH3ToC1
import MMNNTrain.Initialization.Fields.ChordJets.InitializationFrozenHiddenTaylorChordJetActualL2Synthesis

/-!
# Sampled frozen normal response on the chord chart

Finite linear synthesis preserves the completed third-order coefficient
jet.  The rectangle embedding therefore applies pathwise to every sampled
outer-weight matrix, including the environment-selected normal projection.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A finite weighted combination of scalar chart jets. -/
def weightedChordJet {n : ℕ} (F : Fin n → Fin 10 → ℝ × ℝ → ℝ)
    (a : Fin n → ℝ) (j : Fin 10) (p : ℝ × ℝ) : ℝ :=
  ∑ k : Fin n, a k * F k j p

private theorem hasDerivAt_weightedChordJet_edge {n : ℕ}
    (f g : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (x : ℝ)
    (h : ∀ k, HasDerivAt (f k) (g k x) x) :
    HasDerivAt (fun u ↦ ∑ k : Fin n, a k * f k u)
      (∑ k : Fin n, a k * g k x) x := by
  convert HasDerivAt.fun_sum (u := Finset.univ)
    (fun k hk ↦ (h k).const_mul (a k)) using 1

/-- Finite deterministic synthesis preserves every derivative edge of the
complete scalar chord jet. -/
theorem weightedChordJet_jet3Mixed {n : ℕ}
    (F : Fin n → Fin 10 → ℝ × ℝ → ℝ)
    (hF : ∀ k, ChordCoefficientJet3Mixed (F k)) (a : Fin n → ℝ) :
    ChordCoefficientJet3Mixed (weightedChordJet F a) := by
  constructor
  · constructor
    · intro j
      exact continuous_finsetSum _ fun k hk ↦
        continuous_const.mul ((hF k).jet3.continuous j)
    · intro x y
      exact hasDerivAt_weightedChordJet_edge
        (fun k u ↦ F k 0 (u, y)) (fun k u ↦ F k 1 (u, y)) a x
        (fun k ↦ (hF k).jet3.zero_left x y)
    · intro x y
      exact hasDerivAt_weightedChordJet_edge
        (fun k u ↦ F k 0 (x, u)) (fun k u ↦ F k 2 (x, u)) a y
        (fun k ↦ (hF k).jet3.zero_right x y)
    · intro x y
      exact hasDerivAt_weightedChordJet_edge
        (fun k u ↦ F k 1 (u, y)) (fun k u ↦ F k 3 (u, y)) a x
        (fun k ↦ (hF k).jet3.one_left x y)
    · intro x y
      exact hasDerivAt_weightedChordJet_edge
        (fun k u ↦ F k 1 (x, u)) (fun k u ↦ F k 4 (x, u)) a y
        (fun k ↦ (hF k).jet3.one_right x y)
    · intro x y
      exact hasDerivAt_weightedChordJet_edge
        (fun k u ↦ F k 2 (x, u)) (fun k u ↦ F k 5 (x, u)) a y
        (fun k ↦ (hF k).jet3.two_right x y)
    · intro x y
      exact hasDerivAt_weightedChordJet_edge
        (fun k u ↦ F k 3 (u, y)) (fun k u ↦ F k 6 (u, y)) a x
        (fun k ↦ (hF k).jet3.three_left x y)
    · intro x y
      exact hasDerivAt_weightedChordJet_edge
        (fun k u ↦ F k 3 (x, u)) (fun k u ↦ F k 7 (x, u)) a y
        (fun k ↦ (hF k).jet3.three_right x y)
    · intro x y
      exact hasDerivAt_weightedChordJet_edge
        (fun k u ↦ F k 4 (x, u)) (fun k u ↦ F k 8 (x, u)) a y
        (fun k ↦ (hF k).jet3.four_right x y)
    · intro x y
      exact hasDerivAt_weightedChordJet_edge
        (fun k u ↦ F k 5 (x, u)) (fun k u ↦ F k 9 (x, u)) a y
        (fun k ↦ (hF k).jet3.five_right x y)
  · intro x y
    exact hasDerivAt_weightedChordJet_edge
      (fun k u ↦ F k 2 (u, y)) (fun k u ↦ F k 4 (u, y)) a x
      (fun k ↦ (hF k).two_left x y)

/-- The sampled frozen normal response, with the selected normal projection
applied rowwise to the independent flat outer-weight sample. -/
def frozenChordSampledNormalJet
    {n r M : ℕ} (fixed : FixedParameters n r)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n × Fin r))
    (i : Fin r) : Fin 10 → ℝ × ℝ → ℝ :=
  weightedChordJet
    (fun k ↦ frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k)
    (fun k ↦ outerWeightNormalFlatMap n r M e x k i)

/-- The actual projected sample inherits the complete smooth chart jet. -/
theorem frozenChordSampledNormalJet_jet3Mixed
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (i : Fin r) :
    ChordCoefficientJet3Mixed
      (frozenChordSampledNormalJet (M := M) fixed e A target x i) := by
  exact weightedChordJet_jet3Mixed _
    (fun k ↦ frozenHiddenTaylorChordCoefficientField_jet3Mixed
      fixed hn hfrequency e A target htarget k) _

/-- The sampled field, its left derivative, and its right derivative are
bounded by nine times the `H³` norm of the actual projected ten-component
chart jet. -/
theorem frozenChordSampledNormalJet_H3_to_C1
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (i : Fin r)
    {u v : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    ‖frozenChordSampledNormalJet (M := M) fixed e A target x i 0 (u, v)‖ ≤
        9 * chordCoefficientJet3MixedH3Norm
          (frozenChordSampledNormalJet (M := M) fixed e A target x i)
          (frozenChordSampledNormalJet_jet3Mixed (M := M)
            fixed hn hfrequency e A target htarget x i) ∧
    ‖frozenChordSampledNormalJet (M := M) fixed e A target x i 1 (u, v)‖ ≤
        9 * chordCoefficientJet3MixedH3Norm
          (frozenChordSampledNormalJet (M := M) fixed e A target x i)
          (frozenChordSampledNormalJet_jet3Mixed (M := M)
            fixed hn hfrequency e A target htarget x i) ∧
    ‖frozenChordSampledNormalJet (M := M) fixed e A target x i 2 (u, v)‖ ≤
        9 * chordCoefficientJet3MixedH3Norm
          (frozenChordSampledNormalJet (M := M) fixed e A target x i)
          (frozenChordSampledNormalJet_jet3Mixed (M := M)
            fixed hn hfrequency e A target htarget x i) := by
  exact chordCoefficientJet3Mixed_H3_to_C1 _
    (frozenChordSampledNormalJet_jet3Mixed (M := M)
      fixed hn hfrequency e A target htarget x i) hu hv

/-- The projection is literal: at each chart point and jet slot, the
sampled normal response is the output projection matrix applied to the
unprojected finite coefficient response. -/
theorem frozenChordSampledNormalJet_projection_apply
    {n r M : ℕ} (fixed : FixedParameters n r)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n × Fin r))
    (i : Fin r) (j : Fin 10) (p : ℝ × ℝ) :
    frozenChordSampledNormalJet (M := M) fixed e A target x i j p =
      ∑ h : Fin r,
        outerWeightMatrixEnvironmentHiddenTaylorNormalProjectionMatrix n r M e i h *
          (∑ k : Fin n, x (k, h) *
            frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k j p) := by
  simp only [frozenChordSampledNormalJet, weightedChordJet, outerWeightNormalFlatMap]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The deterministic synthesis has no affine intercept: it vanishes at the
zero source sample, before or after the normal projection. -/
theorem frozenChordSampledNormalJet_zero
    {n r M : ℕ} (fixed : FixedParameters n r)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (i : Fin r) (j : Fin 10) (p : ℝ × ℝ) :
    frozenChordSampledNormalJet (M := M) fixed e A target 0 i j p = 0 := by
  simp [frozenChordSampledNormalJet, weightedChordJet, outerWeightNormalFlatMap]

private theorem frozenChordJetCoefficientL2_ae
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target) (k : Fin n) (j : Fin 10) :
    (frozenChordJetCoefficientL2 (M := M) fixed hn hfrequency
      e A target htarget k j : ℝ × ℝ → ℝ) =ᵐ[
        normalizedIntervalMeasure.prod normalizedIntervalMeasure]
      frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k j := by
  unfold frozenChordJetCoefficientL2
  exact MemLp.coeFn_toLp _

/-- Each coordinate of the concrete chart synthesis represents exactly the
corresponding finite sampled coefficient field, almost everywhere on the
product chart. This is the link between pathwise derivatives and the actual
Gaussian Hilbert-space target. -/
theorem frozenChordSampledNormalJet_ae_synthesis
    {n r M : ℕ} (fixed : FixedParameters n r) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (e : OuterWeightMatrixEnvironment n r) (A : Fin n → Fin r → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (x : EuclideanSpace ℝ (Fin n × Fin r)) (i : Fin r) (j : Fin 10) :
    (frozenChordJetChartSynthesis (M := M) fixed hn hfrequency
      e A target htarget
      (outerWeightMatrixEuclideanCoordinates n r (outerWeightNormalFlatMap n r M e x))
      (j, i) : ℝ × ℝ → ℝ) =ᵐ[
        normalizedIntervalMeasure.prod normalizedIntervalMeasure]
      frozenChordSampledNormalJet (M := M) fixed e A target x i j := by
  rw [frozenChordJetChartSynthesis_apply_coordinate]
  change (∑ k : Fin n,
      (outerWeightNormalFlatMap n r M e x k i) •
        frozenChordJetCoefficientL2 (M := M) fixed hn hfrequency
          e A target htarget k j : Lp ℝ 2
            (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) =ᵐ[_] _
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  refine (eventuallyEq_sum (s := Finset.univ)
    (g := fun k p ↦ outerWeightNormalFlatMap n r M e x k i *
      frozenHiddenTaylorChordCoefficientField (M := M) fixed e A target k j p)
    (fun k _ ↦ ?_)).trans ?_
  · filter_upwards [Lp.coeFn_smul (outerWeightNormalFlatMap n r M e x k i)
        (frozenChordJetCoefficientL2 (M := M) fixed hn hfrequency
          e A target htarget k j),
      frozenChordJetCoefficientL2_ae fixed hn hfrequency
        e A target htarget k j] with p hp₁ hp₂
    simp only [Pi.smul_apply, smul_eq_mul] at hp₁ ⊢
    rw [hp₁, hp₂]
  · exact Filter.EventuallyEq.of_eq (by
      funext p
      simp only [frozenChordSampledNormalJet, weightedChordJet, Finset.sum_apply])

end

end MMNNTrain
