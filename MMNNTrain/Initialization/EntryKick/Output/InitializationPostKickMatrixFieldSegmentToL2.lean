import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickMatrixQuadraticPolarization
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickHiddenResponseL2SourceSupport
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickProjectedRowAmplitudeTransport
import MMNNTrain.Model.Network.TrainableMetric

/-!
# Uniform quadratic matrix field to hidden-response transport

The Gaussian net argument naturally supplies a bound on every quadratic
projection of the symmetric sine-weighted matrix field. Polarization turns
that into the bilinear segment bound required by hidden-response transport.
The uniform quadratic event itself remains an explicit analytic input.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- A uniform quadratic cap on the actual anchored matrix field, combined
with a hidden-curve displacement envelope, gives the exact bilinear
segment premise used by the aggregate hidden-response theorem. -/
theorem centerAmplitude_matrixFieldSegment_bilinear_le_of_quadratic
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (M E : ℝ)
    (hM : 0 ≤ M)
    (hhidden : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      Real.sqrt (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) ^ 2) ≤ E)
    (hquad : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ w : Fin r → ℝ,
        |rowQuadratic fixed.outerWeight
          (fun k ↦ center.outputAmplitude k *
            Real.sin (fixed.outerBias k +
              ∑ i, fixed.outerWeight k i *
                (hiddenCoordinate fixed center i x + t *
                  (hiddenCoordinate fixed parameters i x -
                    hiddenCoordinate fixed center i x)))) w| ≤
          M * ∑ i, w i ^ 2) :
    ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (u : Fin r → ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      |∑ k, ((∑ i, u i * fixed.outerWeight k i) * center.outputAmplitude k) *
        (∑ i, (hiddenCoordinate fixed parameters i x -
          hiddenCoordinate fixed center i x) * fixed.outerWeight k i) *
        Real.sin (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i *
            (hiddenCoordinate fixed center i x + t *
              (hiddenCoordinate fixed parameters i x -
                hiddenCoordinate fixed center i x)))| ≤
        (M * E) * Real.sqrt (∑ i, u i ^ 2) := by
  intro x hx u t ht
  let v : Fin r → ℝ := fun i ↦
    hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x
  let c : Fin n → ℝ := fun k ↦ center.outputAmplitude k *
    Real.sin (fixed.outerBias k +
      ∑ i, fixed.outerWeight k i * (hiddenCoordinate fixed center i x + t * v i))
  have hb := abs_rowBilinear_le_of_quadratic_bound fixed.outerWeight c M hM
    (hquad x hx t ht) u v
  have hrep :
      (∑ k, ((∑ i, u i * fixed.outerWeight k i) * center.outputAmplitude k) *
        (∑ i, v i * fixed.outerWeight k i) *
        Real.sin (fixed.outerBias k +
          ∑ i, fixed.outerWeight k i *
            (hiddenCoordinate fixed center i x + t * v i))) =
      rowBilinear fixed.outerWeight c u v := by
    unfold rowBilinear
    apply Finset.sum_congr rfl
    intro k _
    dsimp [c]
    ring
  change |(∑ k, ((∑ i, u i * fixed.outerWeight k i) * center.outputAmplitude k) *
      (∑ i, v i * fixed.outerWeight k i) *
      Real.sin (fixed.outerBias k +
        ∑ i, fixed.outerWeight k i *
          (hiddenCoordinate fixed center i x + t * v i)))| ≤ _
  rw [hrep]
  calc
    |rowBilinear fixed.outerWeight c u v| ≤
        M * Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := hb
    _ ≤ M * Real.sqrt (∑ i, u i ^ 2) * E := by
      exact mul_le_mul_of_nonneg_left (hhidden x hx)
        (mul_nonneg hM (Real.sqrt_nonneg _))
    _ = (M * E) * Real.sqrt (∑ i, u i ^ 2) := by ring

/-- The analytic matrix-field quadratic cap is sufficient for the literal
aggregate source-`L²` hidden-response transport. -/
theorem sum_sq_hiddenBiasFeatureL2_sub_le_of_projectedRow_and_quadraticMatrixField
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (R M E : ℝ)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 2) ≤ R * ∑ i, u i ^ 2)
    (hhidden : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      Real.sqrt (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) ^ 2) ≤ E)
    (hquad : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ w : Fin r → ℝ,
        |rowQuadratic fixed.outerWeight
          (fun k ↦ center.outputAmplitude k *
            Real.sin (fixed.outerBias k +
              ∑ i, fixed.outerWeight k i *
                (hiddenCoordinate fixed center i x + t *
                  (hiddenCoordinate fixed parameters i x -
                    hiddenCoordinate fixed center i x)))) w| ≤
          M * ∑ i, w i ^ 2) :
    (∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
      tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) ≤
      (Real.sqrt R * Real.sqrt (∑ k,
        (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2) + M * E) ^ 2 := by
  have hME : 0 ≤ M * E := mul_nonneg hM hE
  have hfield := centerAmplitude_matrixFieldSegment_bilinear_le_of_quadratic
    fixed center parameters M E hM hhidden hquad
  exact sum_sq_hiddenBiasFeatureL2_sub_le_of_projectedRow_and_matrixSegment_on_sourceIcc
    fixed center parameters R (M * E) hR hME hrow hfield

/-- Paper-scale response transport (`MMNN_GD.tex`, `lem: response transport`).

The parameter-radius premise gives both the hidden-curve displacement scale
`2 * sqrt n * ρ` and the output-amplitude displacement scale `ρ`.  On the
analytic segment, the anchored quadratic matrix-field cap is `L₁ / sqrt r`,
while projected outer-row energy is `4 n / r`.  Together they yield the
manuscript bound `(L₁ + 1) * 2 * sqrt (n / r) * ρ` for the aggregate source
`L²` hidden response.  `hsegment` is the explicit radius/admissibility input
needed to use the uniform field cap along every intermediate hidden curve.

This is a conditional deterministic assembly: it does not claim that the
stochastic event establishing `hfield` or the analytic-segment radius has
already been derived from the initialization event. -/
theorem sum_sq_hiddenBiasFeatureL2_sub_le_paperResponseTransport
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r)
    (ρ L₁ fieldRadius : ℝ)
    (hn : 1 ≤ n) (hr : 0 < r)
    (hρ : 0 ≤ ρ) (hL₁ : 0 ≤ L₁)
    (hparameterRadius : trainableEuclideanDistance center parameters ≤ ρ)
    (hrow : ∀ u : Fin r → ℝ,
      (∑ k, (∑ i, u i * fixed.outerWeight k i) ^ 2) ≤
        (4 * (n : ℝ) / (r : ℝ)) * ∑ i, u i ^ 2)
    (hsegment : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        (∑ i, (hiddenCoordinate fixed center i x + t *
          (hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x)) ^ 2) ≤
          fieldRadius ^ 2)
    (hfield : ∀ (z : Fin r → ℝ), (∑ i, z i ^ 2) ≤ fieldRadius ^ 2 →
      ∀ u : Fin r → ℝ,
        |rowQuadratic fixed.outerWeight
          (fun k ↦ center.outputAmplitude k *
            Real.sin (fixed.outerBias k + ∑ i, fixed.outerWeight k i * z i)) u| ≤
          (L₁ / Real.sqrt (r : ℝ)) * ∑ i, u i ^ 2) :
    Real.sqrt (∑ i, ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
      tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2) ≤
      (L₁ + 1) * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ) := by
  let ampSq : ℝ := ∑ k,
    (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2
  let responseSq : ℝ := ∑ i,
    ‖tangentCoordinateFeatureL2 fixed parameters (.hiddenBias i) -
      tangentCoordinateFeatureL2 fixed center (.hiddenBias i)‖ ^ 2
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdist : Real.sqrt (trainableDistanceSq center parameters) ≤ ρ := by
    rw [← trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
    exact hparameterRadius
  have hdistSq : trainableDistanceSq center parameters ≤ ρ ^ 2 := by
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _) hρ).mpr hdist
    rw [Real.sq_sqrt (trainableDistanceSq_nonneg center parameters)] at hsquare
    exact hsquare
  have hampSq : ampSq ≤ trainableDistanceSq center parameters := by
    dsimp [ampSq]
    unfold trainableDistanceSq
    have h0 : 0 ≤ (parameters.outputBias - center.outputBias) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ∑ i, (parameters.hiddenBias i - center.hiddenBias i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ i, ∑ j,
        (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    linarith
  have hamp : Real.sqrt ampSq ≤ ρ := by
    calc
      Real.sqrt ampSq ≤ Real.sqrt (trainableDistanceSq center parameters) :=
        Real.sqrt_le_sqrt hampSq
      _ ≤ ρ := hdist
  have hhiddenSq : ∀ x : ℝ,
      (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) ^ 2) ≤ (4 * (n : ℝ)) * ρ ^ 2 := by
    intro x
    have hcoord := sum_sq_hiddenCoordinate_displacement_le_succ_mul_trainableDistanceSq
      fixed center parameters x
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdim : (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by nlinarith
    calc
      (∑ i, (hiddenCoordinate fixed parameters i x -
          hiddenCoordinate fixed center i x) ^ 2) ≤
          ((n : ℝ) + 1) * trainableDistanceSq center parameters := hcoord
      _ ≤ ((n : ℝ) + 1) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left hdistSq (by positivity)
      _ ≤ (4 * (n : ℝ)) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_right hdim (sq_nonneg ρ)
  have hhidden : ∀ x : ℝ,
      Real.sqrt (∑ i, (hiddenCoordinate fixed parameters i x -
        hiddenCoordinate fixed center i x) ^ 2) ≤ 2 * Real.sqrt (n : ℝ) * ρ := by
    intro x
    have hnonneg : 0 ≤ 4 * (n : ℝ) := by positivity
    have hsqrtFour : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    calc
      Real.sqrt (∑ i, (hiddenCoordinate fixed parameters i x -
          hiddenCoordinate fixed center i x) ^ 2) ≤
          Real.sqrt ((4 * (n : ℝ)) * ρ ^ 2) :=
        Real.sqrt_le_sqrt (hhiddenSq x)
      _ = 2 * Real.sqrt (n : ℝ) * ρ := by
        rw [Real.sqrt_mul hnonneg, hsqrtFour, Real.sqrt_sq_eq_abs,
          abs_of_nonneg hρ]
  have hquad : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ w : Fin r → ℝ,
        |rowQuadratic fixed.outerWeight
          (fun k ↦ center.outputAmplitude k *
            Real.sin (fixed.outerBias k +
              ∑ i, fixed.outerWeight k i *
                (hiddenCoordinate fixed center i x + t *
                  (hiddenCoordinate fixed parameters i x -
                    hiddenCoordinate fixed center i x)))) w| ≤
          (L₁ / Real.sqrt (r : ℝ)) * ∑ i, w i ^ 2 := by
    intro x hx t ht w
    let z : Fin r → ℝ := fun i ↦ hiddenCoordinate fixed center i x +
      t * (hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x)
    have hz : (∑ i, z i ^ 2) ≤ fieldRadius ^ 2 := by
      simpa only [z] using hsegment x hx t ht
    simpa only [z] using hfield z hz w
  have hR : 0 ≤ 4 * (n : ℝ) / (r : ℝ) := by positivity
  have hM : 0 ≤ L₁ / Real.sqrt (r : ℝ) :=
    div_nonneg hL₁ (Real.sqrt_nonneg _)
  have hE : 0 ≤ 2 * Real.sqrt (n : ℝ) * ρ := by positivity
  have henergy := sum_sq_hiddenBiasFeatureL2_sub_le_of_projectedRow_and_quadraticMatrixField
    fixed center parameters (4 * (n : ℝ) / (r : ℝ))
      (L₁ / Real.sqrt (r : ℝ)) (2 * Real.sqrt (n : ℝ) * ρ)
      hR hM hE hrow (fun x _ ↦ hhidden x) hquad
  have hratio : Real.sqrt ((n : ℝ) / (r : ℝ)) =
      Real.sqrt (n : ℝ) / Real.sqrt (r : ℝ) :=
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ (n : ℝ)) (r : ℝ)
  have hRroot : Real.sqrt (4 * (n : ℝ) / (r : ℝ)) =
      2 * Real.sqrt ((n : ℝ) / (r : ℝ)) := by
    rw [show 4 * (n : ℝ) / (r : ℝ) = 4 * ((n : ℝ) / (r : ℝ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hampTerm :
      Real.sqrt (4 * (n : ℝ) / (r : ℝ)) * Real.sqrt ampSq ≤
        2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ := by
    rw [hRroot]
    exact mul_le_mul_of_nonneg_left hamp (by positivity)
  have hfieldTerm :
      (L₁ / Real.sqrt (r : ℝ)) * (2 * Real.sqrt (n : ℝ) * ρ) =
        L₁ * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ) := by
    calc
      (L₁ / Real.sqrt (r : ℝ)) * (2 * Real.sqrt (n : ℝ) * ρ) =
          L₁ * (2 * (Real.sqrt (n : ℝ) / Real.sqrt (r : ℝ)) * ρ) := by ring
      _ = L₁ * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ) := by rw [← hratio]
  have hbase :
      Real.sqrt (4 * (n : ℝ) / (r : ℝ)) * Real.sqrt ampSq +
        (L₁ / Real.sqrt (r : ℝ)) * (2 * Real.sqrt (n : ℝ) * ρ) ≤
        (L₁ + 1) * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ) := by
    rw [hfieldTerm]
    calc
      Real.sqrt (4 * (n : ℝ) / (r : ℝ)) * Real.sqrt ampSq +
          L₁ * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ) ≤
          2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ +
            L₁ * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ) :=
        add_le_add hampTerm (le_of_eq rfl)
      _ = _ := by ring
  have hbaseNonneg :
      0 ≤ Real.sqrt (4 * (n : ℝ) / (r : ℝ)) * Real.sqrt ampSq +
        (L₁ / Real.sqrt (r : ℝ)) * (2 * Real.sqrt (n : ℝ) * ρ) := by
    positivity
  have hgoalNonneg :
      0 ≤ (L₁ + 1) * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ) := by
    positivity
  have hbaseSq := (sq_le_sq₀ hbaseNonneg hgoalNonneg).mpr hbase
  have hresponseNonneg : 0 ≤ responseSq := by
    dsimp [responseSq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrtEnergy : responseSq ≤
      (Real.sqrt (4 * (n : ℝ) / (r : ℝ)) * Real.sqrt ampSq +
        (L₁ / Real.sqrt (r : ℝ)) * (2 * Real.sqrt (n : ℝ) * ρ)) ^ 2 := by
    simpa only [responseSq, ampSq] using henergy
  have hresponseSq : responseSq ≤
      ((L₁ + 1) * (2 * Real.sqrt ((n : ℝ) / (r : ℝ)) * ρ)) ^ 2 :=
    hsqrtEnergy.trans hbaseSq
  change Real.sqrt responseSq ≤ _
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hgoalNonneg).mp
  rw [Real.sq_sqrt hresponseNonneg]
  exact hresponseSq

#print axioms centerAmplitude_matrixFieldSegment_bilinear_le_of_quadratic
#print axioms sum_sq_hiddenBiasFeatureL2_sub_le_of_projectedRow_and_quadraticMatrixField
#print axioms sum_sq_hiddenBiasFeatureL2_sub_le_paperResponseTransport

end

end MMNNTrain
