import MMNNTrain.Scaffold.LinearAlgebra.FiniteFiveBoxPerturbation
import MMNNTrain.Initialization.Fields.Score.InitializationActualHiddenKickScoreFamilyAntiConcentration
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreEnergy
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyComparison

/-!
Selected-coordinate detection of a finite score-energy small ball.

A norm small ball of an entire hidden-score row forces every chosen set of
five coordinates into the corresponding five-dimensional box.  This is the
deterministic connection from the frozen-candidate box anti-concentration
route to a genuine lower score-energy shell.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A finite row with squared energy at most `t²` has every selected score
coordinate in the radius-`t` box.  The five selected rows need not be
distinct; later covariance certificates impose whatever separation they need. -/
theorem finiteFiveAbsBoxEvent_selected_rows_of_sum_sq_le
    {Ω : Type*} {r : ℕ} (F : Ω → Fin r → ℝ) (a : Fin 5 → Fin r)
    {t : ℝ} (ht : 0 ≤ t) :
    {ω | ∑ i, (F ω i) ^ 2 ≤ t ^ 2} ⊆ finiteFiveAbsBoxEvent (fun ω j ↦ F ω (a j)) t := by
  intro ω henergy j
  have hcoordinate : (F ω (a j)) ^ 2 ≤ ∑ i, (F ω i) ^ 2 := by
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hsq : |F ω (a j)| ^ 2 ≤ t ^ 2 := by
    rw [sq_abs]
    exact hcoordinate.trans henergy
  exact (sq_le_sq₀ (abs_nonneg _) ht).mp hsq

/-- The preceding selected-coordinate detector immediately transfers any
five-score box probability bound to the full finite score-energy small ball. -/
theorem measure_sum_sq_le_of_finiteFiveAbsBoxEvent_selected_rows
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {r : ℕ}
    (F : Ω → Fin r → ℝ) (a : Fin 5 → Fin r) {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox : μ (finiteFiveAbsBoxEvent (fun ω j ↦ F ω (a j)) t) ≤ c) :
    μ {ω | ∑ i, (F ω i) ^ 2 ≤ t ^ 2} ≤ c :=
  (measure_mono (finiteFiveAbsBoxEvent_selected_rows_of_sum_sq_le F a ht)).trans hbox

/-- A five-coordinate box estimate for selected exact hidden-kick scores
therefore bounds the literal full hidden-score energy small-ball event. -/
theorem measure_initialHiddenKickScore_sum_sq_le_of_selected_five_box
    {n r : ℕ} (target : ℝ → ℝ) (v : ℝ → ℝ) (a : Fin 5 → Fin r)
    {t : ℝ} (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveAbsBoxEvent
          (initializationActualHiddenKickScoreFamily n r 5 target (fun _ ↦ v) a) t) ≤ c) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) v i) ^ 2 ≤ t ^ 2} ≤ c := by
  apply measure_sum_sq_le_of_finiteFiveAbsBoxEvent_selected_rows
    (initializationProbabilitySpace n r) (fun z i ↦
      initialHiddenKickScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) v i) a ht
  have hfamily :
      initializationActualHiddenKickScoreFamily n r 5 target (fun _ ↦ v) a =
        fun z j ↦ initialHiddenKickScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) v (a j) := by
    funext z j
    rfl
  rw [hfamily] at hbox
  exact hbox

/-- A frozen-candidate five-factor certificate for five selected rows of one
source section gives a fifth-power small-ball bound for the literal full
hidden-score energy of that section. -/
theorem measure_initialHiddenKickScore_sum_sq_le_of_factor_certificate
    {n r : ℕ} (B A W H T V : ℝ) (M : ℕ) {target : ℝ → ℝ} (v : ℝ → ℝ)
    (a : Fin 5 → Fin r) (htarget : Continuous target) (hv : Continuous v)
    (hn : n ≠ 0) (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hH : 0 ≤ H) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (htargetBound : ∀ x, |target x| ≤ T)
    (hsection : ∀ y ∈ Icc (-1 : ℝ) 1, |v y| ≤ V)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hfactor : HasFrozenCandidateFiveFactorCertificate n r M target (fun _ ↦ v)
      (initializationCoordinateCovectorFamily a) s) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) v i) ^ 2 ≤ t ^ 2} ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
          (2 * (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
            n r M A W H (B + T) V))) ^ 5 := by
  apply measure_initialHiddenKickScore_sum_sq_le_of_selected_five_box target v a ht
  exact measure_initializationActualHiddenKickScoreFamily_finFive_abs_le_of_factor_certificate
    B A W H T V M a htarget (fun _ ↦ hv) hn hcenter hB hA hW hH hT hV htargetBound
    (fun _ ↦ hsection) hs hfactor

/-- The selected-row frozen-candidate certificate specializes directly to the
literal diagonal-aware compactified chord score.  Thus no separate point-score
or off-diagonal quotient argument is needed before the first-kick energy
handoff. -/
theorem measure_initialHiddenKickCompactifiedChordScore_sum_sq_le_of_factor_certificate
    {n r : ℕ} (B A W H T : ℝ) (M : ℕ) {target : ℝ → ℝ}
    (fixed : FixedParameters n r) (x y : ℝ) (a : Fin 5 → Fin r)
    (htarget : Continuous target) (hn : n ≠ 0)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (htargetBound : ∀ z, |target z| ≤ T)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hfactor : HasFrozenCandidateFiveFactorCertificate n r M target
      (fun _ ↦ innerKernelCompactifiedChord fixed x y)
      (initializationCoordinateCovectorFamily a) s) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickCompactifiedChordScore
        (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) fixed x y i) ^ 2 ≤ t ^ 2} ≤
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H +
        (∑' p : Fin r × {m : ℕ // 0 < m}, factorialCauchyThresholdTail p.2).toReal) +
        (ENNReal.ofReal ((√(2 * Real.pi) * s)⁻¹) * ENNReal.ofReal
          (2 * (t + initializationFullEntryHiddenTaylorScoreComparisonEnvelope
            n r M A W H (B + T) 1))) ^ 5 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  simpa only [initialHiddenKickCompactifiedChordScore] using
    (measure_initialHiddenKickScore_sum_sq_le_of_factor_certificate
      B A W H T 1 M (target := target) (innerKernelCompactifiedChord fixed x y) a htarget
      (continuous_innerKernelCompactifiedChord_right fixed x y) hn hcenter hB hA hW hH hT
      (by norm_num) htargetBound (fun z _ ↦
        abs_innerKernelCompactifiedChord_le_one fixed hn_pos hfrequency x y z) hs ht hfactor)

end

end MMNNTrain
