import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScoreComparison

/-!
Reusable deterministic comparison of two frozen score integrands.  The
specialized factorial-Cauchy theorem supplies its tail estimates separately;
this module records the integral argument once so that a rescaled Cauchy tail
can use the same exact-score comparison without copying it.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The scalar error propagated from a uniform output tail `L * ε` and a
uniform response tail `L * W * ε`. -/
def initializationScoreComparisonErrorOfTail (L W R V ε : ℝ) : ℝ :=
  V * (L * ε * (L * W + L * W * ε) + (R + L) * (L * W * ε))

/-- A two-factor product comparison with uniform control on the normalized
source interval. -/
theorem abs_integral_mul_sub_mul_le_of_unitInterval_bounds
    {a b c d v : ℝ → ℝ} {δa δc S R V : ℝ}
    (hδa : 0 ≤ δa) (hδc : 0 ≤ δc) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (hab : ∀ y ∈ Icc (-1 : ℝ) 1, |a y - b y| ≤ δa)
    (hcd : ∀ y ∈ Icc (-1 : ℝ) 1, |c y - d y| ≤ δc)
    (hd : ∀ y ∈ Icc (-1 : ℝ) 1, |d y| ≤ S)
    (hb : ∀ y ∈ Icc (-1 : ℝ) 1, |b y| ≤ R)
    (hsection : ∀ y ∈ Icc (-1 : ℝ) 1, |v y| ≤ V)
    (hactual : Integrable (fun y ↦ a y * c y * v y) normalizedIntervalMeasure)
    (hcandidate : Integrable (fun y ↦ b y * d y * v y) normalizedIntervalMeasure) :
    |(∫ y, a y * c y * v y ∂normalizedIntervalMeasure) -
      ∫ y, b y * d y * v y ∂normalizedIntervalMeasure| ≤
      V * (δa * (S + δc) + R * δc) := by
  have herror : 0 ≤ δa * (S + δc) + R * δc :=
    add_nonneg (mul_nonneg hδa (add_nonneg hS hδc)) (mul_nonneg hR hδc)
  have hfactor (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      |a y * c y - b y * d y| ≤ δa * (S + δc) + R * δc := by
    have hc : |c y| ≤ S + δc := by
      calc
        |c y| = |(c y - d y) + d y| := by
          congr 1
          ring
        _ ≤ |c y - d y| + |d y| := abs_add_le _ _
        _ ≤ δc + S := add_le_add (hcd y hy) (hd y hy)
        _ = S + δc := by ring
    calc
      |a y * c y - b y * d y| = |(a y - b y) * c y + b y * (c y - d y)| := by
        congr 1
        ring
      _ ≤ |(a y - b y) * c y| + |b y * (c y - d y)| := abs_add_le _ _
      _ = |a y - b y| * |c y| + |b y| * |c y - d y| := by simp only [abs_mul]
      _ ≤ δa * (S + δc) + R * δc :=
        add_le_add (mul_le_mul (hab y hy) hc (abs_nonneg _) hδa)
          (mul_le_mul (hb y hy) (hcd y hy) (abs_nonneg _) hR)
  have hpointwise (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      |a y * c y * v y - b y * d y * v y| ≤ V * (δa * (S + δc) + R * δc) := by
    calc
      |a y * c y * v y - b y * d y * v y| = |(a y * c y - b y * d y) * v y| := by
        congr 1
        ring
      _ = |a y * c y - b y * d y| * |v y| := abs_mul _ _
      _ ≤ (δa * (S + δc) + R * δc) * V :=
        mul_le_mul (hfactor y hy) (hsection y hy) (abs_nonneg _) herror
      _ = V * (δa * (S + δc) + R * δc) := by ring
  have hae : ∀ᵐ y ∂normalizedIntervalMeasure, y ∈ Icc (-1 : ℝ) 1 := by
    rw [normalizedIntervalMeasure]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
      (1 / 2 : ENNReal)
  calc
    |(∫ y, a y * c y * v y ∂normalizedIntervalMeasure) -
      ∫ y, b y * d y * v y ∂normalizedIntervalMeasure| =
        ‖∫ y, a y * c y * v y - b y * d y * v y ∂normalizedIntervalMeasure‖ := by
          rw [integral_sub hactual hcandidate]
          exact (Real.norm_eq_abs _).symm
    _ ≤ ∫ _y, V * (δa * (S + δc) + R * δc) ∂normalizedIntervalMeasure := by
      apply norm_integral_le_of_norm_le (integrable_const_normalizedIntervalMeasure _)
      filter_upwards [hae] with y hy
      simpa only [Real.norm_eq_abs] using hpointwise y hy
    _ = V * (δa * (S + δc) + R * δc) := by
      rw [integral_const]
      rw [show normalizedIntervalMeasure.real Set.univ = 1 by
        rw [Measure.real, normalizedIntervalMeasure_univ]
        norm_num]
      ring

/-- Conditional exact-score comparison from supplied uniform output and
response tails.  It is independent of how those tails were obtained. -/
theorem abs_initialHiddenKickScore_sub_hiddenTaylorCandidate_le_of_tail_bounds
    {n r : ℕ} (R V L W ε : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hL : 0 ≤ L) (hW : 0 ≤ W) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (M : ℕ) (target v : ℝ → ℝ) (i : Fin r)
    (houtput : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
          (initializationOutputAmplitudeVector n r z) -
        initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y| ≤ L * ε)
    (hresponse : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
          (initializationOutputAmplitudeVector n r z) -
        initializationFullEntryHiddenTaylorResponseCandidate z M i y| ≤ L * W * ε)
    (hcandidateOutput : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y| ≤ L)
    (hcandidateResponse : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initializationFullEntryHiddenTaylorResponseCandidate z M i y| ≤ L * W)
    (hresidual : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ y ∈ Icc (-1 : ℝ) 1, |v y| ≤ V)
    (hactual : Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
          (initializationOutputAmplitudeVector n r z)) *
        initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
          (initializationOutputAmplitudeVector n r z) * v y)
      normalizedIntervalMeasure)
    (hcandidate : Integrable (fun y ↦
      (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
        initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
        initializationFullEntryHiddenTaylorResponseCandidate z M i y * v y)
      normalizedIntervalMeasure) :
    |initialHiddenKickScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) v i -
      initializationFullEntryHiddenTaylorKickScore z target v M i| ≤
      initializationScoreComparisonErrorOfTail L W R V ε := by
  let δF : ℝ := L * ε
  let δH : ℝ := L * W * ε
  have hδF : 0 ≤ δF := mul_nonneg hL hε
  have hδH : 0 ≤ δH := mul_nonneg (mul_nonneg hL hW) hε
  have hLW : 0 ≤ L * W := mul_nonneg hL hW
  have hRplusL : 0 ≤ R + L := add_nonneg hR hL
  have hab (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      |(initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
            (initializationOutputAmplitudeVector n r z)) -
        (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y)| ≤ δF := by
    calc
      |(initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
            (initializationOutputAmplitudeVector n r z)) -
        (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y)| =
          |initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
            (initializationOutputAmplitudeVector n r z) -
            initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y| := by
              congr 1
              ring
      _ ≤ δF := by simpa only [δF] using houtput y hy
  have hresponseBound (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      |initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
          (initializationOutputAmplitudeVector n r z) -
        initializationFullEntryHiddenTaylorResponseCandidate z M i y| ≤ δH := by
    simpa only [δH, mul_assoc] using hresponse y hy
  have hcandidateFactor (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y| ≤ R + L :=
    (abs_add_le _ _).trans (add_le_add (hresidual y hy) (hcandidateOutput y hy))
  simpa only [initialHiddenKickScore, initializationFullEntryHiddenTaylorKickScore,
    initializationScoreComparisonErrorOfTail, δF, δH] using
    (abs_integral_mul_sub_mul_le_of_unitInterval_bounds hδF hδH hLW hRplusL hab
      hresponseBound hcandidateResponse hcandidateFactor hsection hactual hcandidate)

end

end MMNNTrain
