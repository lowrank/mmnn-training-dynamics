import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreEnergy
import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryFactorialOuterResponseTail
import MMNNTrain.Model.Target.NormalizedIntegralBounds

/-!
Deterministic comparison of the exact first hidden-kick score with the score
obtained by replacing the hidden curve in the outer phase by its finite source
Taylor polynomial.  The result is conditional on explicit residual, section,
and integrability bounds; it is not an initialization-tail calibration.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The initialized output-amplitude field with every outer sine feature
replaced by its finite hidden-Taylor candidate. -/
def initializationFullEntryHiddenTaylorOutputAmplitudeCandidate {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  ∑ k, (decodeInitialization z).2.outputAmplitude k *
    Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
      (decodeInitialization z).2 k M x)

/-- The initialized hidden-response field with every cosine--outer-weight
column replaced by its finite hidden-Taylor candidate. -/
def initializationFullEntryHiddenTaylorResponseCandidate {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) (i : Fin r) (x : ℝ) : ℝ :=
  ∑ k, (decodeInitialization z).2.outputAmplitude k *
    outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
      (decodeInitialization z).2 k i M x

/-- The score obtained from the two finite hidden-Taylor candidate fields.
The amplitude-free residual offset is deliberately left exact. -/
def initializationFullEntryHiddenTaylorKickScore {n r : ℕ}
    (z : InitializationCoordinate n r → ℝ) (target v : ℝ → ℝ) (M : ℕ)
    (i : Fin r) : ℝ :=
  ∫ y,
    (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
      initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
      initializationFullEntryHiddenTaylorResponseCandidate z M i y * v y
      ∂normalizedIntervalMeasure

/-- The common outer-phase remainder appearing in the factorial sine and
cosine-response transfers. -/
def initializationFullEntryHiddenTaylorPhaseTail (n r : ℕ) (W H : ℝ) (M : ℕ) : ℝ :=
  (r : ℝ) * W * (2 * (((n : ℝ) + 1) * H) * (1 / 2 : ℝ) ^ (M + 1))

/-- The factorial sine tail aggregates over the initialized output-amplitude
field with its literal `ℓ¹` norm. -/
theorem abs_initialOutputAmplitudeLinearMap_sub_hiddenTaylorCandidate_le
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) x
        (initializationOutputAmplitudeVector n r z) -
      initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M x| ≤
      (∑ k, |(decodeInitialization z).2.outputAmplitude k|) *
        initializationFullEntryHiddenTaylorPhaseTail n r W H M := by
  let ε := initializationFullEntryHiddenTaylorPhaseTail n r W H M
  rw [initialOutputAmplitudeLinearMap_apply_nonAmplitudeEnvironmentTuple]
  unfold initializationFullEntryHiddenTaylorOutputAmplitudeCandidate
  have hterm (k : Fin n) :
      |(decodeInitialization z).2.outputAmplitude k *
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x -
            Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
              (decodeInitialization z).2 k M x))| ≤
        |(decodeInitialization z).2.outputAmplitude k| * ε := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [ε, initializationFullEntryHiddenTaylorPhaseTail] using
      initializationFullEntryFactorialCauchyHiddenGoodEvent_outerFeature_abs_sub_sin_hiddenTaylorCandidates_le
        B A W H hcenter hW hz k M hx
  calc
    |(∑ k, (decodeInitialization z).2.outputAmplitude k *
        outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x) -
        ∑ k, (decodeInitialization z).2.outputAmplitude k *
          Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k M x)| =
        |∑ k, (decodeInitialization z).2.outputAmplitude k *
          (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x -
            Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
              (decodeInitialization z).2 k M x))| := by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k *
        (outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x -
          Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k M x))| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k| * ε := by
      apply Finset.sum_le_sum
      intro k _
      exact hterm k
    _ = (∑ k, |(decodeInitialization z).2.outputAmplitude k|) * ε := by
      rw [Finset.sum_mul]

/-- The factorial response tail aggregates over the initialized
output-amplitude field with its literal `ℓ¹` norm. -/
theorem abs_initialHiddenResponseLinearMap_sub_hiddenTaylorCandidate_le
    {n r : ℕ} (B A W H : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ) (i : Fin r) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i x
        (initializationOutputAmplitudeVector n r z) -
      initializationFullEntryHiddenTaylorResponseCandidate z M i x| ≤
      (∑ k, |(decodeInitialization z).2.outputAmplitude k|) * W *
        initializationFullEntryHiddenTaylorPhaseTail n r W H M := by
  let ε := initializationFullEntryHiddenTaylorPhaseTail n r W H M
  rw [initialHiddenResponseLinearMap_apply_nonAmplitudeEnvironmentTuple]
  unfold hiddenTangentCoefficient
    initializationFullEntryHiddenTaylorResponseCandidate
  have hterm (k : Fin n) :
      |(decodeInitialization z).2.outputAmplitude k *
          (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i x -
            outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
              (decodeInitialization z).2 k i M x)| ≤
        |(decodeInitialization z).2.outputAmplitude k| * (W * ε) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [ε, initializationFullEntryHiddenTaylorPhaseTail] using
      initializationFullEntryFactorialCauchyHiddenGoodEvent_outerWeightCosineFeature_abs_sub_hiddenTaylorCandidate_le
        B A W H hcenter hW hz k i M hx
  calc
    |(∑ k, (decodeInitialization z).2.outputAmplitude k *
        Real.cos (outerPhase (decodeInitialization z).1 (decodeInitialization z).2 k x) *
          (decodeInitialization z).1.outerWeight k i) -
        ∑ k, (decodeInitialization z).2.outputAmplitude k *
          outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k i M x| =
        |∑ k, (decodeInitialization z).2.outputAmplitude k *
          (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i x -
            outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
              (decodeInitialization z).2 k i M x)| := by
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      unfold outerWeightCosineFeature
      ring
    _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k *
        (outerWeightCosineFeature (decodeInitialization z).1 (decodeInitialization z).2 k i x -
          outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k i M x)| :=
      Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k| * (W * ε) := by
      apply Finset.sum_le_sum
      intro k _
      exact hterm k
    _ = (∑ k, |(decodeInitialization z).2.outputAmplitude k|) * W * ε := by
      rw [mul_assoc, Finset.sum_mul]

private theorem abs_mul_sub_mul_le_of_abs_sub_le
    {a b c d δa δc S R : ℝ} (hδa : 0 ≤ δa) (hR : 0 ≤ R)
    (hab : |a - b| ≤ δa) (hcd : |c - d| ≤ δc)
    (hd : |d| ≤ S) (hb : |b| ≤ R) :
    |a * c - b * d| ≤ δa * (S + δc) + R * δc := by
  have hc : |c| ≤ S + δc := by
    calc
      |c| = |(c - d) + d| := by
        congr 1
        ring
      _ ≤ |c - d| + |d| := abs_add_le _ _
      _ ≤ δc + S := add_le_add hcd hd
      _ = S + δc := by ring
  calc
    |a * c - b * d| = |(a - b) * c + b * (c - d)| := by
      congr 1
      ring
    _ ≤ |(a - b) * c| + |b * (c - d)| := abs_add_le _ _
    _ = |a - b| * |c| + |b| * |c - d| := by simp only [abs_mul]
    _ ≤ δa * (S + δc) + R * δc :=
      add_le_add (mul_le_mul hab hc (abs_nonneg _) hδa)
        (mul_le_mul hb hcd (abs_nonneg _) hR)

private theorem ae_mem_unitInterval_normalizedIntervalMeasure_frozenScore :
    ∀ᵐ y ∂normalizedIntervalMeasure, y ∈ Icc (-1 : ℝ) 1 := by
  rw [normalizedIntervalMeasure]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc)
    (1 / 2 : ENNReal)

/-- Conditional deterministic score comparison for the finite hidden-Taylor
candidate.  The assumptions intentionally retain the residual, section, and
both integrability controls instead of claiming a calibrated probability tail. -/
theorem abs_initialHiddenKickScore_sub_hiddenTaylorCandidate_le
    {n r : ℕ} (B A W H R V : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ) (target v : ℝ → ℝ) (i : Fin r)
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
      V *
        ((∑ k, |(decodeInitialization z).2.outputAmplitude k|) *
            initializationFullEntryHiddenTaylorPhaseTail n r W H M *
          ((∑ k, |(decodeInitialization z).2.outputAmplitude k|) * W +
            (∑ k, |(decodeInitialization z).2.outputAmplitude k|) * W *
              initializationFullEntryHiddenTaylorPhaseTail n r W H M) +
          (R + ∑ k, |(decodeInitialization z).2.outputAmplitude k|) *
            ((∑ k, |(decodeInitialization z).2.outputAmplitude k|) * W *
              initializationFullEntryHiddenTaylorPhaseTail n r W H M)) := by
  let L : ℝ := ∑ k, |(decodeInitialization z).2.outputAmplitude k|
  let ε : ℝ := initializationFullEntryHiddenTaylorPhaseTail n r W H M
  let δF : ℝ := L * ε
  let δH : ℝ := L * W * ε
  have hL : 0 ≤ L := by
    dsimp only [L]
    exact Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hhidden : 0 ≤ ((n : ℝ) + 1) * H := (by norm_num : (0 : ℝ) ≤ 1).trans hcenter
  have hε : 0 ≤ ε := by
    dsimp only [ε, initializationFullEntryHiddenTaylorPhaseTail]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hW)
      (mul_nonneg (mul_nonneg (by norm_num) hhidden) (pow_nonneg (by norm_num) _))
  have hδF : 0 ≤ δF := mul_nonneg hL hε
  have hδH : 0 ≤ δH := mul_nonneg (mul_nonneg hL hW) hε
  have hLW : 0 ≤ L * W := mul_nonneg hL hW
  have hRplusL : 0 ≤ R + L := add_nonneg hR hL
  have herror : 0 ≤ δF * (L * W + δH) + (R + L) * δH :=
    add_nonneg (mul_nonneg hδF (add_nonneg hLW hδH)) (mul_nonneg hRplusL hδH)
  have houter := fullEntryEvent_decoded_outerWeight_bounds B A W H z hz.1
  have hcandidateOutput (y : ℝ) :
      |initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y| ≤ L := by
    unfold initializationFullEntryHiddenTaylorOutputAmplitudeCandidate
    calc
      |∑ k, (decodeInitialization z).2.outputAmplitude k *
          Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k M y)| ≤
          ∑ k, |(decodeInitialization z).2.outputAmplitude k *
            Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
              (decodeInitialization z).2 k M y)| :=
        Finset.abs_sum_le_sum_abs _ Finset.univ
      _ = ∑ k, |(decodeInitialization z).2.outputAmplitude k| *
          |Real.sin (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k M y)| := by simp only [abs_mul]
      _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k| * 1 := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = L := by simp only [mul_one, L]
  have hcandidateResponse (y : ℝ) :
      |initializationFullEntryHiddenTaylorResponseCandidate z M i y| ≤ L * W := by
    unfold initializationFullEntryHiddenTaylorResponseCandidate
    calc
      |∑ k, (decodeInitialization z).2.outputAmplitude k *
          outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k i M y| ≤
          ∑ k, |(decodeInitialization z).2.outputAmplitude k *
            outerWeightCosineHiddenTaylorCandidate (decodeInitialization z).1
              (decodeInitialization z).2 k i M y| :=
        Finset.abs_sum_le_sum_abs _ Finset.univ
      _ = ∑ k, |(decodeInitialization z).2.outputAmplitude k| *
          |Real.cos (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
            (decodeInitialization z).2 k M y)| * |(decodeInitialization z).1.outerWeight k i| := by
        apply Finset.sum_congr rfl
        intro k _
        unfold outerWeightCosineHiddenTaylorCandidate
        rw [abs_mul, abs_mul]
        ring
      _ ≤ ∑ k, |(decodeInitialization z).2.outputAmplitude k| * 1 * W := by
        apply Finset.sum_le_sum
        intro k _
        calc
          |(decodeInitialization z).2.outputAmplitude k| *
              |Real.cos (outerPhaseHiddenTaylorCandidate (decodeInitialization z).1
                (decodeInitialization z).2 k M y)| *
              |(decodeInitialization z).1.outerWeight k i| ≤
              (|(decodeInitialization z).2.outputAmplitude k| * 1) *
                |(decodeInitialization z).1.outerWeight k i| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
              (abs_nonneg _)
          _ ≤ |(decodeInitialization z).2.outputAmplitude k| * 1 * W := by
            apply mul_le_mul_of_nonneg_left (houter k i)
            exact mul_nonneg (abs_nonneg _) (by norm_num)
      _ = L * W := by
        rw [← Finset.sum_mul]
        simp only [mul_one, L]
  have hpointwise (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      |(initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
            (initializationOutputAmplitudeVector n r z)) *
          initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
            (initializationOutputAmplitudeVector n r z) * v y -
        (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
          initializationFullEntryHiddenTaylorResponseCandidate z M i y * v y| ≤
        V * (δF * (L * W + δH) + (R + L) * δH) := by
    have houtput := abs_initialOutputAmplitudeLinearMap_sub_hiddenTaylorCandidate_le
      B A W H hcenter hW hz M hy
    have hresponse := abs_initialHiddenResponseLinearMap_sub_hiddenTaylorCandidate_le
      B A W H hcenter hW hz M i hy
    have hresidualDiff :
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
        _ ≤ δF := by simpa only [δF, L, ε] using houtput
    have hresponseDiff :
        |initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
            (initializationOutputAmplitudeVector n r z) -
          initializationFullEntryHiddenTaylorResponseCandidate z M i y| ≤ δH := by
      simpa only [δH, L, ε, mul_assoc] using hresponse
    have hcandidateResidual :
        |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y| ≤ R + L := by
      exact (abs_add_le _ _).trans (add_le_add (hresidual y hy) (hcandidateOutput y))
    have hproduct := abs_mul_sub_mul_le_of_abs_sub_le hδF hRplusL hresidualDiff
      hresponseDiff (hcandidateResponse y) hcandidateResidual
    calc
      |(initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
            (initializationOutputAmplitudeVector n r z)) *
          initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
            (initializationOutputAmplitudeVector n r z) * v y -
        (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
          initializationFullEntryHiddenTaylorResponseCandidate z M i y * v y| =
          |((initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
            initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
              (initializationOutputAmplitudeVector n r z)) *
            initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
              (initializationOutputAmplitudeVector n r z) -
            (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
              initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
              initializationFullEntryHiddenTaylorResponseCandidate z M i y) * v y| := by
            congr 1
            ring
      _ = |(initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
          initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
            (initializationOutputAmplitudeVector n r z)) *
          initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
            (initializationOutputAmplitudeVector n r z) -
          (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
            initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
            initializationFullEntryHiddenTaylorResponseCandidate z M i y| * |v y| := abs_mul _ _
      _ ≤ (δF * (L * W + δH) + (R + L) * δH) * V :=
        mul_le_mul hproduct (hsection y hy) (abs_nonneg _) herror
      _ = V * (δF * (L * W + δH) + (R + L) * δH) := by ring
  calc
    |initialHiddenKickScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) v i -
      initializationFullEntryHiddenTaylorKickScore z target v M i| =
        |∫ y,
          (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
            initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
              (initializationOutputAmplitudeVector n r z)) *
            initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
              (initializationOutputAmplitudeVector n r z) * v y -
          (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
            initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
            initializationFullEntryHiddenTaylorResponseCandidate z M i y * v y
          ∂normalizedIntervalMeasure| := by
      rw [initialHiddenKickScore, initializationFullEntryHiddenTaylorKickScore,
        integral_sub hactual hcandidate]
    _ = ‖∫ y,
          (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
            initialOutputAmplitudeLinearMap (nonAmplitudeEnvironmentTuple n r z) y
              (initializationOutputAmplitudeVector n r z)) *
            initialHiddenResponseLinearMap (nonAmplitudeEnvironmentTuple n r z) i y
              (initializationOutputAmplitudeVector n r z) * v y -
          (initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y +
            initializationFullEntryHiddenTaylorOutputAmplitudeCandidate z M y) *
            initializationFullEntryHiddenTaylorResponseCandidate z M i y * v y
          ∂normalizedIntervalMeasure‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ _y, V * (δF * (L * W + δH) + (R + L) * δH)
          ∂normalizedIntervalMeasure := by
      apply norm_integral_le_of_norm_le
        (integrable_const_normalizedIntervalMeasure _)
      filter_upwards [ae_mem_unitInterval_normalizedIntervalMeasure_frozenScore] with y hy
      simpa only [Real.norm_eq_abs] using hpointwise y hy
    _ = V * (δF * (L * W + δH) + (R + L) * δH) := by
      rw [integral_const]
      rw [show normalizedIntervalMeasure.real Set.univ = 1 by
        rw [Measure.real, normalizedIntervalMeasure_univ]
        norm_num]
      ring
    _ = _ := by simp only [δF, δH, L, ε]

end

end MMNNTrain
