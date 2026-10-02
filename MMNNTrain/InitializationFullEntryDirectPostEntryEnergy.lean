import MMNNTrain.InitializationFirstKickResidualBounds
import MMNNTrain.InitializationFullEntryPostEntryEnergy
import MMNNTrain.ScheduleParameters

/-!
# Direct post-entry energy bound

The first simultaneous update need not be certified by a descent/curvature
argument.  Bounding its output coordinates directly gives a literal
post-entry loss cap.  At `etaKick n r expansion`, this cap has scale

`(B + n * A + target.coefficientSum)^2 * (1 + sqrt r * |expansion|)^2`,

so logarithmic rank and polylogarithmic expansion only enlarge the entry
energy by a polylogarithmic factor.
-/

namespace MMNNTrain

noncomputable section

/-- The energy envelope obtained by evaluating the output-coordinate bounds
after the literal simultaneous first update. -/
def fullEntryDirectPostEntryEnergyCap
    (target : RealTrigPolynomial) (n : ℕ) (B A eta : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (B + (n : ℝ) * A + target.coefficientSum +
      ((n : ℝ) + 1) * |eta| *
        (B + (n : ℝ) * A + target.coefficientSum)) ^ 2

/-- Full entry directly bounds the loss after the literal simultaneous first
update.  Unlike the old energy lemma, this requires no first-kick curvature
or descent hypothesis. -/
theorem fullEntryEvent_initializedMMNNPostEntryLoss_zero_le_directEnergyCap
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H etaKick etaInfinity : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤
      fullEntryDirectPostEntryEnergyCap target n B A etaKick := by
  let fixed := (decodeInitialization z).1
  let initial := (decodeInitialization z).2
  let updated := simultaneousStep initial (populationGradient fixed initial target.eval) etaKick
  have hbias : |updated.outputBias| ≤
      B + |etaKick| * (B + (n : ℝ) * A + target.coefficientSum) := by
    simpa only [fixed, initial, updated] using
      fullEntryEvent_abs_populationGradientStep_outputBias_le
        B A W H etaKick hB hA z hz target
  have hamp (k : Fin n) : |updated.outputAmplitude k| ≤
      A + |etaKick| * (B + (n : ℝ) * A + target.coefficientSum) := by
    simpa only [fixed, initial, updated] using
      fullEntryEvent_abs_populationGradientStep_outputAmplitude_le
        B A W H etaKick hB hA z hz target k
  have hampsum : (∑ k, |updated.outputAmplitude k|) ≤
      (n : ℝ) * (A + |etaKick| *
        (B + (n : ℝ) * A + target.coefficientSum)) := by
    calc
      (∑ k, |updated.outputAmplitude k|) ≤
          ∑ _k : Fin n, (A + |etaKick| *
            (B + (n : ℝ) * A + target.coefficientSum)) :=
        Finset.sum_le_sum fun k _ ↦ hamp k
      _ = (n : ℝ) * (A + |etaKick| *
          (B + (n : ℝ) * A + target.coefficientSum)) := by
        simp
        ring
  have hloss := populationLoss_trig_le_outputBias_amplitude_coefficient_envelope_sq
    fixed updated target
  have henvelope :
      |updated.outputBias| + ∑ k, |updated.outputAmplitude k| +
          (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ ≤
        B + (n : ℝ) * A + target.coefficientSum +
          ((n : ℝ) + 1) * |etaKick| *
            (B + (n : ℝ) * A + target.coefficientSum) := by
    calc
      |updated.outputBias| + ∑ k, |updated.outputAmplitude k| +
          (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ =
          (|updated.outputBias| + ∑ k, |updated.outputAmplitude k|) +
            target.coefficientSum := by
              unfold RealTrigPolynomial.coefficientSum
              ring
      _ ≤
          (B + |etaKick| * (B + (n : ℝ) * A + target.coefficientSum)) +
          (n : ℝ) * (A + |etaKick| *
            (B + (n : ℝ) * A + target.coefficientSum)) +
          target.coefficientSum := by
            exact add_le_add (add_le_add hbias hampsum) le_rfl
      _ = B + (n : ℝ) * A + target.coefficientSum +
          ((n : ℝ) + 1) * |etaKick| *
            (B + (n : ℝ) * A + target.coefficientSum) := by
        ring
  have hleft : 0 ≤ |updated.outputBias| + ∑ k, |updated.outputAmplitude k| +
      (∑ k, ‖target.cosine k‖) + ∑ k, ‖target.sine k‖ := by positivity
  have hright : 0 ≤ B + (n : ℝ) * A + target.coefficientSum +
      ((n : ℝ) + 1) * |etaKick| *
        (B + (n : ℝ) * A + target.coefficientSum) := by
    have hbase : 0 ≤ B + (n : ℝ) * A + target.coefficientSum :=
      add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hA))
        target.coefficientSum_nonneg
    exact add_nonneg hbase
      (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) hbase)
  simp only [initializedMMNNPostEntryLoss, initializedPopulationGradientRun,
    ScheduledMMNNRun.postEntryLossTrace, ScheduledMMNNRun.lossTrace,
    populationLossTrace, exactPopulationGradientRun, concreteScheduledMMNNRun,
    populationGradientTrajectory, learningRate_zero, zero_add]
  change populationLoss fixed updated target.eval ≤ _
  exact hloss.trans (by
    unfold fullEntryDirectPostEntryEnergyCap
    gcongr)

/-- For positive width, the selected kick cap loses at most the explicit
factor `(1 + 2 * sqrt r * |expansion|)^2` relative to the entry envelope. -/
theorem fullEntryDirectPostEntryEnergyCap_etaKick_le
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (B A expansion : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    fullEntryDirectPostEntryEnergyCap target n B A (etaKick n r expansion) ≤
      (1 / 2 : ℝ) *
        ((1 + 2 * Real.sqrt (r : ℝ) * |expansion|) *
          (B + (n : ℝ) * A + target.coefficientSum)) ^ 2 := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hbase : 0 ≤ B + (n : ℝ) * A + target.coefficientSum :=
    add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hA))
      target.coefficientSum_nonneg
  have habsEta : |etaKick n r expansion| =
      Real.sqrt (r : ℝ) * |expansion| / (n : ℝ) := by
    unfold etaKick
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hnpos]
  have hratio : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := by
    apply (div_le_iff₀ hnpos).2
    have hone : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith
  have hfactor : ((n : ℝ) + 1) * |etaKick n r expansion| ≤
      2 * Real.sqrt (r : ℝ) * |expansion| := by
    rw [habsEta]
    have hnonneg : 0 ≤ Real.sqrt (r : ℝ) * |expansion| := by positivity
    calc
      ((n : ℝ) + 1) * (Real.sqrt (r : ℝ) * |expansion| / (n : ℝ)) =
          (((n : ℝ) + 1) / (n : ℝ)) *
            (Real.sqrt (r : ℝ) * |expansion|) := by ring
      _ ≤ 2 * (Real.sqrt (r : ℝ) * |expansion|) :=
        mul_le_mul_of_nonneg_right hratio hnonneg
      _ = 2 * Real.sqrt (r : ℝ) * |expansion| := by ring
  unfold fullEntryDirectPostEntryEnergyCap
  have henvelope :
      B + (n : ℝ) * A + target.coefficientSum +
          ((n : ℝ) + 1) * |etaKick n r expansion| *
            (B + (n : ℝ) * A + target.coefficientSum) ≤
        (1 + 2 * Real.sqrt (r : ℝ) * |expansion|) *
          (B + (n : ℝ) * A + target.coefficientSum) := by
    nlinarith
  have hleft : 0 ≤ B + (n : ℝ) * A + target.coefficientSum +
      ((n : ℝ) + 1) * |etaKick n r expansion| *
        (B + (n : ℝ) * A + target.coefficientSum) := by positivity
  have hright : 0 ≤ (1 + 2 * Real.sqrt (r : ℝ) * |expansion|) *
      (B + (n : ℝ) * A + target.coefficientSum) := by positivity
  gcongr

end

end MMNNTrain
