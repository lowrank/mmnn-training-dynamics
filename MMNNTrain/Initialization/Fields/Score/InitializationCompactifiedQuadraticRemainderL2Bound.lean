import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedScoreComplementL2Bound
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickScoreComplementDifference

/-!
The `L²` control of the nonlinear compactified score complement.

The coefficientwise `ell¹` estimate is exact but incurs a width-scale loss.
Here the same three quadratic terms are represented as products of the
existing output and hidden-response source fields.  The compactified kernel
has unit norm, so Cauchy--Schwarz gives the scale-stable bound.
-/

namespace MMNNTrain

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem initialHiddenKickCompactifiedChordKernel_memLpTop {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) :
    MemLp (innerKernelCompactifiedChord fixed x y) ∞ normalizedIntervalMeasure := by
  refine memLp_top_of_bound
    (continuous_innerKernelCompactifiedChord_right fixed x y).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z ↦ ?_)
  simpa only [Real.norm_eq_abs] using
    abs_innerKernelCompactifiedChord_le_one fixed hn hfrequency x y z

private def initialHiddenKickCompactifiedChordKernelWeightL2 {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (f : Lp ℝ 2 normalizedIntervalMeasure) : Lp ℝ 2 normalizedIntervalMeasure :=
  ((Lp.memLp f).mul'
    (initialHiddenKickCompactifiedChordKernel_memLpTop fixed x y hn hfrequency)).toLp
      (fun z ↦ innerKernelCompactifiedChord fixed x y z * f z)

private theorem initialHiddenKickCompactifiedChordKernelWeightL2_coeFn_ae {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    initialHiddenKickCompactifiedChordKernelWeightL2 fixed x y hn hfrequency f =ᵐ[
      normalizedIntervalMeasure] fun z ↦ innerKernelCompactifiedChord fixed x y z * f z :=
  ((Lp.memLp f).mul'
    (initialHiddenKickCompactifiedChordKernel_memLpTop fixed x y hn hfrequency)).coeFn_toLp

private theorem norm_initialHiddenKickCompactifiedChordKernelWeightL2_le {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖initialHiddenKickCompactifiedChordKernelWeightL2 fixed x y hn hfrequency f‖ ≤ ‖f‖ := by
  calc
    ‖initialHiddenKickCompactifiedChordKernelWeightL2 fixed x y hn hfrequency f‖ ≤
        ‖(1 : ℝ) • f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [
        initialHiddenKickCompactifiedChordKernelWeightL2_coeFn_ae
          fixed x y hn hfrequency f,
        Lp.coeFn_smul (1 : ℝ) f] with z hweight hone
      rw [hweight, hone]
      simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] using
        (mul_le_mul_of_nonneg_right
          (abs_innerKernelCompactifiedChord_le_one fixed hn hfrequency x y z)
          (abs_nonneg (f z)))
    _ = ‖f‖ := by rw [norm_smul]; norm_num

private theorem inner_initialHiddenKickCompactifiedChordKernelWeightL2_eq_integral {n r : ℕ}
    (fixed : FixedParameters n r) (x y : ℝ) (hn : 0 < n)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (f g : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ f (initialHiddenKickCompactifiedChordKernelWeightL2 fixed x y hn hfrequency g) =
      ∫ z, f z * g z * innerKernelCompactifiedChord fixed x y z
        ∂normalizedIntervalMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [
    initialHiddenKickCompactifiedChordKernelWeightL2_coeFn_ae fixed x y hn hfrequency g] with
      z hweight
  rw [hweight, Real.inner_apply]
  ring

private theorem integrable_initialOutput_mul_initialHiddenResponse_mul_compactifiedChord
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y : ℝ) (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (i : Fin r) (a b : Fin n → ℝ) :
    Integrable (fun z ↦ initialOutputAmplitudeL2LinearMap e a z *
      initialHiddenResponseL2LinearMap e i b z * innerKernelCompactifiedChord fixed x y z)
      normalizedIntervalMeasure := by
  let weighted := initialHiddenKickCompactifiedChordKernelWeightL2 fixed x y hn hfrequency
    (initialHiddenResponseL2LinearMap e i b)
  have hproduct : Integrable (fun z ↦ initialOutputAmplitudeL2LinearMap e a z * weighted z)
      normalizedIntervalMeasure :=
    (Lp.memLp (initialOutputAmplitudeL2LinearMap e a)).integrable_mul (Lp.memLp weighted)
  refine hproduct.congr ?_
  filter_upwards [
    initialHiddenKickCompactifiedChordKernelWeightL2_coeFn_ae
      fixed x y hn hfrequency (initialHiddenResponseL2LinearMap e i b)] with z hweighted
  rw [hweighted]
  ring

private theorem initialHiddenKickCompactifiedChordQuadraticRemainder_eq_l2_integral
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y : ℝ) (i : Fin r) (a : Fin n → ℝ) :
    initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a =
      ∫ z, initialOutputAmplitudeL2LinearMap e a z *
        initialHiddenResponseL2LinearMap e i a z * innerKernelCompactifiedChord fixed x y z
        ∂normalizedIntervalMeasure := by
  let zeroTarget : ℝ → ℝ := fun _ ↦ initialOutputBiasFromEnvironment e
  have hscore := initialHiddenKickScore_eq_amplitude_linear_add_quadratic_of_continuous
    e zeroTarget a (innerKernelCompactifiedChord fixed x y) i
    (by simpa only [zeroTarget] using
      (continuous_const : Continuous fun _ : ℝ ↦ initialOutputBiasFromEnvironment e))
    (continuous_innerKernelCompactifiedChord_right fixed x y)
  have hdirect : initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a =
      ∫ z, initialOutputAmplitudeLinearMap e z a * initialHiddenResponseLinearMap e i z a *
        innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure := by
    simpa only [initialHiddenKickCompactifiedChordQuadraticRemainder,
      initialHiddenKickQuadraticRemainder, initialHiddenKickScore,
      initialHiddenKickScoreLinearCoefficient, initialResidualOffset, zeroTarget, sub_self,
      zero_mul, zero_add, mul_zero, integral_zero, Finset.sum_const_zero] using
      hscore.symm
  calc
    initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a =
        ∫ z, initialOutputAmplitudeLinearMap e z a * initialHiddenResponseLinearMap e i z a *
          innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure := hdirect
    _ = ∫ z, initialOutputAmplitudeL2LinearMap e a z *
          initialHiddenResponseL2LinearMap e i a z * innerKernelCompactifiedChord fixed x y z
          ∂normalizedIntervalMeasure := by
      apply integral_congr_ae
      filter_upwards [initialOutputAmplitudeL2LinearMap_coeFn_ae e a,
        initialHiddenResponseL2LinearMap_coeFn_ae e i a] with z hout hresponse
      rw [hout, hresponse]

private theorem initialHiddenKickCompactifiedChordQuadraticRemainder_add_sub_eq_three_l2_integrals
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y : ℝ) (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (i : Fin r) (a b : Fin n → ℝ) :
    initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i (a + b) -
        initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i a =
      (∫ z, initialOutputAmplitudeL2LinearMap e a z * initialHiddenResponseL2LinearMap e i b z *
          innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) +
        (∫ z, initialOutputAmplitudeL2LinearMap e b z *
          initialHiddenResponseL2LinearMap e i a z *
          innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) +
          ∫ z, initialOutputAmplitudeL2LinearMap e b z *
            initialHiddenResponseL2LinearMap e i b z *
            innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure := by
  have hfull := integrable_initialOutput_mul_initialHiddenResponse_mul_compactifiedChord
    e fixed x y hn hfrequency i (a + b) (a + b)
  have hhigh := integrable_initialOutput_mul_initialHiddenResponse_mul_compactifiedChord
    e fixed x y hn hfrequency i a a
  have hab := integrable_initialOutput_mul_initialHiddenResponse_mul_compactifiedChord
    e fixed x y hn hfrequency i a b
  have hba := integrable_initialOutput_mul_initialHiddenResponse_mul_compactifiedChord
    e fixed x y hn hfrequency i b a
  have hbb := integrable_initialOutput_mul_initialHiddenResponse_mul_compactifiedChord
    e fixed x y hn hfrequency i b b
  rw [initialHiddenKickCompactifiedChordQuadraticRemainder_eq_l2_integral,
    initialHiddenKickCompactifiedChordQuadraticRemainder_eq_l2_integral,
    ← integral_sub hfull hhigh]
  rw [(initialOutputAmplitudeL2LinearMap e).map_add,
    (initialHiddenResponseL2LinearMap e i).map_add]
  have hpointwise :
      (fun z ↦ ((initialOutputAmplitudeL2LinearMap e a + initialOutputAmplitudeL2LinearMap e b) z) *
          ((initialHiddenResponseL2LinearMap e i a + initialHiddenResponseL2LinearMap e i b) z) *
            innerKernelCompactifiedChord fixed x y z -
          initialOutputAmplitudeL2LinearMap e a z * initialHiddenResponseL2LinearMap e i a z *
            innerKernelCompactifiedChord fixed x y z) =ᵐ[normalizedIntervalMeasure]
        fun z ↦ initialOutputAmplitudeL2LinearMap e a z * initialHiddenResponseL2LinearMap e i b z *
            innerKernelCompactifiedChord fixed x y z +
          initialOutputAmplitudeL2LinearMap e b z * initialHiddenResponseL2LinearMap e i a z *
            innerKernelCompactifiedChord fixed x y z +
          initialOutputAmplitudeL2LinearMap e b z * initialHiddenResponseL2LinearMap e i b z *
            innerKernelCompactifiedChord fixed x y z := by
    filter_upwards [
      Lp.coeFn_add (initialOutputAmplitudeL2LinearMap e a)
        (initialOutputAmplitudeL2LinearMap e b),
      Lp.coeFn_add (initialHiddenResponseL2LinearMap e i a)
        (initialHiddenResponseL2LinearMap e i b)] with z hout hresponse
    rw [hout, hresponse, Pi.add_apply, Pi.add_apply]
    ring
  calc
    (∫ z, ((initialOutputAmplitudeL2LinearMap e a + initialOutputAmplitudeL2LinearMap e b) z) *
        ((initialHiddenResponseL2LinearMap e i a + initialHiddenResponseL2LinearMap e i b) z) *
        innerKernelCompactifiedChord fixed x y z -
        initialOutputAmplitudeL2LinearMap e a z * initialHiddenResponseL2LinearMap e i a z *
        innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) =
      ∫ z, initialOutputAmplitudeL2LinearMap e a z * initialHiddenResponseL2LinearMap e i b z *
          innerKernelCompactifiedChord fixed x y z +
        initialOutputAmplitudeL2LinearMap e b z * initialHiddenResponseL2LinearMap e i a z *
          innerKernelCompactifiedChord fixed x y z +
        initialOutputAmplitudeL2LinearMap e b z * initialHiddenResponseL2LinearMap e i b z *
          innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure :=
      integral_congr_ae hpointwise
    _ = _ := by
      have hsum :
          (fun z ↦ initialOutputAmplitudeL2LinearMap e a z *
              initialHiddenResponseL2LinearMap e i b z *
              innerKernelCompactifiedChord fixed x y z +
            initialOutputAmplitudeL2LinearMap e b z *
              initialHiddenResponseL2LinearMap e i a z *
              innerKernelCompactifiedChord fixed x y z +
            initialOutputAmplitudeL2LinearMap e b z *
              initialHiddenResponseL2LinearMap e i b z *
              innerKernelCompactifiedChord fixed x y z) =
          (fun z ↦ initialOutputAmplitudeL2LinearMap e a z *
              initialHiddenResponseL2LinearMap e i b z *
              innerKernelCompactifiedChord fixed x y z) +
            ((fun z ↦ initialOutputAmplitudeL2LinearMap e b z *
                initialHiddenResponseL2LinearMap e i a z *
                innerKernelCompactifiedChord fixed x y z) +
              fun z ↦ initialOutputAmplitudeL2LinearMap e b z *
                initialHiddenResponseL2LinearMap e i b z *
                innerKernelCompactifiedChord fixed x y z) := by
        funext z
        simp only [Pi.add_apply]
        ring
      rw [hsum]
      convert integral_add hab (hba.add hbb) using 1
      · apply integral_congr_ae
        filter_upwards [] with z
        simp only [Pi.add_apply]
      · calc
          _ = (∫ z, initialOutputAmplitudeL2LinearMap e a z *
                initialHiddenResponseL2LinearMap e i b z *
                innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) +
              ((∫ z, initialOutputAmplitudeL2LinearMap e b z *
                initialHiddenResponseL2LinearMap e i a z *
                innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) +
                ∫ z, initialOutputAmplitudeL2LinearMap e b z *
                initialHiddenResponseL2LinearMap e i b z *
                innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) := by ring
          _ = _ := by
            congr 1
            symm
            simpa only [Pi.add_apply] using (integral_add hba hbb)

private theorem abs_integral_initialOutput_mul_initialHiddenResponse_mul_compactifiedChord_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (fixed : FixedParameters n r)
    (x y : ℝ) (hn : 0 < n) (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1)
    (i : Fin r) (a b : Fin n → ℝ) :
    |∫ z, initialOutputAmplitudeL2LinearMap e a z * initialHiddenResponseL2LinearMap e i b z *
        innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure| ≤
      ‖initialOutputAmplitudeL2LinearMap e a‖ * ‖initialHiddenResponseL2LinearMap e i b‖ := by
  rw [← inner_initialHiddenKickCompactifiedChordKernelWeightL2_eq_integral
    fixed x y hn hfrequency]
  calc
    |inner ℝ (initialOutputAmplitudeL2LinearMap e a)
        (initialHiddenKickCompactifiedChordKernelWeightL2 fixed x y hn hfrequency
          (initialHiddenResponseL2LinearMap e i b))| ≤
        ‖initialOutputAmplitudeL2LinearMap e a‖ *
          ‖initialHiddenKickCompactifiedChordKernelWeightL2 fixed x y hn hfrequency
            (initialHiddenResponseL2LinearMap e i b)‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖initialOutputAmplitudeL2LinearMap e a‖ * ‖initialHiddenResponseL2LinearMap e i b‖ :=
      mul_le_mul_of_nonneg_left
        (norm_initialHiddenKickCompactifiedChordKernelWeightL2_le fixed x y hn hfrequency _)
        (norm_nonneg _)

/-- The compactified quadratic complement is controlled by the existing
source-field `L²` high and complement radii, with no coefficient `ell¹` loss. -/
theorem abs_initialHiddenKickCompactifiedChordQuadraticRemainder_add_sub_le_of_sourceL2_bounds
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r)
    (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (aHigh aComplement : Fin n → ℝ) (H E : ℝ)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aHigh))‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))‖ ≤ E) :
    |initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i (aHigh + aComplement) -
        initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i aHigh| ≤
      E * (2 * H + E) := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans
    (norm_initialOutputAmplitudeL2LinearMap_le_of_source_bound (Nat.ne_of_gt hn) e aHigh H hH)
  have hE0 : 0 ≤ E := (norm_nonneg _).trans
    (norm_initialOutputAmplitudeL2LinearMap_le_of_source_bound
      (Nat.ne_of_gt hn) e aComplement E hE)
  have houtputHigh := norm_initialOutputAmplitudeL2LinearMap_le_of_source_bound
    (Nat.ne_of_gt hn) e aHigh H hH
  have hresponseHigh := norm_initialHiddenResponseL2LinearMap_le_of_source_bound
    (Nat.ne_of_gt hn) e aHigh i H hH
  have houtputComplement := norm_initialOutputAmplitudeL2LinearMap_le_of_source_bound
    (Nat.ne_of_gt hn) e aComplement E hE
  have hresponseComplement := norm_initialHiddenResponseL2LinearMap_le_of_source_bound
    (Nat.ne_of_gt hn) e aComplement i E hE
  have hterm1 := abs_integral_initialOutput_mul_initialHiddenResponse_mul_compactifiedChord_le
    e fixed x y hn hfrequency i aHigh aComplement
  have hterm2 := abs_integral_initialOutput_mul_initialHiddenResponse_mul_compactifiedChord_le
    e fixed x y hn hfrequency i aComplement aHigh
  have hterm3 := abs_integral_initialOutput_mul_initialHiddenResponse_mul_compactifiedChord_le
    e fixed x y hn hfrequency i aComplement aComplement
  have hbound1 :
      |∫ z, initialOutputAmplitudeL2LinearMap e aHigh z *
          initialHiddenResponseL2LinearMap e i aComplement z *
          innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure| ≤ H * E :=
    hterm1.trans <| by
      calc
        ‖initialOutputAmplitudeL2LinearMap e aHigh‖ *
            ‖initialHiddenResponseL2LinearMap e i aComplement‖ ≤
            H * ‖initialHiddenResponseL2LinearMap e i aComplement‖ :=
          mul_le_mul_of_nonneg_right houtputHigh (norm_nonneg _)
        _ ≤ H * E := mul_le_mul_of_nonneg_left hresponseComplement hH0
  have hbound2 :
      |∫ z, initialOutputAmplitudeL2LinearMap e aComplement z *
          initialHiddenResponseL2LinearMap e i aHigh z *
          innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure| ≤ E * H :=
    hterm2.trans <| by
      calc
        ‖initialOutputAmplitudeL2LinearMap e aComplement‖ *
            ‖initialHiddenResponseL2LinearMap e i aHigh‖ ≤
            E * ‖initialHiddenResponseL2LinearMap e i aHigh‖ :=
          mul_le_mul_of_nonneg_right houtputComplement (norm_nonneg _)
        _ ≤ E * H := mul_le_mul_of_nonneg_left hresponseHigh hE0
  have hbound3 :
      |∫ z, initialOutputAmplitudeL2LinearMap e aComplement z *
          initialHiddenResponseL2LinearMap e i aComplement z *
          innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure| ≤ E * E :=
    hterm3.trans <| by
      calc
        ‖initialOutputAmplitudeL2LinearMap e aComplement‖ *
            ‖initialHiddenResponseL2LinearMap e i aComplement‖ ≤
            E * ‖initialHiddenResponseL2LinearMap e i aComplement‖ :=
          mul_le_mul_of_nonneg_right houtputComplement (norm_nonneg _)
        _ ≤ E * E := mul_le_mul_of_nonneg_left hresponseComplement hE0
  rw [initialHiddenKickCompactifiedChordQuadraticRemainder_add_sub_eq_three_l2_integrals
    e fixed x y hn hfrequency i aHigh aComplement]
  calc
    |(∫ z, initialOutputAmplitudeL2LinearMap e aHigh z *
          initialHiddenResponseL2LinearMap e i aComplement z *
          innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) +
        (∫ z, initialOutputAmplitudeL2LinearMap e aComplement z *
          initialHiddenResponseL2LinearMap e i aHigh z *
          innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) +
          ∫ z, initialOutputAmplitudeL2LinearMap e aComplement z *
            initialHiddenResponseL2LinearMap e i aComplement z *
            innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure| ≤
        |∫ z, initialOutputAmplitudeL2LinearMap e aHigh z *
            initialHiddenResponseL2LinearMap e i aComplement z *
            innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure| +
          |∫ z, initialOutputAmplitudeL2LinearMap e aComplement z *
            initialHiddenResponseL2LinearMap e i aHigh z *
            innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure| +
            |∫ z, initialOutputAmplitudeL2LinearMap e aComplement z *
              initialHiddenResponseL2LinearMap e i aComplement z *
              innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure| := by
      calc
        |(∫ z, initialOutputAmplitudeL2LinearMap e aHigh z *
              initialHiddenResponseL2LinearMap e i aComplement z *
              innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) +
            (∫ z, initialOutputAmplitudeL2LinearMap e aComplement z *
              initialHiddenResponseL2LinearMap e i aHigh z *
              innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) +
              ∫ z, initialOutputAmplitudeL2LinearMap e aComplement z *
                initialHiddenResponseL2LinearMap e i aComplement z *
                innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure| ≤
            |(∫ z, initialOutputAmplitudeL2LinearMap e aHigh z *
                initialHiddenResponseL2LinearMap e i aComplement z *
                innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure) +
              (∫ z, initialOutputAmplitudeL2LinearMap e aComplement z *
                initialHiddenResponseL2LinearMap e i aHigh z *
                innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure)| +
              |∫ z, initialOutputAmplitudeL2LinearMap e aComplement z *
                initialHiddenResponseL2LinearMap e i aComplement z *
                innerKernelCompactifiedChord fixed x y z ∂normalizedIntervalMeasure| :=
          abs_add_le _ _
        _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ H * E + E * H + E * E := by linarith
    _ = E * (2 * H + E) := by ring

/-- The complete compactified-score complement is source-`L²` stable at the
unit-kernel scale.  This removes the artificial coefficient `ell¹` tail from
the `C⁰` comparison, while asserting no derivative or stopped-path estimate. -/
theorem abs_initialHiddenKickCompactifiedChordScore_add_sub_le_of_sourceL2_bounds
    {n r : ℕ} (hn : 0 < n) (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x y : ℝ)
    (hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1) (i : Fin r)
    (aHigh aComplement : Fin n → ℝ) (D H E : ℝ) (htarget : Continuous target)
    (hD : ‖initialResidualOffsetL2 e target htarget‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aHigh))‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))‖ ≤ E) :
    |initialHiddenKickCompactifiedChordScore e target (aHigh + aComplement) fixed x y i -
        initialHiddenKickCompactifiedChordScore e target aHigh fixed x y i| ≤
      E * (D + 2 * H + E) := by
  rw [initialHiddenKickCompactifiedChordScore_add_sub_eq_sourceLinear_add_remainderDifference
    (Nat.ne_of_gt hn) e target fixed x y i aHigh aComplement htarget]
  have hlinear := abs_sourceAmplitudeHiddenResponseSectionPostcompose_compactified_le
    e target fixed x y htarget hn hfrequency i
    (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))) D E hD hE
  have hquadratic :=
    abs_initialHiddenKickCompactifiedChordQuadraticRemainder_add_sub_le_of_sourceL2_bounds
      hn e fixed x y hfrequency i aHigh aComplement H E hH hE
  calc
    |sourceAmplitudeHiddenResponseSectionPostcompose i
        (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement))) +
        (initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i
          (aHigh + aComplement) -
          initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i aHigh)| ≤
        |sourceAmplitudeHiddenResponseSectionPostcompose i
          (initialHiddenKickResidualWeightedCompactifiedChordSectionL2 e target fixed x y htarget)
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
            ((EuclideanSpace.equiv (Fin n) ℝ).symm (Real.sqrt (n : ℝ) • aComplement)))| +
          |initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i
            (aHigh + aComplement) -
            initialHiddenKickCompactifiedChordQuadraticRemainder e fixed x y i aHigh| :=
      abs_add_le _ _
    _ ≤ D * E + E * (2 * H + E) := add_le_add hlinear hquadratic
    _ = E * (D + 2 * H + E) := by ring

end

end MMNNTrain
