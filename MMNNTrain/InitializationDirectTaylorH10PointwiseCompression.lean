import MMNNTrain.BoundedIntervalSobolev10Algebra
import MMNNTrain.BoundedIntervalSobolev10Embedding
import MMNNTrain.InitializationDirectTaylorH10SpectralCutoff

/-!
Pointwise `C^8` control of the direct-Taylor smooth-core compression.

The native `H^10` strict cutoff controls a finite polynomial operator. This
file identifies its concrete pointwise synthesis with its jet-valued linear
map, so the local smooth-core embedding turns the strict-complement operator
contraction into the matching pointwise derivative bound.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

theorem normalizedIntervalH10JetOfContDiff_finset_sum_mul
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ 10 (f i)) :
    normalizedIntervalH10JetOfContDiff (fun x ↦ ∑ i ∈ s, a i * f i x)
      (ContDiff.sum fun i _ ↦ contDiff_const.mul (hf i)) =
      ∑ i ∈ s, a i • normalizedIntervalH10JetOfContDiff (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change normalizedIntervalH10JetOfContDiff (0 : ℝ → ℝ) _ = 0
      exact normalizedIntervalH10JetOfContDiff_zero
  | insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      change normalizedIntervalH10JetOfContDiff
          ((fun x ↦ a i * f i x) + fun x ↦ ∑ j ∈ s, a j * f j x) _ = _
      rw [normalizedIntervalH10JetOfContDiff_add,
        normalizedIntervalH10JetOfContDiff_const_mul, ih]
      all_goals
        first
        | exact (contDiff_const.mul (hf i) :
            ContDiff ℝ 10 (fun x ↦ a i * f i x))
        | exact ContDiff.sum fun j _ ↦
            (contDiff_const.mul (hf j) : ContDiff ℝ 10 (fun x ↦ a j * f j x))

/-- The pointwise source function obtained by applying a raw amplitude vector
to the direct degree-`M` Taylor compression in one source component. -/
def sourceInitialAmplitudeDirectTaylorSynthesis {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (xi : Fin n → ℝ)
    (q : Option (Fin r)) : ℝ → ℝ :=
  fun x ↦ ∑ k, xi k * sourceInitialAmplitudeDirectTaylorColumnFunction e q k M x

/-- The direct-Taylor synthesis is globally smooth through the ten derivative
orders carried by the native smooth-core jet. -/
theorem sourceInitialAmplitudeDirectTaylorSynthesis_contDiff {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (xi : Fin n → ℝ)
    (q : Option (Fin r)) :
    ContDiff ℝ 10 (sourceInitialAmplitudeDirectTaylorSynthesis e M xi q) := by
  unfold sourceInitialAmplitudeDirectTaylorSynthesis
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul
    (sourceInitialAmplitudeDirectTaylorColumnContDiff e q k M)

/-- The smooth-core jet of the literal pointwise Taylor synthesis is exactly
the corresponding coordinate of the direct-Taylor jet-valued linear map. -/
theorem sourceInitialAmplitudeDirectTaylorSynthesis_h10Jet_eq {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (M : ℕ) (xi : Fin n → ℝ)
    (q : Option (Fin r)) :
    normalizedIntervalH10JetOfContDiff
      (sourceInitialAmplitudeDirectTaylorSynthesis e M xi q)
      (sourceInitialAmplitudeDirectTaylorSynthesis_contDiff e M xi q) =
      (sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M xi) q := by
  have hsum := normalizedIntervalH10JetOfContDiff_finset_sum_mul
    (Finset.univ : Finset (Fin n)) xi
    (fun k ↦ sourceInitialAmplitudeDirectTaylorColumnFunction e q k M)
    (fun k ↦ sourceInitialAmplitudeDirectTaylorColumnContDiff e q k M)
  rw [sourceInitialAmplitudeDirectTaylorH10JetLinearMap_apply]
  simp only [sourceInitialAmplitudeDirectTaylorH10JetFieldColumn]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change normalizedIntervalH10JetOfContDiff
      (fun x ↦ ∑ k, xi k * sourceInitialAmplitudeDirectTaylorColumnFunction e q k M x)
      (sourceInitialAmplitudeDirectTaylorSynthesis_contDiff e M xi q) =
    ∑ k, xi k • sourceInitialAmplitudeDirectTaylorColumnH10Jet e q k M
  simpa only [sourceInitialAmplitudeDirectTaylorSynthesis,
    sourceInitialAmplitudeDirectTaylorColumnH10Jet] using hsum

/-- Every direct-Taylor synthesis derivative through order eight is bounded
by three times the norm of its coordinate in the native smooth-core field. -/
theorem norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorSynthesis_le_three_mul
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (xi : Fin n → ℝ)
    (q : Option (Fin r)) (j : Fin 9) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv j.1 (sourceInitialAmplitudeDirectTaylorSynthesis e M xi q) x‖ ≤
      3 * ‖(sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M xi) q‖ := by
  simpa only [normalizedIntervalH10Norm,
    sourceInitialAmplitudeDirectTaylorSynthesis_h10Jet_eq] using
    (norm_iteratedDeriv_le_three_mul_normalizedIntervalH10Norm
      (sourceInitialAmplitudeDirectTaylorSynthesis e M xi q)
      (sourceInitialAmplitudeDirectTaylorSynthesis_contDiff e M xi q) j hx)

/-- Uniformizing over the finite output/response components costs nothing:
the coordinate norm is bounded by the full native smooth-core field norm. -/
theorem norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorSynthesis_le_three_mul_field
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (xi : Fin n → ℝ)
    (q : Option (Fin r)) (j : Fin 9) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv j.1 (sourceInitialAmplitudeDirectTaylorSynthesis e M xi q) x‖ ≤
      3 * ‖sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M xi‖ := by
  exact (norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorSynthesis_le_three_mul
    e M xi q j hx).trans
    (mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le (sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M xi) q)
      (by norm_num))

/-- The measurable native strict complement has the pointwise derivative
contraction required by the smooth-core tail route. -/
theorem norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorSynthesis_strictHighComplement_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {tau : ℝ}
    (htau : 0 ≤ tau) (xi : InitialAmplitudeEuclideanSpace n)
    (q : Option (Fin r)) (j : Fin 9) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv j.1
      (sourceInitialAmplitudeDirectTaylorSynthesis e M
        (EuclideanSpace.equiv (Fin n) ℝ
          ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi)) q) x‖ ≤
      3 * tau *
        ‖(sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi‖ := by
  calc
    ‖iteratedDeriv j.1
        (sourceInitialAmplitudeDirectTaylorSynthesis e M
          (EuclideanSpace.equiv (Fin n) ℝ
            ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi)) q) x‖ ≤
        3 * ‖sourceInitialAmplitudeDirectTaylorH10JetLinearMap e M
          (EuclideanSpace.equiv (Fin n) ℝ
            ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi))‖ :=
      norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorSynthesis_le_three_mul_field
        e M _ q j hx
    _ = 3 * ‖sourceInitialAmplitudeDirectTaylorH10JetEuclideanCompression e M
        ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi)‖ := by
          rfl
    _ ≤ 3 * (tau *
        ‖(sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi‖) :=
      mul_le_mul_of_nonneg_left
        (norm_sourceDirectTaylorH10Compression_strictHighComplement_le e M htau xi)
        (by norm_num)
    _ = 3 * tau *
        ‖(sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi‖ := by
      ring

end

end MMNNTrain
