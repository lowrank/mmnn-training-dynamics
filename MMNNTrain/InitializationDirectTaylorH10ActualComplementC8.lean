import MMNNTrain.InitializationDirectTaylorH10PointwiseCompression
import MMNNTrain.InitializationDirectTaylorH10PointwiseTail

/-!
The actual direct-Taylor source complement in pointwise `C^8` geometry.

The literal source synthesis is the direct Taylor synthesis plus its exact
Taylor remainder. Combining their native pointwise estimates gives the
deterministic strict-complement bound needed before any conditional Gaussian
tail or compactified-score comparison.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The standardized literal output/response source synthesis in one
component, represented pointwise on the source interval. -/
def sourceInitialAmplitudeActualSynthesis {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (xi : Fin n → ℝ)
    (q : Option (Fin r)) : ℝ → ℝ :=
  fun x ↦ ∑ k, xi k * (Real.sqrt (n : ℝ))⁻¹ *
    initialAmplitudeDirectTaylorColumnSourceFunction e q k x

/-- The literal source is exactly its direct Taylor polynomial synthesis plus
the direct-Taylor remainder synthesis. -/
theorem sourceInitialAmplitudeActualSynthesis_eq_directTaylor_add_remainder
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (xi : Fin n → ℝ)
    (q : Option (Fin r)) :
    sourceInitialAmplitudeActualSynthesis e xi q =
      sourceInitialAmplitudeDirectTaylorSynthesis e M xi q +
        sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M xi q := by
  funext x
  unfold sourceInitialAmplitudeActualSynthesis
    sourceInitialAmplitudeDirectTaylorSynthesis
    sourceInitialAmplitudeDirectTaylorRemainderSynthesis
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  cases q <;>
      simp only [sourceInitialAmplitudeDirectTaylorColumnFunction,
      sourceInitialAmplitudeDirectTaylorRemainderFunction,
      initialAmplitudeDirectTaylorRemainderFunction,
      initialAmplitudeDirectTaylorColumnSourceFunction,
      initialAmplitudeDirectTaylorColumnPolynomial, Pi.sub_apply] <;>
    ring

/-- The amplitude-weighted direct-Taylor remainder synthesis is globally
smooth through the derivative orders used by the local Sobolev embedding. -/
theorem sourceInitialAmplitudeDirectTaylorRemainderSynthesis_contDiff
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) (hM : 10 ≤ M)
    (xi : Fin n → ℝ) (q : Option (Fin r)) :
    ContDiff ℝ 10 (sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M xi q) := by
  unfold sourceInitialAmplitudeDirectTaylorRemainderSynthesis
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul
    (sourceInitialAmplitudeDirectTaylorRemainderContDiff
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 q k M hM)

/-- The actual source field on the native strict complement has a literal
pointwise derivative-through-order-eight envelope: a small direct-Taylor
part plus the Hilbert--Schmidt Taylor remainder. -/
theorem norm_iteratedDeriv_sourceInitialAmplitudeActualSynthesis_strictHighComplement_le
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {tau : ℝ}
    (hM : 10 ≤ M) (htau : 0 ≤ tau) (xi : InitialAmplitudeEuclideanSpace n)
    (q : Option (Fin r)) (j : Fin 9) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDeriv j.1
      (sourceInitialAmplitudeActualSynthesis e
        (EuclideanSpace.equiv (Fin n) ℝ
          ((sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi)) q) x‖ ≤
      (3 * tau + 3 * sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm
        e M hM) *
        ‖(sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi‖ := by
  let Qxi :=
    (sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi
  let rawXi : Fin n → ℝ := EuclideanSpace.equiv (Fin n) ℝ Qxi
  have hrawNorm : √(∑ k, rawXi k ^ 2) = ‖Qxi‖ := by
    have hsq : (∑ k, rawXi k ^ 2) = ‖Qxi‖ ^ 2 := by
      dsimp [rawXi]
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hdirect : ‖iteratedDeriv j.1
      (sourceInitialAmplitudeDirectTaylorSynthesis e M rawXi q) x‖ ≤
      3 * tau * ‖Qxi‖ := by
    simpa only [Qxi, rawXi] using
      (norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorSynthesis_strictHighComplement_le
        e M htau xi q j hx)
  have hremainder : ‖iteratedDeriv j.1
      (sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M rawXi q) x‖ ≤
      ‖Qxi‖ *
        (3 * sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) := by
    rw [← hrawNorm]
    exact norm_iteratedDeriv_sourceInitialAmplitudeDirectTaylorRemainderSynthesis_le_three_mul
      e M hM rawXi q j hx
  rw [show sourceInitialAmplitudeActualSynthesis e rawXi q =
      sourceInitialAmplitudeDirectTaylorSynthesis e M rawXi q +
        sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M rawXi q by
        exact sourceInitialAmplitudeActualSynthesis_eq_directTaylor_add_remainder e M rawXi q]
  rw [iteratedDeriv_add
    ((sourceInitialAmplitudeDirectTaylorSynthesis_contDiff e M rawXi q).of_le
      (by exact_mod_cast (show j.1 ≤ 10 by omega))).contDiffAt
    ((sourceInitialAmplitudeDirectTaylorRemainderSynthesis_contDiff e M hM rawXi q).of_le
      (by exact_mod_cast (show j.1 ≤ 10 by omega))).contDiffAt]
  calc
    ‖iteratedDeriv j.1 (sourceInitialAmplitudeDirectTaylorSynthesis e M rawXi q) x +
        iteratedDeriv j.1
          (sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M rawXi q) x‖ ≤
        ‖iteratedDeriv j.1 (sourceInitialAmplitudeDirectTaylorSynthesis e M rawXi q) x‖ +
          ‖iteratedDeriv j.1
            (sourceInitialAmplitudeDirectTaylorRemainderSynthesis e M rawXi q) x‖ :=
      norm_add_le _ _
    _ ≤ 3 * tau * ‖Qxi‖ +
        ‖Qxi‖ * (3 * sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm e M hM) :=
      add_le_add hdirect hremainder
    _ = (3 * tau + 3 * sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm
        e M hM) * ‖Qxi‖ := by
      ring
    _ = (3 * tau + 3 * sourceInitialAmplitudeDirectTaylorRemainderH10JetOperatorHSNorm
        e M hM) *
        ‖(sourceDirectTaylorH10StrictHighComplementMatrix e M tau).toEuclideanLin xi‖ := by
      rfl

end

end MMNNTrain
