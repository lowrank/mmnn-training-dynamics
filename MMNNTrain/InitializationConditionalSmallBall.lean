import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.HasCondDistrib

/-!
The measure-theoretic handoff in the conditional first-kick small-ball route.

The analytic argument must separately establish the fiberwise bound (from a
finite-dimensional Gaussian covariance lower bound).  This file only shows
that such a bound, valid after conditioning on the non-amplitude environment,
integrates to the joint bad-event probability.  It deliberately does not
assert a covariance margin or an adaptive shell estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- A uniform conditional small-ball estimate transfers from the fibers of a
Markov kernel to the corresponding joint event. -/
theorem measure_compProd_bad_event_le_of_ae_fiber_bound
    {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]
    (mu : Measure E) (kappa : Kernel E A) [IsProbabilityMeasure mu]
    [IsMarkovKernel kappa] {bad : Set (E × A)} (hbad : MeasurableSet bad)
    (p : ENNReal)
    (hfiber : ∀ᵐ e ∂mu, kappa e (Prod.mk e ⁻¹' bad) ≤ p) :
    (mu ⊗ₘ kappa) bad ≤ p := by
  rw [Measure.compProd_apply hbad]
  exact lintegral_le_const hfiber

/-- The preceding fiber estimate applies directly to any random pair with a
specified conditional distribution.  In the first-kick application,
`environment` is the exposed non-amplitude block and `response` must be a
separately constructed surrogate amplitude field. -/
theorem measure_bad_event_le_of_hasCondDistrib
    {Omega E A : Type*} [MeasurableSpace Omega] [MeasurableSpace E]
    [MeasurableSpace A] (P : Measure Omega) [IsProbabilityMeasure P]
    {environment : Omega → E} {response : Omega → A} (kappa : Kernel E A)
    [IsMarkovKernel kappa]
    (hconditional : HasCondDistrib response environment kappa P)
    {bad : Set (E × A)} (hbad : MeasurableSet bad) (p : ENNReal)
    (hfiber : ∀ᵐ e ∂P.map environment,
      kappa e (Prod.mk e ⁻¹' bad) ≤ p) :
    P {omega | (environment omega, response omega) ∈ bad} ≤ p := by
  change P ((fun omega => (environment omega, response omega)) ⁻¹' bad) ≤ p
  rw [← Measure.map_apply_of_aemeasurable hconditional.aemeasurable hbad,
    hconditional.map_eq, Measure.compProd_apply hbad]
  calc
    ∫⁻ e, kappa e (Prod.mk e ⁻¹' bad) ∂P.map environment ≤
        ∫⁻ _ : E, p ∂P.map environment := lintegral_mono_ae hfiber
    _ = p := by
      rw [lintegral_const]
      have hmap_univ : P.map environment Set.univ = 1 := by
        rw [Measure.map_apply_of_aemeasurable hconditional.aemeasurable_fst MeasurableSet.univ]
        simp
      rw [hmap_univ, mul_one]

end

end MMNNTrain
