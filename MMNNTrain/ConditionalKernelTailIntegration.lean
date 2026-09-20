import Mathlib.Probability.HasCondDistrib

/-!
Elementary transport identities for an explicitly specified conditional law.
The lemmas state only measurable-set consequences of `HasCondDistrib`; they
do not assert a tail estimate for any particular kernel.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

/-- A conditional distribution computes the measure of a simultaneous
conditioning and target event by integrating the conditional kernel over the
conditioning set. -/
theorem HasCondDistrib.measure_inter_preimage_eq_setLIntegral
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] {P : Measure Ω} [SFinite P]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ]
    (h : HasCondDistrib Y X κ P) {A : Set 𝓧} {B : Set 𝓨}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P {ω | X ω ∈ A ∧ Y ω ∈ B} =
      ∫⁻ x, κ x B ∂(P.map X).restrict A := by
  calc
    P {ω | X ω ∈ A ∧ Y ω ∈ B} =
        P {ω | (X ω, Y ω) ∈ A ×ˢ B} := by rfl
    _ = ((P.map X) ⊗ₘ κ) (A ×ˢ B) := h.measure_eq (hA.prod hB)
    _ = ∫⁻ x, κ x B ∂(P.map X).restrict A :=
      Measure.compProd_apply_prod hA hB

/-- A conditional distribution also integrates a measurable event whose fiber in the target
space is allowed to depend on the conditioning variable.  This is the transport form needed for
literal covariance and determinant events, whose threshold or defining matrix depends on the
frozen environment. -/
theorem HasCondDistrib.measure_preimage_pair_eq_lintegral
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] {P : Measure Ω} [SFinite P]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ]
    (h : HasCondDistrib Y X κ P) {E : Set (𝓧 × 𝓨)} (hE : MeasurableSet E) :
    P {ω | (X ω, Y ω) ∈ E} =
      ∫⁻ x, κ x (Prod.mk x ⁻¹' E) ∂P.map X := by
  calc
    P {ω | (X ω, Y ω) ∈ E} = ((P.map X) ⊗ₘ κ) E := h.measure_eq hE
    _ = ∫⁻ x, κ x (Prod.mk x ⁻¹' E) ∂P.map X := Measure.compProd_apply hE

/-- A uniform conditional-kernel bound on the conditioning set transports to
the corresponding simultaneous event. -/
theorem HasCondDistrib.measure_inter_preimage_le_mul
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] {P : Measure Ω} [SFinite P]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ]
    (h : HasCondDistrib Y X κ P) {A : Set 𝓧} {B : Set 𝓨}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℝ≥0∞}
    (hκ : ∀ x ∈ A, κ x B ≤ c) :
    P {ω | X ω ∈ A ∧ Y ω ∈ B} ≤ c * P.map X A := by
  calc
    P {ω | X ω ∈ A ∧ Y ω ∈ B} =
        ∫⁻ x in A, κ x B ∂P.map X :=
      HasCondDistrib.measure_inter_preimage_eq_setLIntegral h hA hB
    _ ≤ ∫⁻ _ in A, c ∂P.map X := setLIntegral_mono' hA hκ
    _ = c * P.map X A := setLIntegral_const A c

/-- The previous transport bound in the common special case of a global
conditional-kernel estimate. -/
theorem HasCondDistrib.measure_inter_preimage_le_mul_of_forall
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] {P : Measure Ω} [SFinite P]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {κ : Kernel 𝓧 𝓨} [IsSFiniteKernel κ]
    (h : HasCondDistrib Y X κ P) {A : Set 𝓧} {B : Set 𝓨}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℝ≥0∞}
    (hκ : ∀ x, κ x B ≤ c) :
    P {ω | X ω ∈ A ∧ Y ω ∈ B} ≤ c * P.map X A :=
  HasCondDistrib.measure_inter_preimage_le_mul h hA hB fun x _ => hκ x

end

end MMNNTrain
