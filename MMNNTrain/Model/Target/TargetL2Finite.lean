import MMNNTrain.Model.Target.TargetL2Subspace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
The genuinely finite target space used by the population parametrix.

The manuscript later has to prove that the population covariance nearly
inverts this space.  This module deliberately proves only the deterministic
linear-algebra preparation: its two concrete generators, dimension bound,
and orthogonal projector in normalized `L²`.  In particular, none of the
covariance, profile, or ridge claims is assumed here.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The two displayed generators of the manuscript target space, indexed by
`Fin 2` so Mathlib supplies their finite-range dimension bound directly. -/
def targetL2Generators (target : RealTrigPolynomial) :
    Fin 2 → Lp ℝ 2 normalizedIntervalMeasure :=
  fun i => if i = 0 then oneL2 else target.evalL2

/-- The range of the finite generator family is exactly the two displayed
target generators. -/
theorem range_targetL2Generators (target : RealTrigPolynomial) :
    Set.range target.targetL2Generators = {oneL2, target.evalL2} := by
  ext f
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [targetL2Generators]
  · intro hf
    rcases hf with rfl | rfl
    · exact ⟨0, by simp [targetL2Generators]⟩
    · exact ⟨1, by simp [targetL2Generators]⟩

/-- The two-generator definition of the target space is exactly the span of
the finite generator family. -/
theorem targetL2Subspace_eq_span_range (target : RealTrigPolynomial) :
    target.targetL2Subspace =
      Submodule.span ℝ (Set.range target.targetL2Generators) := by
  unfold targetL2Subspace
  rw [range_targetL2Generators]

/-- The target space has no more than its two advertised dimensions, including
the degenerate case where the target happens to be constant. -/
theorem finiteDimensional_targetL2Subspace (target : RealTrigPolynomial) :
    FiniteDimensional ℝ target.targetL2Subspace := by
  rw [targetL2Subspace_eq_span_range]
  exact FiniteDimensional.span_of_finite ℝ
    (Set.finite_range target.targetL2Generators)

/-- A dimension bound for the deterministic target space.  No independence
of `1` and `g` is needed. -/
theorem finrank_targetL2Subspace_le (target : RealTrigPolynomial) :
    Module.finrank ℝ target.targetL2Subspace ≤ 2 := by
  rw [targetL2Subspace_eq_span_range]
  change (Set.range target.targetL2Generators).finrank ℝ ≤ 2
  simpa using finrank_range_le_card target.targetL2Generators

/-- Orthogonal projection from normalized `L²` onto the actual two-generator
target space.  This is only a finite-dimensional projector, not a covariance
parametrix. -/
noncomputable def targetL2Projection (target : RealTrigPolynomial) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] target.targetL2Subspace := by
  letI : FiniteDimensional ℝ target.targetL2Subspace :=
    finiteDimensional_targetL2Subspace target
  letI : CompleteSpace target.targetL2Subspace :=
    FiniteDimensional.complete ℝ target.targetL2Subspace
  exact target.targetL2Subspace.orthogonalProjectionOnto

/-- The target projector as an endomorphism of normalized `L²`. -/
noncomputable def targetL2StarProjection (target : RealTrigPolynomial) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ]
      Lp ℝ 2 normalizedIntervalMeasure := by
  letI : FiniteDimensional ℝ target.targetL2Subspace :=
    finiteDimensional_targetL2Subspace target
  letI : CompleteSpace target.targetL2Subspace :=
    FiniteDimensional.complete ℝ target.targetL2Subspace
  exact target.targetL2Subspace.starProjection

/-- The endomorphism form of the target projector is the coercion of its
subtype-valued form. -/
theorem targetL2StarProjection_apply (target : RealTrigPolynomial)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    target.targetL2StarProjection f =
      (target.targetL2Projection f : Lp ℝ 2 normalizedIntervalMeasure) := by
  rfl

/-- The concrete target-space orthogonal projector is contractive in normalized `L²`. -/
theorem norm_targetL2StarProjection_apply_le (target : RealTrigPolynomial)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    ‖target.targetL2StarProjection f‖ ≤ ‖f‖ := by
  let _ : FiniteDimensional ℝ target.targetL2Subspace :=
    finiteDimensional_targetL2Subspace target
  let _ : CompleteSpace target.targetL2Subspace :=
    FiniteDimensional.complete ℝ target.targetL2Subspace
  change ‖target.targetL2Subspace.starProjection f‖ ≤ ‖f‖
  exact target.targetL2Subspace.norm_starProjection_apply_le f

/-- The range of the concrete target projector is exactly the target space. -/
theorem range_targetL2StarProjection (target : RealTrigPolynomial) :
    LinearMap.range target.targetL2StarProjection.toLinearMap =
      target.targetL2Subspace := by
  let _ : FiniteDimensional ℝ target.targetL2Subspace :=
    finiteDimensional_targetL2Subspace target
  let _ : CompleteSpace target.targetL2Subspace :=
    FiniteDimensional.complete ℝ target.targetL2Subspace
  exact Submodule.range_starProjection target.targetL2Subspace

/-- The target projector fixes precisely the elements of the target space. -/
theorem targetL2StarProjection_eq_self_iff (target : RealTrigPolynomial)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    target.targetL2StarProjection f = f ↔ f ∈ target.targetL2Subspace := by
  let _ : FiniteDimensional ℝ target.targetL2Subspace :=
    finiteDimensional_targetL2Subspace target
  let _ : CompleteSpace target.targetL2Subspace :=
    FiniteDimensional.complete ℝ target.targetL2Subspace
  exact Submodule.starProjection_eq_self_iff

/-- The target generator is unchanged by the finite target-space projector. -/
theorem targetL2StarProjection_evalL2 (target : RealTrigPolynomial) :
    target.targetL2StarProjection target.evalL2 = target.evalL2 :=
  (target.targetL2StarProjection_eq_self_iff target.evalL2).mpr
    target.evalL2_mem_targetL2Subspace

/-- The constant generator is unchanged by the finite target-space projector. -/
theorem targetL2StarProjection_oneL2 (target : RealTrigPolynomial) :
    target.targetL2StarProjection oneL2 = oneL2 :=
  (target.targetL2StarProjection_eq_self_iff oneL2).mpr
    target.oneL2_mem_targetL2Subspace

end RealTrigPolynomial

end

end MMNNTrain
