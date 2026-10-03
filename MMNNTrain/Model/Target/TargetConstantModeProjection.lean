import MMNNTrain.Model.Target.TargetCenteredSpanRiesz

/-!
The degenerate centered-target case has the literal one-dimensional projector.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- Zero centered energy makes the centered target vector vanish in normalized
source `L²`. -/
theorem centeredTargetL2_eq_zero_of_centeredTargetL2Energy_eq_zero
    (target : RealTrigPolynomial) (henergy : target.centeredTargetL2Energy = 0) :
    target.centeredTargetL2 = 0 := by
  apply norm_eq_zero.mp
  have hnorm : ‖target.centeredTargetL2‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact henergy
  nlinarith [sq_nonneg ‖target.centeredTargetL2‖]

/-- If the centered target vanishes, the manuscript target space is exactly
the span of the constant source function. -/
theorem targetL2Subspace_eq_span_oneL2_of_centeredTargetL2Energy_eq_zero
    (target : RealTrigPolynomial) (henergy : target.centeredTargetL2Energy = 0) :
    target.targetL2Subspace = Submodule.span ℝ {oneL2} := by
  rw [targetL2Subspace_eq_span_oneL2_centeredTargetL2,
    target.centeredTargetL2_eq_zero_of_centeredTargetL2Energy_eq_zero henergy]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.mem_span_singleton_self oneL2
    · simp
  · apply Submodule.span_mono
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    simp

/-- In the constant-target case, the target-space projector is the ordinary
Hilbert projection onto `oneL2`. -/
theorem targetL2StarProjection_eq_constantModeProjection_of_centeredTargetL2Energy_eq_zero
    (target : RealTrigPolynomial) (henergy : target.centeredTargetL2Energy = 0)
    (f : Lp ℝ 2 normalizedIntervalMeasure) :
    target.targetL2StarProjection f = (inner ℝ f oneL2) • oneL2 := by
  let _ : FiniteDimensional ℝ target.targetL2Subspace :=
    target.finiteDimensional_targetL2Subspace
  let _ : CompleteSpace target.targetL2Subspace :=
    FiniteDimensional.complete ℝ target.targetL2Subspace
  change target.targetL2Subspace.starProjection f = _
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.smul_mem _ _ target.oneL2_mem_targetL2Subspace
  · intro w hw
    rw [target.targetL2Subspace_eq_span_oneL2_of_centeredTargetL2Energy_eq_zero
      henergy] at hw
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    rw [← hc, inner_smul_right, inner_sub_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [inner_oneL2_self_eq_one]
    ring

end RealTrigPolynomial

end

end MMNNTrain
