import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticConcreteEnergyTraceCertificate
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticQuantitativeRankMargin

/-!
The literal determinant--trace--energy event for the hidden quadratic scores.

This is the finite environment event on which all three inputs to the
covariance-plus-quadratic-tail certificate are concrete: a row-Gram
determinant floor, a row-Gram trace ceiling, and a coefficient-energy-majorant
trace ceiling.  Its measurability is proved directly from the finite integral
coefficient formulae.  No probability estimate for this event is asserted
here; that is the remaining analytic concentration problem.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The simultaneous finite environment event needed by the literal hidden
quadratic covariance certificate and the trace-effective quadratic tail. -/
def sourceInitialHiddenKickQuadraticConcreteEnergyEvent
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (d T L : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target v a d ∩
    {e | (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T}) ∩
    {e | (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace ≤ L}

/-- Membership in the concrete event supplies exactly its determinant, linear
trace, and quadratic-energy trace inequalities. -/
theorem mem_sourceInitialHiddenKickQuadraticConcreteEnergyEvent_iff
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (d T L : ℝ) (e : NonAmplitudeEnvironment n r) :
    e ∈ sourceInitialHiddenKickQuadraticConcreteEnergyEvent target v a d T L ↔
      d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det ∧
        (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T ∧
          (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace ≤ L := by
  simp only [sourceInitialHiddenKickQuadraticConcreteEnergyEvent,
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent, mem_inter_iff,
    mem_setOf_eq]
  constructor
  · rintro ⟨⟨hdet, hrowTrace⟩, henergyTrace⟩
    exact ⟨hdet, hrowTrace, henergyTrace⟩
  · rintro ⟨hdet, hrowTrace, henergyTrace⟩
    exact ⟨⟨hdet, hrowTrace⟩, henergyTrace⟩

/-- A point of the concrete environment event has the prescribed literal
row-Gram determinant floor. -/
theorem sourceInitialHiddenKickQuadraticConcreteEnergyEvent_det_lower
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (d T L : ℝ) {e : NonAmplitudeEnvironment n r}
    (he : e ∈ sourceInitialHiddenKickQuadraticConcreteEnergyEvent target v a d T L) :
    d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det := by
  exact ((mem_sourceInitialHiddenKickQuadraticConcreteEnergyEvent_iff target v a d T L e).mp he).1

/-- A point of the concrete environment event has the prescribed literal
row-Gram trace ceiling. -/
theorem sourceInitialHiddenKickQuadraticConcreteEnergyEvent_rowGram_trace_le
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (d T L : ℝ) {e : NonAmplitudeEnvironment n r}
    (he : e ∈ sourceInitialHiddenKickQuadraticConcreteEnergyEvent target v a d T L) :
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T := by
  exact ((mem_sourceInitialHiddenKickQuadraticConcreteEnergyEvent_iff target v a d T L e).mp he).2.1

/-- A point of the concrete environment event has the prescribed coefficient
energy-majorant trace ceiling. -/
theorem sourceInitialHiddenKickQuadraticConcreteEnergyEvent_energy_trace_le
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (d T L : ℝ) {e : NonAmplitudeEnvironment n r}
    (he : e ∈ sourceInitialHiddenKickQuadraticConcreteEnergyEvent target v a d T L) :
    (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace ≤ L := by
  exact ((mem_sourceInitialHiddenKickQuadraticConcreteEnergyEvent_iff target v a d T L e).mp he).2.2

/-- Every entry of the literal quadratic coefficient matrix is measurable in
the non-amplitude environment. -/
theorem measurable_sourceInitialHiddenKickQuadraticCoefficientMatrix_apply
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (hv : ∀ j, Measurable (v j)) (j : Fin 5) (k l : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j k l) := by
  unfold sourceInitialHiddenKickQuadraticCoefficientMatrix
  exact measurable_initialHiddenKickScoreQuadraticCoefficient (v j) (a j) k l (hv j)

/-- The literal row-Gram trace is measurable by its finite sum-of-squares
formula. -/
theorem measurable_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Measurable target) (hv : ∀ j, Measurable (v j)) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace) := by
  have htrace :
      (fun e : NonAmplitudeEnvironment n r ↦
        (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace) =
        fun e ↦ ∑ j : Fin 5, ∑ k : Fin n,
          (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e j k) ^ 2 := by
    funext e
    exact sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_eq_sum_sq
      target v a e
  rw [htrace]
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro k _
  exact (measurable_sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix_apply
    target v a htarget hv j k).pow_const 2

/-- The concrete energy-majorant trace is measurable from its explicit finite
quadratic-coefficient-square formula. -/
theorem measurable_sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (hv : ∀ j, Measurable (v j)) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace) := by
  have htrace :
      (fun e : NonAmplitudeEnvironment n r ↦
        (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace) =
        fun e ↦ (Real.sqrt (n : ℝ))⁻¹ ^ 2 / 2 *
          (5 * (n : ℝ) + ∑ j, ∑ k, ∑ l,
            (sourceInitialHiddenKickQuadraticCoefficientMatrix v a e j l k) ^ 2) := by
    funext e
    exact sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace_eq v a e
  rw [htrace]
  apply measurable_const.mul
  apply measurable_const.add
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro l _
  exact
    (measurable_sourceInitialHiddenKickQuadraticCoefficientMatrix_apply v a hv j l k).pow_const 2

/-- The literal determinant--trace--energy environment event is measurable.
The energy term is reduced to a finite sum of squares rather than assuming a
black-box matrix-valued measurability fact. -/
theorem measurableSet_sourceInitialHiddenKickQuadraticConcreteEnergyEvent
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (d T L : ℝ) (htarget : Measurable target) (hv : ∀ j, Measurable (v j)) :
    MeasurableSet (sourceInitialHiddenKickQuadraticConcreteEnergyEvent
      (n := n) (r := r) target v a d T L) := by
  apply MeasurableSet.inter
  · apply MeasurableSet.inter
    · exact measurableSet_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent
        target v a d htarget hv
    · exact measurableSet_le
        (measurable_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace
          target v a htarget hv) measurable_const
  · exact measurableSet_le
      (measurable_sourceInitialHiddenKickQuadraticEnergyMajorantMatrix_trace v a hv)
      measurable_const

/-- On the concrete event, the literal covariance certificate has no remaining
environment-indexed analytic interfaces.  The assumptions left here are only
the scalar covariance and Chernoff calibrations. -/
noncomputable def hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_concreteEnergyEvent
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (sigma delta eta d T L c : ℝ) (hn : n ≠ 0) (hc : 0 ≤ c)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) * (d / T ^ 4))
    (htraceHalf : c * L / 3 ≤ 1 / 2)
    (hexpTail : Real.exp (-(c * delta / 2) + c * L / 3) ≤ eta) :
    HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn n r target v a
      (sourceInitialHiddenKickQuadraticConcreteEnergyEvent target v a d T L) sigma delta eta := by
  apply hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_concreteEnergyTrace
    target v a (sourceInitialHiddenKickQuadraticConcreteEnergyEvent target v a d T L)
    sigma delta eta d T c (fun _ ↦ L) hn hc htarget hv
  · intro e he
    exact sourceInitialHiddenKickQuadraticConcreteEnergyEvent_energy_trace_le
      target v a d T L he
  · intro e he
    exact htraceHalf
  · intro e he
    exact hexpTail
  · intro e he
    exact sourceInitialHiddenKickQuadraticConcreteEnergyEvent_det_lower target v a d T L he
  · intro e he
    exact sourceInitialHiddenKickQuadraticConcreteEnergyEvent_rowGram_trace_le
      target v a d T L he
  · exact hT
  · exact hsigma

end

end MMNNTrain
