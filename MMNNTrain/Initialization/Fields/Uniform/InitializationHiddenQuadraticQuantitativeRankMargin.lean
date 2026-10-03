import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticRowGramCovariance

/-!
An explicit quantitative covariance margin for the literal hidden-kick
five-score linearization.

The row-Gram determinant is only useful quantitatively after controlling its
trace.  This file derives that trace control directly from a uniform bound on
the entries of the literal `5 × n` coefficient matrix.  Thus an environment
event on which the determinant is at least `d` and every coefficient is at
most `B` has an explicit five-dimensional covariance floor
`d / (3 * (5 * n * B^2)^4)`.

The unresolved analytic input is precisely the construction of a high
probability environment event with a *positive* uniform determinant floor
`d`, together with a coefficient envelope `B` whose scale is compatible with
the manuscript.  No such probability assertion is made here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set

noncomputable section

/-- The concrete determinant-and-entry-envelope event for the literal
hidden-kick coefficient matrix. -/
def sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (d B : ℝ) : Set (NonAmplitudeEnvironment n r) :=
  sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent target v a d ∩
    ⋂ j : Fin 5, ⋂ k : Fin n,
      {e | |sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e j k| ≤ B}

/-- Membership in the quantitative margin event is exactly its determinant
floor and uniform literal-matrix entry envelope. -/
theorem mem_sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent_iff
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (d B : ℝ) (e : NonAmplitudeEnvironment n r) :
    e ∈ sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent
      target v a d B ↔
      d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det ∧
        ∀ j k,
          |sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e j k| ≤ B := by
  simp only [sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent,
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent, mem_inter_iff,
    mem_iInter, mem_setOf_eq]

/-- A literal coefficient-matrix entry is measurable in the exposed
non-amplitude environment. -/
theorem measurable_sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix_apply
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (htarget : Measurable target) (hv : ∀ j, Measurable (v j)) (j : Fin 5) (k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e j k) := by
  unfold sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix
  exact measurable_const.mul
    (measurable_initialHiddenKickScoreLinearCoefficient target (v j) (a j) k htarget (hv j))

/-- The quantitative determinant-and-entry-envelope event is measurable. -/
theorem measurableSet_sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (d B : ℝ) (htarget : Measurable target) (hv : ∀ j, Measurable (v j)) :
    MeasurableSet
      (sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent
        (n := n) (r := r) target v a d B) := by
  apply MeasurableSet.inter
  · exact measurableSet_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGramDetEvent
      (n := n) (r := r) target v a d htarget hv
  · apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro k
    exact measurableSet_le
      (continuous_abs.measurable.comp
        (measurable_sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix_apply
          target v a htarget hv j k)) measurable_const

/-- The trace of the literal row Gram is the sum of the squared literal
coefficient-matrix entries. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_eq_sum_sq
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) :
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace =
      ∑ j : Fin 5, ∑ k : Fin n,
        (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e j k) ^ 2 := by
  simp only [sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A uniform bound `B` on every literal matrix entry gives the explicit
trace upper bound `5 n B²`. -/
theorem sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_le_of_entry_envelope
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) {B : ℝ}
    (hentry : ∀ j k,
      |sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e j k| ≤ B) :
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤
      5 * (n : ℝ) * B ^ 2 := by
  rw [sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_eq_sum_sq]
  calc
    ∑ j : Fin 5, ∑ k : Fin n,
        (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e j k) ^ 2 ≤
        ∑ _j : Fin 5, ∑ _k : Fin n, B ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      calc
        (sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e j k) ^ 2 =
            |sourceInitialHiddenKickQuadraticLiteralLinearizationMatrix target v a e j k| ^ 2 := by
          rw [sq_abs]
        _ ≤ B ^ 2 := by
          exact pow_le_pow_left₀ (abs_nonneg _) (hentry j k) 2
    _ = 5 * (n : ℝ) * B ^ 2 := by
      simp
      ring

/-- On the explicit determinant-and-entry-envelope event, every covariance
eigenvalue of the variance-normalized literal five-score linearization has
the stated uniform lower bound. -/
theorem scaledLiteralLinearization_covarianceEigenvalue_lower_on_quantitativeMarginEvent
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    {d B : ℝ} (hT : 0 < 5 * (n : ℝ) * B ^ 2)
    (e : NonAmplitudeEnvironment n r)
    (he : e ∈ sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent
      target v a d B) (i : Fin 5) :
    (1 / 3 : ℝ) * (d / (5 * (n : ℝ) * B ^ 2) ^ 4) ≤
      (1 / 3 : ℝ) *
        Matrix.IsHermitian.eigenvalues
          (Matrix.PosSemidef.isHermitian
            (posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)) i := by
  rcases (mem_sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent_iff
    target v a d B e).mp he with ⟨hdet, hentry⟩
  exact scaledLiteralLinearization_covarianceEigenvalue_lower_of_det_lower_trace_upper
    target v a e hdet
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_le_of_entry_envelope
      target v a e hentry) hT i

/-- In particular, a strictly positive determinant floor gives a strictly
positive covariance eigenvalue in each of the five literal score directions. -/
theorem scaledLiteralLinearization_covarianceEigenvalue_pos_on_quantitativeMarginEvent
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    {d B : ℝ} (hd : 0 < d) (hT : 0 < 5 * (n : ℝ) * B ^ 2)
    (e : NonAmplitudeEnvironment n r)
    (he : e ∈ sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent
      target v a d B) (i : Fin 5) :
    0 < (1 / 3 : ℝ) *
      Matrix.IsHermitian.eigenvalues
        (Matrix.PosSemidef.isHermitian
          (posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)) i := by
  have hfloor : 0 < (1 / 3 : ℝ) * (d / (5 * (n : ℝ) * B ^ 2) ^ 4) := by
    exact mul_pos (by norm_num) (div_pos hd (pow_pos hT 4))
  exact hfloor.trans_le
    (scaledLiteralLinearization_covarianceEigenvalue_lower_on_quantitativeMarginEvent
      target v a hT e he i)

/-- A selected environment set contained in the quantitative margin event
has a five-dimensional covariance eigenfamily at each environment and a
common eigenvalue floor.  This is the compact-event interface: compactness
itself is only one possible way to prove the inclusion into the explicitly
measurable event. -/
theorem exists_scaledLiteralLinearization_covarianceEigenfamily_on_quantitativeMarginEvent
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    {d B : ℝ} (E : Set (NonAmplitudeEnvironment n r))
    (hE : E ⊆ sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent
      target v a d B) (hT : 0 < 5 * (n : ℝ) * B ^ 2) :
    ∀ e ∈ E, ∃ b : Fin 5 → EuclideanSpace ℝ (Fin 5), ∃ lambda : Fin 5 → ℝ,
      Orthonormal ℝ b ∧
        (∀ i,
          (((Real.sqrt (1 / 3 : ℝ) •
            sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).toLinearMap) ∘ₗ
              ((Real.sqrt (1 / 3 : ℝ) •
                sourceInitialHiddenKickQuadraticLiteralLinearization target v a e).adjoint).toLinearMap)
            (b i) = lambda i • b i) ∧
        ∀ i, (1 / 3 : ℝ) * (d / (5 * (n : ℝ) * B ^ 2) ^ 4) ≤ lambda i := by
  intro e he
  obtain ⟨b, lambda, hb, heigen, hlower⟩ :=
    exists_scaledLiteralLinearization_covarianceEigenfamily_of_det_lower_trace_upper
      target v a e
      ((mem_sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent_iff
        target v a d B e).mp (hE he)).1
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram_trace_le_of_entry_envelope
        target v a e
        ((mem_sourceInitialHiddenKickQuadraticLiteralLinearizationQuantitativeMarginEvent_iff
          target v a d B e).mp (hE he)).2)
      hT
  exact ⟨b, lambda, hb, heigen, hlower⟩

end

end MMNNTrain
