import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorActualBridge
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorEnvironmentEnvelope
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberDirectTaylorHoeffding

/-!
Finite-row algebra comparing the literal direct-Taylor Gram summands with
the bounded source-test Gram summands.  This is deterministic only: it does
not yet average, truncate, or invoke a probability estimate.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

namespace RealTrigPolynomial

/-- The factorial normalized-`L²` error budget for one direct-Taylor fiber
correlation. -/
def outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) : ℝ :=
  (outerFeatureDerivativeEnvelope
    (decodeInitialization (nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r e
          (outerFeatureMatrixConstantRows p))))).1
    (decodeInitialization (nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r e
          (outerFeatureMatrixConstantRows p))))).2 k (M + 1) / M.factorial) *
    ‖target.centeredTargetL2Basis i‖

/-- The named direct-Taylor correlation error budget is nonnegative. -/
theorem outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope_nonneg
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    0 ≤ target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope e M i k p := by
  unfold outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope
  apply mul_nonneg
  · exact div_nonneg (outerFeatureDerivativeEnvelope_nonneg _ _ _ _) (by positivity)
  · exact norm_nonneg _

/-- On the existing bounded common-environment and retained-row hypotheses,
the named Taylor error has the corresponding deterministic factorial cap. -/
theorem outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope_le_of_environment_row_cap
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) {W H : ℝ}
    (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfrequency : ∀ a : Fin n,
      |e ⟨.innerFrequency a, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ 1)
    (hhidden : ∀ a : Fin r, ∀ b : Fin n,
      |e ⟨.hiddenWeight a b, by
        simp [initializationOuterFeatureCoordinates, initializationOuterBiasCoordinates,
          initializationOuterWeightCoordinates]⟩| ≤ H)
    (i : Fin 2) (k : Fin n) (p : ℝ × (Fin r → ℝ))
    (hp : p ∈ outerFeatureMatrixFiberOuterWeightRowGoodSet r W) :
    target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope e M i k p ≤
      (entryOuterFeatureDerivativeEnvelope n r W H (M + 1) / M.factorial) *
        ‖target.centeredTargetL2Basis i‖ := by
  unfold outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply outerFeatureDerivativeEnvelope_le_entryOuterFeatureDerivativeEnvelope _ _ hW hH
  · intro a
    change |nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))
      (.innerFrequency a)| ≤ 1
    have hnot : InitializationCoordinate.innerFrequency a ∉
        initializationOutputAmplitudeCoordinates n r := by
      simp [initializationOutputAmplitudeCoordinates]
    rw [nonAmplitudeEnvironmentLift, dite_eq_right hnot]
    exact hfrequency a
  · intro l a
    have hnotbad : p ∉ outerFeatureMatrixFiberOuterWeightRowBadSet r W := hp
    have hlt : |p.2 a| < W := lt_of_not_ge fun ha ↦
      hnotbad ((mem_outerFeatureMatrixFiberOuterWeightRowBadSet_iff r W p).mpr ⟨a, ha⟩)
    change |nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))
      (.outerWeight l a)| ≤ W
    have hnot : InitializationCoordinate.outerWeight l a ∉
        initializationOutputAmplitudeCoordinates n r := by
      simp [initializationOutputAmplitudeCoordinates]
    rw [nonAmplitudeEnvironmentLift, dite_eq_right hnot]
    exact hlt.le
  · intro a b
    change |nonAmplitudeEnvironmentLift n r
      (nonAmplitudeEnvironmentTuple n r
        (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p)))
      (.hiddenWeight a b)| ≤ H
    have hnot : InitializationCoordinate.hiddenWeight a b ∉
        initializationOutputAmplitudeCoordinates n r := by
      simp [initializationOutputAmplitudeCoordinates]
    rw [nonAmplitudeEnvironmentLift, dite_eq_right hnot]
    exact hhidden a b

/-- The literal direct-Taylor row correlation differs from its bounded test
coordinate by its named factorial error budget. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorCorrelation_sub_targetBasisTest_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    |target.outerFeatureMatrixFiberDirectTaylorCorrelation e M i k p -
        outerFeatureMatrixFiberRowTestCoefficient e k p
          (target.centeredTargetL2BasisRepresentative i)| ≤
      target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope e M i k p := by
  simpa only [outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope] using
    target.abs_outerFeatureMatrixFiberDirectTaylorCorrelation_sub_rowTestCoefficient_le e M i k p

/-- A bounded target representative gives the same bound for its one-row
source-test coefficient. -/
theorem abs_outerFeatureMatrixFiberRowTargetBasisTestCoefficient_le_envelope
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    |outerFeatureMatrixFiberRowTestCoefficient e k p
        (target.centeredTargetL2BasisRepresentative i)| ≤
      target.centeredTargetL2BasisRepresentativeEnvelope := by
  unfold outerFeatureMatrixFiberRowTestCoefficient
  apply abs_integral_normalizedIntervalMeasure_le_of_abs_le
  intro x
  rw [abs_mul]
  calc
    |Real.sin (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 x)| *
        |target.centeredTargetL2BasisRepresentative i x| ≤
        1 * target.centeredTargetL2BasisRepresentativeEnvelope :=
      mul_le_mul (Real.abs_sin_le_one _)
        (target.abs_centeredTargetL2BasisRepresentative_le_envelope i x)
        (abs_nonneg _) zero_le_one
    _ = target.centeredTargetL2BasisRepresentativeEnvelope := one_mul _

/-- The bounded source-test Gram summand associated with two target-basis
coordinates on one complete outer row. -/
def outerFeatureMatrixFiberTargetBasisTestGramEntrySummand {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (i j : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) : ℝ :=
  ((Real.sqrt (n : ℝ))⁻¹ * outerFeatureMatrixFiberRowTestCoefficient e k p
      (target.centeredTargetL2BasisRepresentative i)) *
    ((Real.sqrt (n : ℝ))⁻¹ * outerFeatureMatrixFiberRowTestCoefficient e k p
      (target.centeredTargetL2BasisRepresentative j))

private theorem abs_mul_sub_mul_le_of_abs_sub_le
    {a b c d deltaA deltaC S R : ℝ} (hdeltaA : 0 ≤ deltaA)
    (hab : |a - b| ≤ deltaA) (hcd : |c - d| ≤ deltaC)
    (hd : |d| ≤ S) (hb : |b| ≤ R) :
    |a * c - b * d| ≤ deltaA * (S + deltaC) + R * deltaC := by
  have hR : 0 ≤ R := (abs_nonneg b).trans hb
  have hc : |c| ≤ S + deltaC := by
    calc
      |c| = |(c - d) + d| := by congr 1; ring
      _ ≤ |c - d| + |d| := abs_add_le _ _
      _ ≤ deltaC + S := add_le_add hcd hd
      _ = S + deltaC := by ring
  calc
    |a * c - b * d| = |(a - b) * c + b * (c - d)| := by congr 1; ring
    _ ≤ |(a - b) * c| + |b * (c - d)| := abs_add_le _ _
    _ = |a - b| * |c| + |b| * |c - d| := by rw [abs_mul, abs_mul]
    _ ≤ deltaA * (S + deltaC) + R * deltaC :=
      add_le_add (mul_le_mul hab hc (abs_nonneg _) hdeltaA)
        (mul_le_mul hb hcd (abs_nonneg _) hR)

/-- The literal direct-Taylor Gram summand is explicitly close to the bounded
source-test Gram summand, retaining both Taylor error budgets. -/
theorem abs_outerFeatureMatrixFiberDirectTaylorGramEntrySummand_sub_targetBasisTest_le
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i j : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) :
    |target.outerFeatureMatrixFiberDirectTaylorGramEntrySummand e M i j k p -
        target.outerFeatureMatrixFiberTargetBasisTestGramEntrySummand e i j k p| ≤
      (|(Real.sqrt (n : ℝ))⁻¹| *
        target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope e M i k p) *
        (|(Real.sqrt (n : ℝ))⁻¹| *
          target.centeredTargetL2BasisRepresentativeEnvelope +
          |(Real.sqrt (n : ℝ))⁻¹| *
            target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope e M j k p) +
      (|(Real.sqrt (n : ℝ))⁻¹| * target.centeredTargetL2BasisRepresentativeEnvelope) *
        (|(Real.sqrt (n : ℝ))⁻¹| *
          target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope e M j k p) := by
  unfold outerFeatureMatrixFiberDirectTaylorGramEntrySummand
    outerFeatureMatrixFiberTargetBasisTestGramEntrySummand
  apply abs_mul_sub_mul_le_of_abs_sub_le
  · exact mul_nonneg (abs_nonneg _)
      (target.outerFeatureMatrixFiberDirectTaylorCorrelationErrorEnvelope_nonneg e M i k p)
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (target.abs_outerFeatureMatrixFiberDirectTaylorCorrelation_sub_targetBasisTest_le e M i k p)
      (abs_nonneg _)
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (target.abs_outerFeatureMatrixFiberDirectTaylorCorrelation_sub_targetBasisTest_le e M j k p)
      (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (target.abs_outerFeatureMatrixFiberRowTargetBasisTestCoefficient_le_envelope e j k p)
      (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (target.abs_outerFeatureMatrixFiberRowTargetBasisTestCoefficient_le_envelope e i k p)
      (abs_nonneg _)

end RealTrigPolynomial

end

end MMNNTrain
