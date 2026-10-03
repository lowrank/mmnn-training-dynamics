import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberRowSourceCoefficient
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberGaussianChordKernel
import MMNNTrain.Model.Target.TargetCenteredBasisRepresentative

/-!
Bounded source-test Fubini for one initialized outer row, and its two-target
representative specialization.  This is a row-level covariance identity only;
it contains neither a finite-row Gram assembly nor a concentration theorem.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-! The generic lemma is intentionally stated for arbitrary Borel bounded
tests, so that the fixed five-test proof is not duplicated for each new finite
`Lp` family. -/

/-- Bounded measurable source tests satisfy the three-variable integrability
needed by the row/source Gaussian-chord Fubini identity. -/
theorem integrable_outerFeatureMatrixFiberRowTestCoefficientPair_of_bound
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (k : Fin n) (testLeft testRight : ℝ → ℝ)
    (hmeasLeft : Measurable testLeft) (hmeasRight : Measurable testRight)
    {leftBound rightBound : ℝ} (hleftNonneg : 0 ≤ leftBound)
    (hleftBound : ∀ x, |testLeft x| ≤ leftBound)
    (hrightBound : ∀ x, |testRight x| ≤ rightBound) :
    Integrable
      (fun q : (ℝ × (Fin r → ℝ)) × (ℝ × ℝ) ↦
        (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1) *
          testLeft q.2.1) *
          (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2) *
            testRight q.2.2))
      (((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)).prod
        (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
  let ν : Measure (ℝ × (Fin r → ℝ)) :=
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
      (initializationOuterFeatureRowPair n r k)
  let _ : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
    rw [normalizedIntervalMeasure_univ]
    norm_num⟩
  let _ : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  change Integrable _ (ν.prod (normalizedIntervalMeasure.prod normalizedIntervalMeasure))
  have hphase {source : (ℝ × (Fin r → ℝ)) × (ℝ × ℝ) → ℝ}
      (hsource : Measurable source) :
      Measurable (fun q ↦ q.1.1 +
        outerFeatureMatrixRowPhaseOffset e k q.1.2 (source q)) := by
    apply Measurable.add measurable_fst.fst
    unfold outerFeatureMatrixRowPhaseOffset
    apply Finset.measurable_sum
    intro a _
    apply ((measurable_pi_apply a).comp measurable_fst.snd).mul
    apply Measurable.add measurable_const
    apply Finset.measurable_sum
    intro b _
    exact measurable_const.mul ((measurable_const.mul hsource).add measurable_const).sin
  have hleftPhase := hphase (measurable_fst.comp measurable_snd)
  have hrightPhase := hphase (measurable_snd.comp measurable_snd)
  have hmeas : Measurable (fun q : (ℝ × (Fin r → ℝ)) × (ℝ × ℝ) ↦
      (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1) *
        testLeft q.2.1) *
        (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2) *
          testRight q.2.2)) := by
    exact (hleftPhase.sin.mul (hmeasLeft.comp (measurable_fst.comp measurable_snd))).mul
      (hrightPhase.sin.mul (hmeasRight.comp (measurable_snd.comp measurable_snd)))
  apply Integrable.of_bound hmeas.aestronglyMeasurable (leftBound * rightBound)
  filter_upwards with q
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have hleft : |Real.sin (q.1.1 +
      outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1)| * |testLeft q.2.1| ≤
      leftBound := by
    calc
      |Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1)| *
          |testLeft q.2.1| ≤ 1 * leftBound :=
        mul_le_mul (Real.abs_sin_le_one _) (hleftBound q.2.1) (abs_nonneg _) zero_le_one
      _ = leftBound := one_mul _
  have hright : |Real.sin (q.1.1 +
      outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2)| * |testRight q.2.2| ≤
      rightBound := by
    calc
      |Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2)| *
          |testRight q.2.2| ≤ 1 * rightBound :=
        mul_le_mul (Real.abs_sin_le_one _) (hrightBound q.2.2) (abs_nonneg _) zero_le_one
      _ = rightBound := one_mul _
  calc
    |Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1)| *
        |testLeft q.2.1| *
        (|Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2)| *
          |testRight q.2.2|) ≤ leftBound * rightBound :=
      mul_le_mul hleft hright (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hleftNonneg

namespace RealTrigPolynomial

/-- The two named target representatives meet the bounded Fubini premise. -/
theorem integrable_outerFeatureMatrixFiberRowTargetBasisRepresentativePair
    {n r : ℕ}
    (target : RealTrigPolynomial)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 2) (k : Fin n) :
    Integrable
      (fun q : (ℝ × (Fin r → ℝ)) × (ℝ × ℝ) ↦
        (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.1) *
          target.centeredTargetL2BasisRepresentative i q.2.1) *
          (Real.sin (q.1.1 + outerFeatureMatrixRowPhaseOffset e k q.1.2 q.2.2) *
            target.centeredTargetL2BasisRepresentative j q.2.2))
      (((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)).prod
        (normalizedIntervalMeasure.prod normalizedIntervalMeasure)) := by
  apply integrable_outerFeatureMatrixFiberRowTestCoefficientPair_of_bound e k
    (target.centeredTargetL2BasisRepresentative i)
    (target.centeredTargetL2BasisRepresentative j)
  · exact target.measurable_centeredTargetL2BasisRepresentative i
  · exact target.measurable_centeredTargetL2BasisRepresentative j
  · exact target.centeredTargetL2BasisRepresentativeEnvelope_nonneg
  · exact target.abs_centeredTargetL2BasisRepresentative_le_envelope i
  · exact target.abs_centeredTargetL2BasisRepresentative_le_envelope j

/-- The source-test covariance of the two target representatives is exactly
the fixed-environment Gaussian-chord double integral. -/
theorem outerFeatureMatrixFiberRowTargetBasisRepresentativeCoefficient_mul_eq_gaussianChord
    {n r : ℕ}
    (target : RealTrigPolynomial)
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (i j : Fin 2) (k : Fin n) :
    (∫ p, outerFeatureMatrixFiberRowTestCoefficient e k p
      (target.centeredTargetL2BasisRepresentative i) *
      outerFeatureMatrixFiberRowTestCoefficient e k p
        (target.centeredTargetL2BasisRepresentative j)
      ∂((initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k))) =
      ∫ x, ∫ y, outerFeatureMatrixFiberGaussianChordKernel e x y *
        target.centeredTargetL2BasisRepresentative i x *
        target.centeredTargetL2BasisRepresentative j y ∂normalizedIntervalMeasure
        ∂normalizedIntervalMeasure := by
  simpa only [outerFeatureMatrixFiberGaussianChordKernel] using
    outerFeatureMatrixFiberRowTestCoefficient_mul_eq_gaussian_chord_integral e k
      (target.centeredTargetL2BasisRepresentative i)
      (target.centeredTargetL2BasisRepresentative j)
      (target.integrable_outerFeatureMatrixFiberRowTargetBasisRepresentativePair e i j k)

end RealTrigPolynomial

end

end MMNNTrain
