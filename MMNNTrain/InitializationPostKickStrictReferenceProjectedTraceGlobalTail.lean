import MMNNTrain.InitializationPostKickStrictReferenceProjectedTraceBound
import MMNNTrain.InitializationActualStrictComplementRidgeEnergyGlobalTail
import MMNNTrain.FiniteSourceRidgeQuadraticMeasurability
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
The strict-reference effective-dimension certificate supplies the trace
budget needed by the existing conditional Gaussian energy tail.  This
composition is still conditional on the selected shell and its scalar
Chernoff half-domain; it does not establish their probability or schedule.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure :=
  ⟨by rw [normalizedIntervalMeasure_univ]; norm_num⟩

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

private instance : SecondCountableTopology (Lp ℝ 2 normalizedIntervalMeasure) := by
  infer_instance

/-- The actual strict-complement energy tail at half ridge, with its trace
bound derived from the reference condition's effective dimension rather than
supplied as an independent fiberwise hypothesis. -/
theorem InitializationPostFirstKickStrictReferenceCondition.measure_strictComplement_energy_le_exp
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (threshold c : ℝ) (hc : 0 ≤ c)
    (htraceHalf : c * (2 * dimensionBound) / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent (M := M)
        (fun e high ↦ condition.referenceFeatureMap e high) tau (mu / 2) (by linarith)
        threshold) ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2) + c * (2 * dimensionBound) / 3)) := by
  let T : NonAmplitudeEnvironment n r → InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    fun e high ↦ condition.referenceFeatureMap e high
  let Tpair : NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n →
      InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
    fun eh ↦ condition.referenceFeatureMap eh.1 eh.2
  have hhalf : 0 < mu / 2 := by linarith
  have hmeasurable : Measurable (fun p :
      (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
        InitialAmplitudeEuclideanSpace n ↦
      inner ℝ (finiteRankCovarianceResolvent (Tpair p.1) (mu / 2) hhalf
        (Tpair p.1 p.2)) (Tpair p.1 p.2)) := by
    change Measurable (fun xu :
        (NonAmplitudeEnvironment n r × InitialAmplitudeEuclideanSpace n) ×
          InitialAmplitudeEuclideanSpace n ↦
        inner ℝ (finiteRankCovarianceResolvent (Tpair xu.1) (mu / 2) hhalf
          (Tpair xu.1 xu.2)) (Tpair xu.1 xu.2))
    refine measurable_uncurry_finiteRankCovarianceResolvent_rangeEnergy Tpair hhalf ?_
    intro k
    simpa only [Tpair] using
      condition.measurable_referenceFeatureMap_apply
        (EuclideanSpace.basisFun (Fin n) ℝ k)
  have htrace : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      (finiteSourceCovarianceResolventQuadraticMatrix (T e high)
        ((T e high).comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau)))
        (mu / 2) hhalf).trace ≤ 2 * dimensionBound := by
    intro e high
    simpa only [T] using
      condition.strictComplement_trace_le_two_dimensionBound e high
  change (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
    (initializationActualStrictComplementCovarianceResolventEnergyEvent (M := M)
      T tau (mu / 2) hhalf threshold) ≤ _
  exact measure_initializationActualStrictComplementCovarianceResolventEnergyEvent_le_exp
    T tau hhalf threshold c (2 * dimensionBound) hn hc hmeasurable htrace htraceHalf

/-- A product-scale bound on the reference effective dimension gives the
explicit half-ridge tail with the same `1/3` trace offset as the unit-scale
ledger. -/
theorem
  InitializationPostFirstKickStrictReferenceCondition.measure_strictComplementTail_of_scale
    {n r M : ℕ} {target : RealTrigPolynomial} {eta tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target eta M tau mu hmu shell dimensionBound covarianceError)
    (hn : n ≠ 0) (threshold : ℝ) (hdimensionScale : mu * dimensionBound ≤ 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationActualStrictComplementCovarianceResolventEnergyEvent (M := M)
        (fun e high ↦ condition.referenceFeatureMap e high) tau (mu / 2) (by linarith)
        threshold) ≤
      ENNReal.ofReal (Real.exp (-(mu * threshold / 4) + 1 / 3)) := by
  have htraceHalf : (mu / 2) * (2 * dimensionBound) / 3 ≤ 1 / 2 := by
    nlinarith [hdimensionScale]
  have hmain := condition.measure_strictComplement_energy_le_exp
    hn threshold (mu / 2) (by positivity) htraceHalf
  calc
    _ ≤ ENNReal.ofReal
        (Real.exp (-((mu / 2) * threshold / 2) + (mu / 2) * (2 * dimensionBound) / 3)) :=
      hmain
    _ ≤ ENNReal.ofReal (Real.exp (-(mu * threshold / 4) + 1 / 3)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith [hdimensionScale]

end

end MMNNTrain
