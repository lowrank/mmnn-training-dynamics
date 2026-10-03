import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightMatrixConditionalLaw
import Mathlib.Probability.ProductMeasure

/-!
The exact finite product law of all initialized outer-weight rows.

After conditioning on every non-outer-weight coordinate, the complete
outer-weight matrix has a constant kernel.  This module identifies that kernel
as the finite product of its row-vector laws.  It concerns only the raw
outer-weight matrix and makes no feature, covariance, or tail assertion.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Every initialized outer-weight row vector is measurable. -/
theorem measurable_initializationOuterWeightRowVector (n r : ℕ) (k : Fin n) :
    Measurable (initializationOuterWeightRowVector n r k) := by
  unfold initializationOuterWeightRowVector
  exact measurable_pi_lambda _ fun i => measurable_pi_apply _

/-- The initialized outer-weight row vectors are jointly independent. -/
theorem initialization_outerWeightRowVector_iIndepFun (n r : ℕ) :
    iIndepFun (fun k z => initializationOuterWeightRowVector n r k z)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hEntry : iIndepFun (fun (p : Fin n × Fin r)
      (z : InitializationCoordinate n r → ℝ) => z (.outerWeight p.1 p.2)) μ := by
    apply (initialization_iIndepFun n r).precomp
    intro p q hpq
    injection hpq with h₁ h₂
    exact Prod.ext h₁ h₂
  have hRow (k : Fin n) : iIndepFun (fun i
      (z : InitializationCoordinate n r → ℝ) => z (.outerWeight k i)) μ := by
    change iIndepFun (fun i z => z (.outerWeight (k, i).1 (k, i).2)) μ
    exact hEntry.precomp (g := fun i : Fin r => (k, i)) (by
      intro i j hij
      injection hij)
  have : IsProbabilityMeasure μ := hEntry.isProbabilityMeasure
  have hEntryLaw : HasLaw (fun z (p : Fin n × Fin r) => z (.outerWeight p.1 p.2))
      (Measure.pi fun _ => gaussianReal 0 (outerWeightVariance r)) μ := by
    simpa only [μ] using hEntry.hasLaw_pi
      (fun (p : Fin n × Fin r) => initialization_outerWeight_hasLaw n r p.1 p.2)
  have hRowLaw (k : Fin n) : HasLaw (initializationOuterWeightRowVector n r k)
      (Measure.pi fun _ => gaussianReal 0 (outerWeightVariance r)) μ := by
    change HasLaw (fun z i => z (.outerWeight k i))
      (Measure.pi fun _ => gaussianReal 0 (outerWeightVariance r)) μ
    simpa only [μ, Function.eval_apply] using (hRow k).hasLaw_pi
      (fun i => initialization_outerWeight_hasLaw n r k i)
  rw [iIndepFun_iff_hasLaw_pi_pi hRowLaw]
  refine ⟨?_, ?_⟩
  · unfold initializationOuterWeightRowVector
    exact (measurable_pi_lambda _ fun _ =>
      measurable_pi_lambda _ fun _ => measurable_pi_apply _).aemeasurable
  · change μ.map (fun z k i => z (.outerWeight k i)) =
      Measure.pi (fun _ : Fin n => Measure.pi fun _ : Fin r =>
        gaussianReal 0 (outerWeightVariance r))
    calc
      μ.map (fun z k i => z (.outerWeight k i)) =
          (μ.map (fun z (p : Fin n × Fin r) => z (.outerWeight p.1 p.2))).map
            (MeasurableEquiv.curry (Fin n) (Fin r) ℝ) := by
        rw [Measure.map_map (MeasurableEquiv.curry (Fin n) (Fin r) ℝ).measurable
          (measurable_pi_lambda _ fun p => measurable_pi_apply _)]
        rfl
      _ = (Measure.pi fun _ : Fin n × Fin r =>
          gaussianReal 0 (outerWeightVariance r)).map
            (MeasurableEquiv.curry (Fin n) (Fin r) ℝ) := by
        rw [hEntryLaw.map_eq]
      _ = Measure.infinitePi (fun _ : Fin n => Measure.infinitePi fun _ : Fin r =>
          gaussianReal 0 (outerWeightVariance r)) := by
        rw [← Measure.infinitePi_eq_pi]
        exact Measure.infinitePi_map_curry (fun _ _ =>
          gaussianReal 0 (outerWeightVariance r))
      _ = Measure.pi (fun _ : Fin n => Measure.pi fun _ : Fin r =>
          gaussianReal 0 (outerWeightVariance r)) := by
        rw [Measure.infinitePi_eq_pi]
        congr with k
        rw [Measure.infinitePi_eq_pi]

/-- The initialized outer-weight matrix law is the product of its row-vector
laws. -/
theorem initialization_outerWeightMatrix_map_eq_pi_rowVector (n r : ℕ) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterWeightMatrix n r) =
      Measure.pi (fun k => (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterWeightRowVector n r k)) := by
  change (initializationProbabilitySpace n r :
    Measure (InitializationCoordinate n r → ℝ)).map
      (fun z k i => z (.outerWeight k i)) = _
  exact (initialization_outerWeightRowVector_iIndepFun n r).map_fun_eq_pi_map
    (fun k => (measurable_initializationOuterWeightRowVector n r k).aemeasurable)

/-- Conditional on the complete non-outer-weight environment, the
outer-weight matrix has the product of its raw row-vector laws. -/
theorem initialization_outerWeightMatrix_hasCondDistrib_pi_rowVector (n r : ℕ) :
    HasCondDistrib
      (initializationOuterWeightMatrix n r)
      (outerWeightMatrixEnvironmentTuple n r)
      (Kernel.const
        ((Finset.univ \ initializationOuterWeightCoordinates n r :
          Finset (InitializationCoordinate n r)) → ℝ)
        (Measure.pi fun k => (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).map
            (initializationOuterWeightRowVector n r k)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  simpa only [initialization_outerWeightMatrix_map_eq_pi_rowVector] using
    initialization_outerWeightMatrix_hasCondDistrib n r

end

end MMNNTrain
