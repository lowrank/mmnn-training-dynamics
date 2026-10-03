import MMNNTrain.Initialization.Reference.InitializationFixedSubspaceOuterWeightProjectionIndependence
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
The fixed-subspace tangential/normal split of the complete initialized
outer-weight matrix.  The subspace is deterministic: this is only the finite
Gaussian precursor to an eventual measurable adaptive split.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The complete initialized outer-weight matrix as a finite scalar vector. -/
def initializationOuterWeightMatrixVector (n r : ℕ)
    (z : InitializationCoordinate n r → ℝ) : Fin n × Fin r → ℝ :=
  fun p ↦ z (.outerWeight p.1 p.2)

/-- The complete initialized outer-weight matrix is jointly Gaussian. -/
theorem initializationOuterWeightMatrixVector_hasGaussianLaw (n r : ℕ) :
    HasGaussianLaw (initializationOuterWeightMatrixVector n r)
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  have hIndep : iIndepFun (fun (p : Fin n × Fin r)
      (z : InitializationCoordinate n r → ℝ) => z (.outerWeight p.1 p.2))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    apply (initialization_iIndepFun n r).precomp
    intro p q hpq
    injection hpq with h₁ h₂
    exact Prod.ext h₁ h₂
  have hGaussian : ∀ p : Fin n × Fin r, HasGaussianLaw
      (fun z : InitializationCoordinate n r → ℝ => z (.outerWeight p.1 p.2))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
    intro p
    exact (initialization_outerWeight_hasLaw n r p.1 p.2).hasGaussianLaw
  change HasGaussianLaw (fun (z : InitializationCoordinate n r → ℝ)
    (p : Fin n × Fin r) => z (.outerWeight p.1 p.2)) _
  exact hIndep.hasGaussianLaw hGaussian

/-- Select row `k` of a finite outer-weight matrix and view it in Euclidean
coordinates. -/
noncomputable def outerWeightMatrixRowEuclideanMap (n r : ℕ) (k : Fin n) :
    (Fin n × Fin r → ℝ) →L[ℝ] OuterWeightRowEuclideanSpace r :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.comp
    (Pi.compRightL ℝ (fun _ : Fin n × Fin r ↦ ℝ) (fun i ↦ (k, i)))

/-- Apply the fixed tangential projector independently to every outer row. -/
noncomputable def outerWeightTangentialMatrixProjection (n r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    (Fin n × Fin r → ℝ) →L[ℝ] (Fin n → OuterWeightRowEuclideanSpace r) :=
  ContinuousLinearMap.pi fun k ↦
    (outerWeightTangentialProjection r V).comp (outerWeightMatrixRowEuclideanMap n r k)

/-- Apply the fixed normal projector independently to every outer row. -/
noncomputable def outerWeightNormalMatrixProjection (n r : ℕ)
    (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    (Fin n × Fin r → ℝ) →L[ℝ] (Fin n → OuterWeightRowEuclideanSpace r) :=
  ContinuousLinearMap.pi fun k ↦
    (outerWeightNormalProjection r V).comp (outerWeightMatrixRowEuclideanMap n r k)

/-- The all-row tangential and normal fields obtained from a deterministic
subspace form one jointly Gaussian pair. -/
theorem initializationOuterWeightTangentialNormalMatrix_pair_hasGaussianLaw
    (n r : ℕ) (V : Submodule ℝ (OuterWeightRowEuclideanSpace r)) :
    HasGaussianLaw
      (fun z ↦
        (outerWeightTangentialMatrixProjection n r V
            (initializationOuterWeightMatrixVector n r z),
          outerWeightNormalMatrixProjection n r V
            (initializationOuterWeightMatrixVector n r z)))
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)) := by
  exact (initializationOuterWeightMatrixVector_hasGaussianLaw n r).map_fun
    ((outerWeightTangentialMatrixProjection n r V).prod
      (outerWeightNormalMatrixProjection n r V))

end

end MMNNTrain
