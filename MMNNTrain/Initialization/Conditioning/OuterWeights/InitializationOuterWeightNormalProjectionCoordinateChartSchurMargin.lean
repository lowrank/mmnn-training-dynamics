import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorSchurMargin
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateCharts

/-!
The fixed-coordinate normal charts supplied by the trace argument feed the
literal Schur covariance certificate without any adaptive-coordinate premise.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped Matrix

noncomputable section

/-- The five standard coordinate covectors associated with a chart tuple. -/
def outerWeightNormalCoordinateTuple (r : ℕ) (a : Fin 5 → Fin r) : Fin 5 → Fin r → ℝ :=
  fun i ↦ Pi.single (a i) 1

/-- On a fixed coordinate tuple, the candidate normal covectors are exactly
the corresponding projected Euclidean basis vectors. -/
theorem initializationEnvironmentDependentFrozenCandidateNormalCovectors_coordinateTuple_eq
    (n r M : ℕ) (a : Fin 5 → Fin r)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) (i : Fin 5) :
    initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M
      (outerWeightNormalCoordinateTuple r a) ep i =
      outerWeightNormalProjection r
        (outerWeightMatrixEnvironmentHiddenTaylorSubspace n r M ep.1)
        (EuclideanSpace.basisFun (Fin r) ℝ (a i)) := by
  have hcoordinate : (EuclideanSpace.equiv (Fin r) ℝ)
      (EuclideanSpace.basisFun (Fin r) ℝ (a i)) = Pi.single (a i) 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  unfold initializationEnvironmentDependentFrozenCandidateNormalCovectors
    outerWeightNormalCoordinateTuple
  rw [← hcoordinate, (EuclideanSpace.equiv (Fin r) ℝ).symm_apply_apply]

/-- Lift a normal-coordinate chart to the environment-and-phase conditioning
space. -/
def outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartLift (n r M : ℕ)
    (a : Fin 5 → Fin r) : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)) :=
  Prod.fst ⁻¹' outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a

/-- A lifted fixed-coordinate chart is measurable in the conditioning space. -/
theorem measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartLift
    (n r M : ℕ) (a : Fin 5 → Fin r) :
    MeasurableSet (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartLift n r M a) := by
  exact
    (measurableSet_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a).preimage
      measurable_fst

/-- On a fixed coordinate chart, the five normal covectors have the uniform
one-half lower floor needed by the Schur covariance margin. -/
theorem normalCoordinateChartLift_normalCovectors_half_floor
    (n r M : ℕ) (a : Fin 5 → Fin r)
    (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))
    (hep : ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartLift n r M a) :
    ∀ i, (1 / 2 : ℝ) ≤
      ‖initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M
        (outerWeightNormalCoordinateTuple r a) ep i‖ ^ 2 := by
  change ep.1 ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a at hep
  intro i
  rw [initializationEnvironmentDependentFrozenCandidateNormalCovectors_coordinateTuple_eq,
    ← outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateMass_eq_normSq]
  exact (hep i).le

/-- The same finite fixed-coordinate atlas covers the full conditioning space
after the phase variable is retained. -/
theorem univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartLift
    (n r M : ℕ) (hrank : 2 * (M + 3) < r) :
    (Set.univ : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ))) ⊆
      ⋃ a : Fin 5 → Fin r,
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartLift n r M a := by
  intro ep _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1
    (univ_subset_iUnion_outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M hrank
      (Set.mem_univ ep.1))
  refine Set.mem_iUnion.2 ⟨a, ?_⟩
  change ep.1 ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a
  exact ha

/-- The existing Schur certificate applies on every fixed normal-coordinate
chart.  Its normal lower-floor hypothesis is discharged deterministically;
only the coefficient spectral margin and the standard energy ceiling remain
as chart-local analytic inputs. -/
theorem hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_normalCoordinateChartLift
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (a : Fin 5 → Fin r) {sigma lambda T : ℝ}
    (hlambda : 0 ≤ lambda)
    (hcoefficient : ∀ ep,
      ep.1 ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a →
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep -
        lambda • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef)
    (henergy : ∀ (ep : OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)),
      ep.1 ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a → ∀ i,
      (outerWeightVariance r : ℝ) *
        (∑ k, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i k ^ 2) *
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (outerWeightNormalCoordinateTuple r a i)‖ ^ 2 ≤
          T / 5)
    (hT : 0 < T)
    (hsigma : sigma ^ 2 ≤ ((outerWeightVariance r : ℝ) * lambda * (1 / 2 : ℝ)) ^ 5 / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn n r M target v htarget hvmeas
      (outerWeightNormalCoordinateTuple r a) sigma
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartLift n r M a) := by
  apply hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_schur_margin
    (sigma := sigma) (a := lambda) (b := (1 / 2 : ℝ)) (T := T)
    n r M v htarget hvmeas (outerWeightNormalCoordinateTuple r a)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartLift n r M a)
  · exact hlambda
  · norm_num
  · intro ep hep
    change ep.1 ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a at hep
    exact hcoefficient ep hep
  · intro ep hep i
    exact normalCoordinateChartLift_normalCovectors_half_floor n r M a ep hep i
  · intro ep hep i
    change ep.1 ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a at hep
    exact henergy ep hep i
  · exact hT
  · exact hsigma

end

end MMNNTrain
