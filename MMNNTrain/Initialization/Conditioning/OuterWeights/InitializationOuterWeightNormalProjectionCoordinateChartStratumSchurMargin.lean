import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorSchurMargin
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateChartPartition
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateChartSchurMargin

/-!
The Schur covariance certificate on one disjoint normal-coordinate stratum.

The stratum is contained in its enumerated fixed chart, so its normal floors
remain deterministic while coefficient hypotheses may be imposed only where
they are genuinely needed.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped Matrix

noncomputable section

/-- The Schur certificate on a disjoint normal-coordinate stratum needs no
normal-floor hypothesis: membership in the ambient fixed chart supplies it. -/
theorem hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_normalChartStratum
    (n r M k : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hk : k < outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)
    {sigma lambda T : ℝ}
    (hlambda : 0 ≤ lambda)
    (hcoefficient : ∀ ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift n r M k →
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep -
        lambda • (1 : Matrix (Fin 5) (Fin 5) ℝ)).PosSemidef)
    (henergy : ∀ ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift n r M k → ∀ i,
      (outerWeightVariance r : ℝ) *
        (∑ q, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i q ^ 2) *
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r ⟨k, hk⟩) i)‖ ^ 2 ≤
          T / 5)
    (hT : 0 < T)
    (hsigma : sigma ^ 2 ≤ ((outerWeightVariance r : ℝ) * lambda * (1 / 2 : ℝ)) ^ 5 / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas
      (outerWeightNormalCoordinateTuple r
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r ⟨k, hk⟩))
      sigma (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift n r M k) := by
  let a := outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r ⟨k, hk⟩
  apply hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_schur_margin
    n r M v htarget hvmeas (outerWeightNormalCoordinateTuple r a)
      (a := lambda) (b := (1 / 2 : ℝ)) (sigma := sigma) (T := T)
      (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift n r M k)
  · exact hlambda
  · norm_num
  · intro ep hep
    exact hcoefficient ep hep
  · intro ep hep i
    change ep.1 ∈
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum n r M k at hep
    have henumeration : ep.1 ∈
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration n r M k :=
      outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratum_subset_enumeration
        n r M k hep
    rw [outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartEnumeration, dif_pos hk]
      at henumeration
    have hchart : ep ∈
        outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartLift n r M a := by
      change ep.1 ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChart n r M a
      simpa only [a] using henumeration
    exact normalCoordinateChartLift_normalCovectors_half_floor n r M a ep hchart i
  · intro ep hep i
    exact henergy ep hep i
  · exact hT
  · exact hsigma

/-- The stratum certificate can use a coefficient determinant floor and trace
ceiling directly.  This is the smallest remaining coefficient-side interface:
the spectral lower matrix bound is supplied by the existing finite five-by-
five determinant/trace theorem. -/
theorem hasEnvFrozenCandidateCert_normalChartStratum_of_coeff_det_trace
    (n r M k : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (hk : k < outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartCount r)
    {sigma d D T : ℝ} (hd : 0 ≤ d)
    (hdet : ∀ ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift n r M k →
      d ≤ (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep).det)
    (htrace : ∀ ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift n r M k →
      (initializationEnvironmentDependentFrozenCandidateCoefficientGram n r M target v ep).trace ≤
        D)
    (hD : 0 < D)
    (henergy : ∀ ep,
      ep ∈ outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift n r M k → ∀ i,
      (outerWeightVariance r : ℝ) *
        (∑ q, outerWeightMatrixEnvironmentDependentFrozenHiddenTaylorCoefficient n r M 5 ep.1
          ep.2 target v i q ^ 2) *
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm
          (outerWeightNormalCoordinateTuple r
            (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r ⟨k, hk⟩) i)‖ ^ 2 ≤
          T / 5)
    (hT : 0 < T)
    (hsigma : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * (d / D ^ 4) * (1 / 2 : ℝ)) ^ 5 / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas
      (outerWeightNormalCoordinateTuple r
        (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartTuple r ⟨k, hk⟩))
      sigma (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateChartStratumLift n r M k) := by
  apply hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_normalChartStratum
    n r M k v htarget hvmeas hk (lambda := d / D ^ 4) (sigma := sigma) (T := T)
  · exact div_nonneg hd (pow_nonneg hD.le _)
  · intro ep hep
    exact initializationEnvironmentDependentFrozenCandidateCoefficientGram_shift_posSemidef
      n r M target v ep (hdet ep hep) (htrace ep hep) hD
  · exact henergy
  · exact hT
  · exact hsigma

end

end MMNNTrain
