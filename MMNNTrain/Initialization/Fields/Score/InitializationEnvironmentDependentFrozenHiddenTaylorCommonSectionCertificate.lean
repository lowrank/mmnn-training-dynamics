import MMNNTrain.Initialization.Fields.Score.InitializationEnvironmentDependentFrozenHiddenTaylorCommonSectionNormalGram
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateVolumeCharts

/-!
Covariance certificates for replicated compactified source sections.

For a five-fold replicated section, the coefficient Gram is singular and the
usual Schur-margin certificate cannot apply.  The exact covariance instead
factors as one scalar coefficient energy times the normal-coordinate Gram.
This module turns the corresponding scalar-energy and normal-volume floors
into the existing conditional Gaussian covariance certificate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- A scalar common-section coefficient-energy floor and a normal-Gram volume
floor give the standard five-dimensional conditional covariance certificate.
The trace ceiling is deliberately retained as a separate scalar upper-energy
input, since it has a different probabilistic origin from the lower floor. -/
theorem hasEnvFrozenCandidateCert_commonSection_normalGram
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (u : Fin 5 → Fin r → ℝ)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hsections : ∀ e i j, v e i = v e j)
    {energyFloor gamma T sigma : ℝ}
    (henergyFloor : 0 ≤ energyFloor) (hgamma : 0 ≤ gamma)
    (hnormal : ∀ ep ∈ E,
      gamma ≤ (Matrix.gram ℝ
        (initializationEnvironmentDependentFrozenCandidateNormalCovectors n r M u ep)).det)
    (henergy : ∀ ep ∈ E,
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target v ep)
    (htrace : ∀ ep ∈ E,
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
        n r M target v u ep).trace ≤ T)
    (hT : 0 < T)
    (hsigma : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * gamma / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas u sigma E := by
  apply
    hasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn_of_concrete_det_trace_margin
      n r M v htarget hvmeas u E
  · intro ep hep
    have hvariance : 0 ≤ (outerWeightVariance r : ℝ) := by positivity
    have hfactorFloor : 0 ≤ (outerWeightVariance r : ℝ) * energyFloor :=
      mul_nonneg hvariance henergyFloor
    have hfactor :
        (outerWeightVariance r : ℝ) * energyFloor ≤
          (outerWeightVariance r : ℝ) *
            initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
              n r M target v ep :=
      mul_le_mul_of_nonneg_left (henergy ep hep) hvariance
    have hpow : ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 ≤
        ((outerWeightVariance r : ℝ) *
          initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
            n r M target v ep) ^ 5 :=
      pow_le_pow_left₀ hfactorFloor hfactor 5
    calc
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * gamma ≤
          ((outerWeightVariance r : ℝ) *
            initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
              n r M target v ep) ^ 5 * gamma :=
        mul_le_mul_of_nonneg_right hpow hgamma
      _ ≤ (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix
          n r M target v u ep).det :=
        envFrozenCandidateCovariance_det_lower_of_commonEnergy
          n r M target v u hsections ep (hnormal ep hep)
  · exact htrace
  · exact hT
  · exact hsigma

/-- The preceding certificate in the measurable fixed-coordinate volume
chart language.  This is the direct adapter consumed by a future finite
normal-volume atlas and common coefficient-energy tail. -/
theorem hasEnvFrozenCandidateCert_commonSection_coordinateVolume
    (n r M : ℕ) {target : ℝ → ℝ}
    (v : OuterWeightMatrixEnvironment n r → Fin 5 → ℝ → ℝ)
    (htarget : Continuous target)
    (hvmeas : ∀ j,
      Measurable (fun ex : OuterWeightMatrixEnvironment n r × ℝ ↦ v ex.1 j ex.2))
    (a : Fin 5 → Fin r)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    (hsections : ∀ e i j, v e i = v e j)
    {energyFloor gamma T sigma : ℝ}
    (henergyFloor : 0 ≤ energyFloor) (hgamma : 0 ≤ gamma)
    (hnormal : ∀ ep ∈ E,
      gamma ≤ (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M ep.1 a).det)
    (henergy : ∀ ep ∈ E,
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target v ep)
    (htrace : ∀ ep ∈ E,
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target v
        (outerWeightNormalCoordinateTuple r a) ep).trace ≤ T)
    (hT : 0 < T)
    (hsigma : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * gamma / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target v htarget hvmeas (outerWeightNormalCoordinateTuple r a) sigma E := by
  apply
    hasEnvFrozenCandidateCert_commonSection_normalGram
      n r M v htarget hvmeas (outerWeightNormalCoordinateTuple r a) E hsections
      henergyFloor hgamma
  · intro ep hep
    rw [← outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram_eq_candidateNormalGram
      n r M ep.1 ep.2 a]
    exact hnormal ep hep
  · exact henergy
  · exact htrace
  · exact hT
  · exact hsigma

/-- The certificate adapter specialized to the literal replicated
compactified-chord section.  Its continuity and joint measurability inputs
are discharged by the existing environment-selected chord construction. -/
theorem hasEnvFrozenCandidateCert_compactifiedChord_coordinateVolume
    (n r M : ℕ) (target : RealTrigPolynomial) (x y : ℝ) (a : Fin 5 → Fin r)
    (E : Set (OuterWeightMatrixEnvironment n r × (Fin n → Fin r → ℝ)))
    {energyFloor gamma T sigma : ℝ}
    (henergyFloor : 0 ≤ energyFloor) (hgamma : 0 ≤ gamma)
    (hnormal : ∀ ep ∈ E,
      gamma ≤ (outerWeightMatrixEnvironmentHiddenTaylorNormalCoordinateGram n r M ep.1 a).det)
    (henergy : ∀ ep ∈ E,
      energyFloor ≤ initializationEnvironmentDependentFrozenCommonSectionCoefficientEnergy
        n r M target.eval
          (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y) ep)
    (htrace : ∀ ep ∈ E,
      (initializationEnvironmentDependentFrozenCandidateCovarianceMatrix n r M target.eval
        (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
        (outerWeightNormalCoordinateTuple r a) ep).trace ≤ T)
    (hT : 0 < T)
    (hsigma : sigma ^ 2 ≤
      ((outerWeightVariance r : ℝ) * energyFloor) ^ 5 * gamma / T ^ 4) :
    HasEnvironmentDependentFrozenCandidateFiveCovarianceCertificateOn
      n r M target.eval
      (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
      target.continuous_eval
      (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily
        n r 5 x y j)
      (outerWeightNormalCoordinateTuple r a) sigma E := by
  apply hasEnvFrozenCandidateCert_commonSection_coordinateVolume
    n r M (outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y)
    target.continuous_eval
    (fun j ↦ measurable_outerWeightMatrixEnvironmentCompactifiedChordSectionFamily n r 5 x y j)
    a E
  · intro e i j
    rfl
  · exact henergyFloor
  · exact hgamma
  · exact hnormal
  · exact henergy
  · exact htrace
  · exact hT
  · exact hsigma

end

end MMNNTrain
