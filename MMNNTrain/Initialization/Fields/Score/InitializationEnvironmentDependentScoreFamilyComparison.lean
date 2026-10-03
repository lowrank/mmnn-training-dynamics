import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyComparison
import MMNNTrain.Initialization.Fields.FrozenTaylor.InitializationFrozenHiddenTaylorCandidateScoreFamilyIntegrable
import MMNNTrain.Initialization.Fields.Score.InitializationFrozenScaledFactorialHiddenTaylorCandidateScoreFamilyComparison

/-!
Exact-to-frozen comparison for source sections selected by the exposed
outer-weight environment.

Compactified point and chord kernels depend on the random fixed block, which
is contained in this environment.  This file makes that dependence explicit
at the deterministic comparison layer; it does not yet assert a conditional
law for the resulting dependent candidate family.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The exact five-score family for sections selected from the exposed
outer-weight environment. -/
def initializationEnvironmentDependentActualHiddenKickScoreFamily
    (n r q : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (a : Fin q → Fin r) (z : InitializationCoordinate n r → ℝ) : Fin q → ℝ :=
  initializationActualHiddenKickScoreFamily n r q target
    (v (outerWeightMatrixEnvironmentTuple n r z)) a z

/-- The frozen hidden-Taylor candidate for the same environment-selected
family.  The selector is evaluated only at the exposed environment. -/
def initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
    (n r M q : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (a : Fin q → Fin r) (z : InitializationCoordinate n r → ℝ) : Fin q → ℝ :=
  initializationFrozenHiddenTaylorCandidateScoreFamily n r M q target
    (v (outerWeightMatrixEnvironmentTuple n r z)) (initializationCoordinateCovectorFamily a) z

/-- At every raw sample, the environment-selected exact family is the
ordinary exact family evaluated at that sample's exposed section choice. -/
theorem initializationEnvironmentDependentActualHiddenKickScoreFamily_apply
    {n r q : ℕ} (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (a : Fin q → Fin r) (z : InitializationCoordinate n r → ℝ) (j : Fin q) :
    initializationEnvironmentDependentActualHiddenKickScoreFamily n r q target v a z j =
      initializationActualHiddenKickScoreFamily n r q target
        (v (outerWeightMatrixEnvironmentTuple n r z)) a z j := by
  rfl

/-- The environment-selected frozen family is the existing frozen candidate
at the exposed section choice. -/
theorem initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily_apply
    {n r M q : ℕ} (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ)
    (a : Fin q → Fin r) (z : InitializationCoordinate n r → ℝ) (j : Fin q) :
    initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily n r M q target v a z j =
      initializationFrozenHiddenTaylorCandidateScoreFamily n r M q target
        (v (outerWeightMatrixEnvironmentTuple n r z)) (initializationCoordinateCovectorFamily a)
        z j := by
  rfl

/-- On the factorial hidden-good event, the exact environment-selected family
has the same coordinatewise Taylor comparison as a fixed family.  Fiberwise
continuity and boundedness of the selector are the only additional inputs. -/
theorem abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_candidate_le
    {n r q : ℕ} (B A W H R V : ℝ) {z : InitializationCoordinate n r → ℝ}
    (hcenter : 1 ≤ ((n : ℝ) + 1) * H) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hz : z ∈ initializationFullEntryFactorialCauchyHiddenGoodEvent n r B A W H)
    (M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ) (a : Fin q → Fin r)
    (htarget : Continuous target)
    (hv : ∀ e j, Continuous (v e j))
    (hresidual : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ j : Fin q, ∀ y ∈ Icc (-1 : ℝ) 1,
      |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V) :
    ∀ j,
      |initializationEnvironmentDependentActualHiddenKickScoreFamily n r q target v a z j -
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
          n r M q target v a z j| ≤
        initializationFullEntryHiddenTaylorScoreComparisonError W H R V z M := by
  let vz := v (outerWeightMatrixEnvironmentTuple n r z)
  have hintegrable :=
    initializationFrozenHiddenTaylorCandidateScoreFamilyComparison_integrable_of_continuous
      z M target vz a htarget (hv (outerWeightMatrixEnvironmentTuple n r z))
  intro j
  simpa only [initializationEnvironmentDependentActualHiddenKickScoreFamily,
    initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily, vz] using
    (abs_initializationActualHiddenKickScoreFamily_sub_candidateScoreFamily_le
      B A W H R V hcenter hW hR hz M target vz a hresidual hsection
      hintegrable.1 hintegrable.2 j)

/-- The environment-selected literal score has the calibrated scaled-factorial
comparison on the rescaled all-order hidden-good event. -/
theorem abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_scaledFactorialCandidate_le
    {n r q : ℕ} (B A W H R V : ℝ) {L : ℝ}
    {z : InitializationCoordinate n r → ℝ}
    (hL : 1 ≤ L) (hcenter : 1 ≤ ((n : ℝ) + 1) * H)
    (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hz : z ∈ initializationFullEntryScaledFactorialCauchyHiddenGoodEvent n r B A W H L)
    (M : ℕ) (target : ℝ → ℝ)
    (v : OuterWeightMatrixEnvironment n r → Fin q → ℝ → ℝ) (a : Fin q → Fin r)
    (htarget : Continuous target) (hv : ∀ e j, Continuous (v e j))
    (hresidual : ∀ y ∈ Icc (-1 : ℝ) 1,
      |initialResidualOffset (nonAmplitudeEnvironmentTuple n r z) target y| ≤ R)
    (hsection : ∀ j : Fin q, ∀ y ∈ Icc (-1 : ℝ) 1,
      |v (outerWeightMatrixEnvironmentTuple n r z) j y| ≤ V) :
    ∀ j,
      |initializationEnvironmentDependentActualHiddenKickScoreFamily n r q target v a z j -
        initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily
          n r M q target v a z j| ≤
        initializationScoreComparisonErrorOfTail
          (∑ k, |(decodeInitialization z).2.outputAmplitude k|) W R V
          (initializationFullEntryScaledFactorialCauchyHiddenTaylorPhaseTail n r L W H M) := by
  let vz := v (outerWeightMatrixEnvironmentTuple n r z)
  have hintegrable :=
    initializationFrozenHiddenTaylorCandidateScoreFamilyComparison_integrable_of_continuous
      z M target vz a htarget (hv (outerWeightMatrixEnvironmentTuple n r z))
  intro j
  simpa only [initializationEnvironmentDependentActualHiddenKickScoreFamily,
    initializationEnvironmentDependentFrozenHiddenTaylorCandidateScoreFamily, vz] using
    (abs_initializationActualHiddenKickScoreFamily_sub_scaledFactorialCandidateScoreFamily_le
      B A W H R V hL hcenter hW hR hz M target vz a hresidual hsection
      hintegrable.1 hintegrable.2 j)

#print axioms abs_initializationEnvironmentDependentActualHiddenKickScoreFamily_sub_scaledFactorialCandidate_le

end

end MMNNTrain
