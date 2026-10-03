import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickActualResidualStrictSourceSplit
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceFeatureMapHilbertSchmidtComparison

/-!
The vector-specific actual/reference feature-map error in the canonical
strict-reference ridge ledger.

The existing Hilbert--Schmidt comparison controls the whole map.  This file
applies it only to the literal strict-complement amplitude used by the ledger,
so no stronger operator estimate and no additional width factor is introduced.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- When the condition uses the literal frozen-high feature map, its
actual/reference complementary field is bounded by the strict-complement
source norm times the existing direct Hilbert--Schmidt map comparison. -/
theorem norm_initializationPostFirstKickStrictComplementFieldError_le_of_candidate
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (D H E L : ℝ)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ E)
    (hL : 0 ≤ L) (hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L) :
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤
      ‖initializationActualStrictComplement (n := n) (r := r) M tau z‖ *
        (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))) := by
  let high : InitialAmplitudeEuclideanSpace n :=
    (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
  let complement : InitialAmplitudeEuclideanSpace n :=
    initializationActualStrictComplement (n := n) (r := r) M tau z
  have hmap : euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickOutputFeatureEuclideanSynthesis target
          (etaKick n r expansion) z -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high) ≤
      L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))) := by
    simpa only [high] using
      euclideanBasisHilbertSchmidtNorm_initializationPostFirstKickOutputFeature_sub_candidate_le
        target hn tau expansion z D H E L hD hH hE hL hrow
  rw [initializationPostFirstKickStrictComplementFieldError_eq_candidate
    condition hreference z]
  change ‖initializationPostFirstKickOutputFeatureEuclideanSynthesis target
      (etaKick n r expansion) z complement -
    initializationPostFirstKickStrictReferenceCandidateFeatureMap target
      (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high complement‖ ≤ _
  rw [← sub_apply]
  exact (norm_apply_le_norm_mul_euclideanBasisHilbertSchmidtNorm _ complement).trans
    (mul_le_mul_of_nonneg_left hmap (norm_nonneg _))

/-- A supplied scalar bound for the strict-complement source norm turns the
direct map comparison into the exact error component bound needed by the
canonical half-ridge ledger. -/
theorem norm_initializationPostFirstKickStrictComplementFieldError_le_of_candidate_bound
    {n r M : ℕ} {target : RealTrigPolynomial} {tau mu : ℝ} {hmu : 0 < mu}
    {shell : Set (InitializationCoordinate n r → ℝ)} {dimensionBound covarianceError : ℝ}
    (expansion : ℝ)
    (condition : InitializationPostFirstKickStrictReferenceCondition
      target (etaKick n r expansion) M tau mu hmu shell dimensionBound covarianceError)
    (hreference : condition.referenceFeatureMap =
      initializationPostFirstKickStrictReferenceCandidateFeatureMap target (etaKick n r expansion))
    (hn : n ≠ 0) (z : InitializationCoordinate n r → ℝ) (D H E L errorBound : ℝ)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ E)
    (hL : 0 ≤ L) (hrow : ∀ k : Fin n,
      ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L)
    (herror : ‖initializationActualStrictComplement (n := n) (r := r) M tau z‖ *
      (L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E)))) ≤ errorBound) :
    ‖initializationPostFirstKickStrictComplementFieldError condition z‖ ≤ errorBound := by
  exact (norm_initializationPostFirstKickStrictComplementFieldError_le_of_candidate
    expansion condition hreference hn z D H E L hD hH hE hL hrow).trans herror

end

end MMNNTrain
