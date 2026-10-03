import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceGoodEventRate

/-!
The paired deterministic-and-probabilistic certificate for the literal
post-kick strict reference.

The common shell, its covariance condition, and its three-charge probability
ledger are packaged together.  The package deliberately retains the two real
analytic inputs: a uniform effective-dimension estimate and the selected
strict-complement Hilbert--Schmidt scale bound.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The real three-charge failure budget of the literal strict-reference
shell: full entry, full source output, and strict complement. -/
def initializationPostKickStrictReferenceFailureBudget
    (n r : ℕ) (B A W H δ sourceD tailD : ℝ) : ℝ :=
  fullEntryGaussianFailureBudget n r B A W H +
    logarithmicTailTolerance n sourceD +
      (2 * δ + logarithmicTailTolerance n tailD)

/-- The deterministic frozen-high covariance error furnished by the literal
full-entry/source-tail shell. -/
def initializationPostKickStrictReferenceCovarianceError
    (target : RealTrigPolynomial) (r : ℕ) (expansion B W fullRadius complementRadius : ℝ) : ℝ :=
  2 * ((r : ℝ) * W * (Real.sqrt (r : ℝ) * |expansion| *
    (2 * complementRadius *
      (B + target.coefficientSum +
        2 * (fullRadius + complementRadius) + complementRadius))))

/-- A strict-reference condition paired with a real lower probability for
the exact shell on which it holds. -/
structure InitializationPostKickStrictReferenceCertificate
    (target : RealTrigPolynomial) {n r : ℕ} (eta : ℝ) (M : ℕ) (tau mu : ℝ)
    (hmu : 0 < mu) (shell : Set (InitializationCoordinate n r → ℝ))
    (dimensionBound covarianceError failureCharge : ℝ) where
  condition : InitializationPostFirstKickStrictReferenceCondition target eta M tau mu hmu shell
    dimensionBound covarianceError
  good_probability : 1 - failureCharge ≤
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real shell

/-- The general-`δ` strict-reference certificate.  All pointwise shell
bounds are now literal consequences of the common event; its only non-scalar
analytic premise is the uniform effective-dimension estimate.  The remaining
scale premise is precisely the strict-complement Hilbert--Schmidt budget used
by the Markov ledger. -/
noncomputable def generalDelta_logDegree_strictReferenceCertificate
    (target : RealTrigPolynomial) (n r : ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    {B A W H δ meshD tolerance tau scaleA sourceD tailD mu expansion dimensionBound : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hmeshD : 0 < meshD)
    (htolerance : 0 < tolerance) (htau : 0 ≤ tau)
    (hsourceD : 0 ≤ sourceD) (htailD : 0 ≤ tailD)
    (hlog : 1 < Real.log (n : ℝ)) (hmu : 0 < mu)
    (hscale : tolerance + tau * Real.sqrt (((r + 1) *
      (generalDeltaStrictTailDegree n r δ meshD tolerance + 1) : ℕ) : ℝ) ≤
        (Real.log (n : ℝ)) ^ scaleA)
    (hhigh : ∀ z, z ∈ initializationPostKickStrictReferenceGoodEvent n r
      (generalDeltaStrictTailDegree n r δ meshD tolerance) B A W H tau
        (sourceOutputMarkovRadius n sourceD)
        (strictComplementMarkovRadius n scaleA tailD) →
      ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationActualStrictEnvironmentHigh
            (M := generalDeltaStrictTailDegree n r δ meshD tolerance) tau z).2‖ ≤
        sourceOutputMarkovRadius n sourceD + strictComplementMarkovRadius n scaleA tailD)
    (heffectiveDimension : ∀ (e : NonAmplitudeEnvironment n r)
      (high : InitialAmplitudeEuclideanSpace n),
      finiteSourceRidgeEffectiveDimension
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap
          target (etaKick n r expansion) e high)
        mu hmu ≤ dimensionBound) :
    InitializationPostKickStrictReferenceCertificate target (etaKick n r expansion)
      (generalDeltaStrictTailDegree n r δ meshD tolerance) tau mu hmu
      (initializationPostKickStrictReferenceGoodEvent n r
        (generalDeltaStrictTailDegree n r δ meshD tolerance) B A W H tau
        (sourceOutputMarkovRadius n sourceD)
        (strictComplementMarkovRadius n scaleA tailD))
      dimensionBound
      (initializationPostKickStrictReferenceCovarianceError target r expansion B W
        (sourceOutputMarkovRadius n sourceD)
        (strictComplementMarkovRadius n scaleA tailD))
      (initializationPostKickStrictReferenceFailureBudget n r B A W H δ sourceD tailD) := by
  refine
    { condition := ?_
      good_probability := ?_ }
  · simpa only [initializationPostKickStrictReferenceCovarianceError] using
      initializationPostKickStrictReferenceCondition_of_goodEvent
        target hn tau expansion mu hmu B A W H hW dimensionBound
        (sourceOutputMarkovRadius n sourceD)
        (strictComplementMarkovRadius n scaleA tailD) hhigh heffectiveDimension
  · simpa only [initializationPostKickStrictReferenceFailureBudget] using
      generalDelta_logDegree_strictReferenceGoodEvent_lower n r hn hr
        hB hA hW hH hδ hδone hmeshD htolerance htau hsourceD htailD hlog
        (add_nonneg htolerance.le (mul_nonneg htau (Real.sqrt_nonneg _))) hscale

end

end MMNNTrain
