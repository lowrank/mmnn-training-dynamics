import MMNNTrain.Model.Operators.FiniteSourceRidgeEffectiveDimensionHilbertSchmidt
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceCandidate

/-!
The effective-dimension reduction for the literal frozen-high candidate.

A uniform Hilbert--Schmidt envelope for the candidate feature map is enough
to install the strict-reference effective-dimension premise at the same
ridge.  This isolates the remaining analytic estimate in its natural norm.
-/

namespace MMNNTrain

noncomputable section

/-- A uniform Hilbert--Schmidt bound for the literal frozen-high candidate
gives its uniform ridge effective-dimension bound. -/
theorem initializationPostFirstKickStrictReferenceCandidate_effectiveDimension_le_of_hilbertSchmidt
    (target : RealTrigPolynomial) {n r : ℕ} (eta mu rho : ℝ) (hmu : 0 < mu)
    (hhs : ∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
      euclideanBasisHilbertSchmidtNorm
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high) ≤ rho) :
    ∀ (e : NonAmplitudeEnvironment n r) (high : InitialAmplitudeEuclideanSpace n),
      finiteSourceRidgeEffectiveDimension
        (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
        mu hmu ≤ rho ^ 2 / mu := by
  intro e high
  exact finiteSourceRidgeEffectiveDimension_le_of_hilbertSchmidt_le
    (initializationPostFirstKickStrictReferenceCandidateFeatureMap target eta e high)
    hmu (hhs e high)

end

end MMNNTrain
