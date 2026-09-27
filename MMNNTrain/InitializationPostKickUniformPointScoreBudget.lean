import MMNNTrain.InitializationPointScoreFiniteGridLowerCertificate
import MMNNTrain.InitializationPostKickMixedPointScoreGoodEventMeasurable

/-!
# Finite-mesh interface for the literal point-score event

The existing finite-grid certificate gives a fifth-power small-ball tail for
`initializationPointScoreFiniteGridLowerEvent target fixed grid t`, where
`fixed` is a single fixed parameter.  The event needed for mixed-kernel renewal
instead evaluates the score at `(decodeInitialization z).1`, so its fixed
parameters vary with the sample.  These are not interchangeable events.

This file records the sound deterministic mesh promotion and its exact failure
ledger for that decoded event.  It deliberately leaves the decoded-grid tail
as an explicit input: the fixed-parameter finite-grid tail theorem does not
prove it.  On the current full-entry modulus, a mesh fine enough to promote a
score floor `u` from grid threshold `t` must have radius at most
`(t-u)/(sqrt r * C)`, where
`C = (B + n*A + target.coefficientSum) * (n*A*W)`.  At the shared Gaussian
quantiles and logarithmic hidden rank this forces a fine mesh.  A paper-scale
probability estimate must pay for its finite cardinality, but the available
one-point fifth-power theorem is for frozen `fixed` and does not provide the
needed decoded-grid tail.  This file makes no claim that a finite-mesh union
fits the TeX's inverse-log probability budget.  Closing that gap requires a
tail for the sample-dependent decoded grid (and, for the TeX-scale charge, a
source-uniform argument or a sharper modulus).
The compactified diagonal-derivative event is a different event and is not
used here.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The exact point-score lower certificate on a finite source grid, with the
sample's own decoded fixed parameters.  This is the grid event relevant to
`initializationPostKickMixedPointScoreGoodEvent`; it is not the frozen-`fixed`
event used by the existing five-row probability theorem. -/
def initializationPostKickMixedPointScoreFiniteGridLowerEvent
    (target : RealTrigPolynomial) (n r m : ℕ) (grid : Fin m → ℝ) (t : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | z ∈ initializationPointScoreFiniteGridLowerEvent target.eval
    (decodeInitialization z).1 grid t}

/-- Full entry and the decoded finite-grid certificate imply the literal
point-score lower event at every point of `[-1,1]`.  The mesh budget is the
existing full-entry Euclidean score modulus, with no change of score quantity.
-/
theorem initializationPostKickMixedPointScoreFiniteGridLowerEvent_subset_uniform
    {n r m : ℕ} (target : RealTrigPolynomial)
    (B A W H u t mesh : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hn : n ≠ 0) (grid : Fin m → ℝ)
    (hmesh : 0 ≤ mesh) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hcover : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ j, |x - grid j| ≤ mesh)
    (hbudget : u + Real.sqrt (r : ℝ) *
      fullEntryCompactifiedExactScoreCoordinateUpper n B A W target * mesh ≤ t) :
    fullEntryEvent n r B A W H ∩
      initializationPostKickMixedPointScoreFiniteGridLowerEvent target n r m grid t ⊆
    initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2) := by
  intro z hz
  change z ∈ fullEntryEvent n r B A W H ∧
    z ∈ initializationPostKickMixedPointScoreFiniteGridLowerEvent target n r m grid t at hz
  rw [initializationPostKickMixedPointScoreGoodEvent]
  intro x hx
  have hgrid : z ∈ initializationPointScoreFiniteGridLowerEvent target.eval
      (decodeInitialization z).1 grid t := by
    exact hz.2
  exact fullEntryEvent_finiteGridLowerEvent_uniformPointScoreEnergyAtLeast
    B A W H hB hA hW z hz.1 target hn grid mesh u t hmesh hu ht hcover
    hbudget hgrid x hx

/-- The literal uniform point-score failure is paid by full-entry failure and
the failure of the *decoded*-parameter finite-grid certificate.  This ledger
is useful only once the latter tail is supplied; the existing frozen-parameter
five-row estimate cannot be substituted for it. -/
theorem measureReal_initializationPostKickMixedPointScoreGoodEvent_compl_le_of_decodedGrid
    {n r m : ℕ} (target : RealTrigPolynomial)
    (B A W H u t mesh entryFailure gridFailure : ℝ)
    (grid : Fin m → ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hn : n ≠ 0) (hmesh : 0 ≤ mesh) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hcover : ∀ x ∈ Icc (-1 : ℝ) 1, ∃ j, |x - grid j| ≤ mesh)
    (hbudget : u + Real.sqrt (r : ℝ) *
      fullEntryCompactifiedExactScoreCoordinateUpper n B A W target * mesh ≤ t)
    (hentry :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure)
    (hgrid :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickMixedPointScoreFiniteGridLowerEvent
          target n r m grid t)ᶜ ≤ gridFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
      (initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2))ᶜ ≤
        entryFailure + gridFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  have hbad :
      (initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2))ᶜ ⊆
        (fullEntryEvent n r B A W H)ᶜ ∪
          (initializationPostKickMixedPointScoreFiniteGridLowerEvent
            target n r m grid t)ᶜ := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    exact hz
      (initializationPostKickMixedPointScoreFiniteGridLowerEvent_subset_uniform
        target B A W H u t mesh hB hA hW hn grid hmesh hu ht hcover hbudget
        ⟨hnot.1, hnot.2⟩)
  calc
    μ.real (initializationPostKickMixedPointScoreGoodEvent target n r (u ^ 2))ᶜ ≤
        μ.real ((fullEntryEvent n r B A W H)ᶜ ∪
          (initializationPostKickMixedPointScoreFiniteGridLowerEvent
            target n r m grid t)ᶜ) := measureReal_mono hbad (measure_ne_top _ _)
    _ ≤ μ.real (fullEntryEvent n r B A W H)ᶜ +
          μ.real (initializationPostKickMixedPointScoreFiniteGridLowerEvent
            target n r m grid t)ᶜ := measureReal_union_le _ _
    _ ≤ entryFailure + gridFailure := add_le_add hentry hgrid

end

end MMNNTrain
