import MMNNTrain.InitializationTargetProjectionDirectTaylorHighShellFiveTailProbability
import MMNNTrain.InitializationTrigonometricFiveDiagonalTailEventually

/-!
The diagonal Gaussian-chord five-test tail in a probability-facing form.

The strict limiting five-test determinant and the diagonal mesh ledger already
give a fixed normalized determinant floor whose bad-event probability is below
every inverse-logarithmic tolerance.  This file packages that unconditional
tail and inserts it into the existing projected-high-shell ledger.  The
remaining width-dependent full-entry, small-ball, and amplitude choices are
kept as an explicit eventual scalar premise.
-/

namespace MMNNTrain

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace RealTrigPolynomial

/-- A fixed normalized five-test determinant floor with its diagonal
inverse-logarithmic complement tail. -/
structure DiagonalGaussianChordFiveTestTailCertificate (target : RealTrigPolynomial) where
  normalizedDetFloor : ℝ
  normalizedDetFloor_pos : 0 < normalizedDetFloor
  eventually_compl_lt_logarithmicTailTolerance :
    ∀ D : ℝ, 0 ≤ D → ∀ᶠ t : ℕ in atTop,
      ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
        (nonAmplitudeEnvironmentTuple t t)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
          ((normalizedDetFloor / 2500) ^ 5))ᶜ < logarithmicTailTolerance t D

/-- One positive normalized determinant floor has a diagonal five-test
complement bound at every prescribed inverse-logarithmic rate. -/
theorem exists_pos_eventually_diagonalGaussianChordFiveTestTail_le_logarithmicTailTolerance
    (target : RealTrigPolynomial) :
    ∃ d : ℝ, 0 < d ∧ ∀ D : ℝ, 0 ≤ D → ∀ᶠ t : ℕ in atTop,
      ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
        (nonAmplitudeEnvironmentTuple t t)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
          ((d / 2500) ^ 5))ᶜ ≤ logarithmicTailTolerance t D := by
  obtain ⟨d, hd, htail⟩ :=
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_lt_logarithmicTailTolerance
      target
  refine ⟨d, hd, ?_⟩
  intro D hD
  exact (htail D hD).mono fun _ hbound ↦ hbound.le

/-- The implemented diagonal reference-margin and mesh calculations supply an
unconditional five-test tail certificate. -/
theorem nonempty_diagonalGaussianChordFiveTestTailCertificate
    (target : RealTrigPolynomial) :
    Nonempty (DiagonalGaussianChordFiveTestTailCertificate target) := by
  obtain ⟨d, hd, htail⟩ :=
    exists_pos_eventually_sourceTrigonometricFiveRowGramDetEvent_compl_lt_logarithmicTailTolerance
      target
  exact ⟨{
    normalizedDetFloor := d
    normalizedDetFloor_pos := hd
    eventually_compl_lt_logarithmicTailTolerance := htail
  }⟩

/-- The strict diagonal five-test tail may be consumed by probability lemmas
which use a weak upper bound. -/
theorem DiagonalGaussianChordFiveTestTailCertificate.eventually_compl_le_logarithmicTailTolerance
    {target : RealTrigPolynomial}
    (certificate : DiagonalGaussianChordFiveTestTailCertificate target)
    (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
        (nonAmplitudeEnvironmentTuple t t)).real
        (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
          ((certificate.normalizedDetFloor / 2500) ^ 5))ᶜ ≤ logarithmicTailTolerance t D :=
  (certificate.eventually_compl_lt_logarithmicTailTolerance D hD).mono fun _ htail ↦ htail.le

/-- An independently established eventual scalar schedule can be conjoined
with the diagonal five-test tail without changing its determinant threshold. -/
theorem
    DiagonalGaussianChordFiveTestTailCertificate.eventually_and_compl_le_logarithmicTailTolerance
    {target : RealTrigPolynomial}
    (certificate : DiagonalGaussianChordFiveTestTailCertificate target)
    {P : ℕ → Prop} (hP : ∀ᶠ t : ℕ in atTop, P t) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop,
      P t ∧
        ((initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).map
          (nonAmplitudeEnvironmentTuple t t)).real
          (sourceTrigonometricFiveOutputAnalysisRowGramDetEvent (n := t) (r := t)
            ((certificate.normalizedDetFloor / 2500) ^ 5))ᶜ ≤ logarithmicTailTolerance t D :=
  hP.and (certificate.eventually_compl_le_logarithmicTailTolerance D hD)

/-- The fixed diagonal five-test tail closes the row-determinant component of
the projected-high-shell probability ledger.  The premise records exactly the
remaining scalar schedule: this theorem makes no claim that those independent
full-entry, small-ball, or amplitude conditions have already been calibrated. -/
theorem eventually_fullEntryDirectTaylorHighShell_prob_lower_of_diagonalGaussianChordFiveTestTail
    (target : RealTrigPolynomial)
    (certificate : DiagonalGaussianChordFiveTestTailCertificate target)
    (B A W H delta tau amplitudeCap residualFloor sigma : ℕ → ℝ)
    {D : ℝ} (hD : 0 ≤ D)
    (hparameters : ∀ᶠ t : ℕ in atTop,
      0 ≤ B t ∧ 0 ≤ A t ∧ 0 ≤ W t ∧ 0 ≤ H t ∧ t ≠ 0 ∧ 0 < delta t ∧ 0 < tau t ∧
        0 < sigma t ∧ sigma t ^ 2 ≤ ((certificate.normalizedDetFloor / 2500) ^ 5) / 1875 ∧
          0 ≤ amplitudeCap t) :
    ∀ᶠ t : ℕ in atTop,
      1 - (fullEntryGaussianFailureBudget t t (B t) (A t) (W t) (H t) +
        logarithmicTailTolerance t D +
        ((ENNReal.ofReal ((√(2 * Real.pi) * sigma t)⁻¹) *
          ENNReal.ofReal (2 * residualFloor t)) ^ 5).toReal +
        ∑ _k : Fin t, 2 * Real.exp (-amplitudeCap t ^ 2 / (2 * (1 / 3 : ℝ)))) ≤
      (initializationProbabilitySpace t t : Measure (InitializationCoordinate t t → ℝ)).real
        (fullEntryDirectTaylorHighResidualShellEvent target (B t) (A t) (W t) (H t)
          (delta t) (tau t)
          ((1 + delta t + tau t) * (Real.sqrt (t : ℝ) * amplitudeCap t))
          (Real.sqrt (t : ℝ) * amplitudeCap t) (residualFloor t)) := by
  filter_upwards [hparameters,
    certificate.eventually_compl_le_logarithmicTailTolerance D hD] with t hparameters htail
  rcases hparameters with ⟨hB, hA, hW, hH, ht, hdelta, htau, hsigma, hsigma_lower, hamp⟩
  exact fullEntryDirectTaylorHighShell_prob_lower_of_trigonometricFiveTail
    target (n := t) (r := t) (B := B t) (A := A t) (W := W t) (H := H t)
    (rowDetThreshold := (certificate.normalizedDetFloor / 2500) ^ 5)
    (delta := delta t) (tau := tau t) (amplitudeCap := amplitudeCap t)
    (residualFloor := residualFloor t) (sigma := sigma t)
    (tailBound := logarithmicTailTolerance t D)
    hB hA hW hH ht hdelta htau hsigma hsigma_lower hamp htail

end RealTrigPolynomial

end

end MMNNTrain
