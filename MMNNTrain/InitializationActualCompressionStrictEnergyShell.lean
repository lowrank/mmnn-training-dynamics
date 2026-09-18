import MMNNTrain.InitializationActualCompressionSpectralCutoff
import MMNNTrain.InitializationStandardizedAmplitudeEnergyShell
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
The economical high-probability shell for the strict complementary actual
compression.

The measurable strict-cutoff split already gives the deterministic estimate
`‖Cₑ ξ₋‖ ≤ τ ‖ξ‖`, where `Cₑ` is the actual finite Hilbert compression and
`ξ₋` is the strict-high complementary amplitude.  Combining it with the
existing standardized-amplitude energy shell supplies an actual-init event on
which the complementary compressed input is small.  This creates a usable
finite-dimensional shell for a later post-kick comparison, without requiring
an `Lp`-valued post-kick reference field or a new concentration inequality.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

private theorem measurable_initializationStandardizedAmplitudeEuclidean_strictCompression
    (n r : ℕ) :
    Measurable (initializationStandardizedOutputAmplitudeEuclideanVector n r) := by
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
    hstandardized

private theorem measurable_initializationActualStrictComplementAmplitude
    (n r M : ℕ) (tau : ℝ) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      (sourceActualCompressionStrictHighComplementMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) := by
  have henvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  exact Matrix.continuous_uncurry_toEuclideanCLM.measurable.comp
    ((measurable_sourceActualCompressionStrictHighComplementMatrix
      (n := n) (r := r) (M := M) tau).comp henvironment).prodMk
      (measurable_initializationStandardizedAmplitudeEuclidean_strictCompression n r)

/-- The squared norm of the actual strict-complement compression is exactly
the finite quadratic form of its measurable coordinate Gram. -/
private theorem sq_norm_actualStrictComplementCompression_eq_coordinateQuadratic
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (tau : ℝ)
    (xi : InitialAmplitudeEuclideanSpace n) :
    ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
      ((sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin xi)‖ ^ 2 =
      inner ℝ
        ((sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e).toEuclideanLin
          ((sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin xi))
        ((sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin xi) := by
  rw [← inner_sourceShiftedLegendreL2HilbertEuclideanGram_self,
    sourceShiftedLegendreL2HilbertEuclideanGram_eq_coordinateGram_toEuclideanLin]

private theorem measurable_actualStrictComplementCompression_coordinateQuadratic
    (n r M : ℕ) (tau : ℝ) :
    Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      inner ℝ
        ((sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M)
          (nonAmplitudeEnvironmentTuple n r z)).toEuclideanLin
          ((sourceActualCompressionStrictHighComplementMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
        ((sourceActualCompressionStrictHighComplementMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) := by
  have henvironment : Measurable (nonAmplitudeEnvironmentTuple n r) := by
    unfold nonAmplitudeEnvironmentTuple
    exact measurable_pi_lambda _ fun j ↦ measurable_pi_apply (j : InitializationCoordinate n r)
  have hcomplement :=
    measurable_initializationActualStrictComplementAmplitude n r M tau
  have hgramAction : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M)
        (nonAmplitudeEnvironmentTuple n r z)).toEuclideanLin
        ((sourceActualCompressionStrictHighComplementMatrix (M := M)
          (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z))) :=
    Matrix.continuous_uncurry_toEuclideanCLM.measurable.comp
      ((measurable_sourceShiftedLegendreHilbertOrthonormalCoordinateGram
        (n := n) (r := r) (M := M)).comp henvironment).prodMk hcomplement
  exact hgramAction.inner hcomplement

/-- The actual-init shell on which the strict-high complementary amplitude
has small finite Hilbert compression.  Its cutoff is the deterministic
product `τ √n B`. -/
def initializationActualCompressionStrictHighComplementCompressionShellEvent
    (n r M : ℕ) (tau B : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ‖sourceShiftedLegendreL2HilbertEuclideanCompression
      (nonAmplitudeEnvironmentTuple n r z) M
      ((sourceActualCompressionStrictHighComplementMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
    tau * (Real.sqrt (n : ℝ) * B)}

/-- Under the natural nonnegative cutoffs, the strict-complement compression
shell is exactly the sublevel set of a measurable finite Gram quadratic form.
This is the finite-dimensional measurability replacement for a nonexistent
parametric `Lp` lifting theorem. -/
theorem initialization_actualStrictComplementCompressionShell_eq_coordinateQuadratic
    (n r M : ℕ) {tau B : ℝ} (htau : 0 ≤ tau) (hB : 0 ≤ B) :
    initializationActualCompressionStrictHighComplementCompressionShellEvent n r M tau B =
      {z | inner ℝ
          ((sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M)
            (nonAmplitudeEnvironmentTuple n r z)).toEuclideanLin
            ((sourceActualCompressionStrictHighComplementMatrix (M := M)
              (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)))
          ((sourceActualCompressionStrictHighComplementMatrix (M := M)
            (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
            (initializationStandardizedOutputAmplitudeEuclideanVector n r z)) ≤
        (tau * (Real.sqrt (n : ℝ) * B)) ^ 2} := by
  ext z
  change ‖sourceShiftedLegendreL2HilbertEuclideanCompression
      (nonAmplitudeEnvironmentTuple n r z) M
      ((sourceActualCompressionStrictHighComplementMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
    tau * (Real.sqrt (n : ℝ) * B) ↔ _
  rw [← sq_norm_actualStrictComplementCompression_eq_coordinateQuadratic]
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg htau (mul_nonneg (Real.sqrt_nonneg _) hB))).symm

/-- The actual strict-complement compression shell is measurable.  Its proof
uses only finite Gram coordinates and continuous finite matrix actions. -/
theorem measurableSet_initializationActualCompressionStrictHighComplementCompressionShellEvent
    (n r M : ℕ) {tau B : ℝ} (htau : 0 ≤ tau) (hB : 0 ≤ B) :
    MeasurableSet
      (initializationActualCompressionStrictHighComplementCompressionShellEvent n r M tau B) := by
  rw [initialization_actualStrictComplementCompressionShell_eq_coordinateQuadratic
    n r M htau hB]
  exact measurableSet_le
    (measurable_actualStrictComplementCompression_coordinateQuadratic n r M tau)
    measurable_const

/-- The existing standardized-amplitude energy shell implies the strict
complementary compression shell.  This is the deterministic bridge that
makes the latter event available at the actual initialization sample. -/
theorem initialization_energyShell_subset_strictComplementCompressionShell
    (n r M : ℕ) {tau B : ℝ} (htau : 0 ≤ tau) :
    initializationStandardizedOutputAmplitudeEnergyShellEvent n r B ⊆
      initializationActualCompressionStrictHighComplementCompressionShellEvent
        n r M tau B := by
  intro z hz
  change ‖sourceShiftedLegendreL2HilbertEuclideanCompression
      (nonAmplitudeEnvironmentTuple n r z) M
      ((sourceActualCompressionStrictHighComplementMatrix (M := M)
        (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z))‖ ≤
    tau * (Real.sqrt (n : ℝ) * B)
  exact (norm_sourceCompression_strictHighComplement_apply_le
    (nonAmplitudeEnvironmentTuple n r z) tau htau
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)).trans
      (mul_le_mul_of_nonneg_left hz htau)

/-- Failure of the actual strict-complement compression shell is bounded by
the project's existing finite standardized-Gaussian coordinate-union tail.
Thus this shell can be included in a later strict-reference comparison event
without paying a new analytic probability estimate. -/
theorem initialization_actualCompressionStrictHighComplementCompressionShell_compl_measure_le
    (n r M : ℕ) (hn : n ≠ 0) {tau B : ℝ} (htau : 0 ≤ tau) (hB : 0 ≤ B) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      (initializationActualCompressionStrictHighComplementCompressionShellEvent
        n r M tau B)ᶜ ≤
      ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) := by
  calc
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationActualCompressionStrictHighComplementCompressionShellEvent
          n r M tau B)ᶜ ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
        (initializationStandardizedOutputAmplitudeEnergyShellEvent n r B)ᶜ :=
      measureReal_mono (Set.compl_subset_compl.mpr
        (initialization_energyShell_subset_strictComplementCompressionShell n r M htau))
    _ ≤ ∑ _k : Fin n, 2 * Real.exp (-B ^ 2 / (2 * (1 / 3 : ℝ))) :=
      initialization_standardizedOutputAmplitudeEnergyShell_compl_measure_le n r hn hB

end

end MMNNTrain
