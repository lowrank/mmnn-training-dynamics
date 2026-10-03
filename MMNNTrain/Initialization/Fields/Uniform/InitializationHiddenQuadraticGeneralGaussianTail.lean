import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticRemainderAmplitudeTail
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationStandardizedOutputAmplitudeQuadraticUpperChernoff
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
Spectral quadratic-Gaussian tails for the literal hidden-kick remainder.

The hidden-kick remainder is quadratic, rather than Gaussian.  The economical
route to an upper tail is therefore to majorize its norm by a positive
semidefinite quadratic form in the standardized amplitude, diagonalize that
form, and apply the already formalized scalar Gaussian Chernoff inequality.

The record below deliberately keeps the only non-algebraic bridge explicit:
the orthogonal change of coordinates must preserve the actual standardized
amplitude law.  For the centered isotropic finite-dimensional Gaussian this
is a standard consequence of `ProbabilityTheory.stdGaussian_map`; connecting
the project's `N(0, I / 3)` amplitude law to that API is left as a separate,
reusable law-identification lemma.  No uniform coefficient, trace, operator,
or probability estimate is claimed here.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The Euclidean quadratic form associated with a finite source-amplitude
matrix.  A positive semidefinite majorant for the degree-two remainder has
this form. -/
noncomputable def sourceInitialHiddenQuadraticMatrixForm
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (xi : InitialAmplitudeEuclideanSpace n) : ℝ :=
  inner ℝ xi (Q.toEuclideanLin xi)

/-- Spectral data for a positive semidefinite quadratic majorant of a hidden
remainder.  `diagonalizes` uses an orthogonal coordinate map, while
`invariant` records its Gaussian rotation invariance in the actual
initialization probability space. -/
structure HasSourceInitialHiddenQuadraticSpectralDiagonalization
    (n r : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) : Type where
  posSemidef : Q.PosSemidef
  diagonalizer :
    InitialAmplitudeEuclideanSpace n ≃ₗᵢ[ℝ] InitialAmplitudeEuclideanSpace n
  eigenvalue : Fin n → ℝ
  eigenvalue_nonneg : ∀ k, 0 ≤ eigenvalue k
  diagonalizes : ∀ xi,
    sourceInitialHiddenQuadraticMatrixForm Q xi =
      ∑ k, eigenvalue k * (diagonalizer xi) k ^ 2
  invariant : HasLaw
    (fun z : InitializationCoordinate n r → ℝ ↦
      diagonalizer (initializationStandardizedOutputAmplitudeEuclideanVector n r z))
    ((initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).map
        (initializationStandardizedOutputAmplitudeEuclideanVector n r))
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))

/-- A norm majorized by a spectrally diagonalized positive semidefinite
quadratic form has the exact finite Gaussian Chernoff upper tail.  This is a
genuine reduction of a possibly non-diagonal quadratic form to the existing
diagonal amplitude theorem; the majorization and spectral data remain
explicit analytic inputs. -/
theorem measureReal_norm_quadraticGaussianImage_ge_chernoff_of_spectralDiagonalization
    {n r : ℕ} {F : Type*} [NormedAddCommGroup F]
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q)
    (R : InitialAmplitudeEuclideanSpace n → F) (threshold c : ℝ) (hn : n ≠ 0)
    (hc : 0 ≤ c)
    (hmajorant : ∀ xi, ‖R xi‖ ≤ sourceInitialHiddenQuadraticMatrixForm Q xi)
    (hcv : ∀ k, c * spectral.eigenvalue k * (1 / 3 : ℝ) < 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ ‖R (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤
      Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹ := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let xi : (InitializationCoordinate n r → ℝ) → InitialAmplitudeEuclideanSpace n :=
    initializationStandardizedOutputAmplitudeEuclideanVector n r
  have hphysical : Measurable (initializationOutputAmplitudeVector n r) := by
    change Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      fun k ↦ z (.outputAmplitude k))
    exact measurable_pi_lambda _ fun k ↦ measurable_pi_apply _
  have hstandardized : Measurable (initializationStandardizedOutputAmplitudeVector n r) :=
    (initialAmplitudeStandardizationContinuousLinearMap n).continuous.measurable.comp hphysical
  have hxi : Measurable xi := by
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.continuous.measurable.comp
      hstandardized
  have hxiLaw : HasLaw xi (P.map xi) P := ⟨hxi.aemeasurable, rfl⟩
  have hrotatedLaw : HasLaw (fun z ↦ spectral.diagonalizer (xi z)) (P.map xi) P := by
    simpa only [P, xi] using spectral.invariant
  have hcoordinate (k : Fin n) : Measurable (fun x : InitialAmplitudeEuclideanSpace n ↦ x k) := by
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).measurable
  have henergy : Measurable (fun x : InitialAmplitudeEuclideanSpace n ↦
      ∑ k, spectral.eigenvalue k * x k ^ 2) := by
    apply Finset.measurable_sum
    intro k _
    exact measurable_const.mul ((hcoordinate k).pow_const 2)
  have henergySet : MeasurableSet {x : InitialAmplitudeEuclideanSpace n |
      threshold ≤ ∑ k, spectral.eigenvalue k * x k ^ 2} :=
    measurableSet_le measurable_const henergy
  have hrotate :
      P.real {z | threshold ≤ ∑ k,
        spectral.eigenvalue k * (spectral.diagonalizer (xi z)) k ^ 2} =
      P.real {z | threshold ≤ ∑ k, spectral.eigenvalue k * (xi z) k ^ 2} := by
    calc
      P.real {z | threshold ≤ ∑ k,
          spectral.eigenvalue k * (spectral.diagonalizer (xi z)) k ^ 2} =
          (P.map xi).real {x | threshold ≤ ∑ k, spectral.eigenvalue k * x k ^ 2} :=
        hrotatedLaw.measureReal_eq henergySet
      _ = P.real {z | threshold ≤ ∑ k, spectral.eigenvalue k * (xi z) k ^ 2} :=
        (hxiLaw.measureReal_eq henergySet).symm
  have hmajorantSubset :
      {z | threshold ≤ ‖R (xi z)‖} ⊆
        {z | threshold ≤ sourceInitialHiddenQuadraticMatrixForm Q (xi z)} := by
    intro z hz
    exact hz.trans (hmajorant (xi z))
  have hdiagonalSet :
      {z | threshold ≤ sourceInitialHiddenQuadraticMatrixForm Q (xi z)} =
        {z | threshold ≤ ∑ k,
          spectral.eigenvalue k * (spectral.diagonalizer (xi z)) k ^ 2} := by
    ext z
    change (threshold ≤ sourceInitialHiddenQuadraticMatrixForm Q (xi z)) ↔ _
    rw [spectral.diagonalizes]
    simp only [Set.mem_setOf_eq]
  calc
    P.real {z | threshold ≤ ‖R (xi z)‖} ≤
        P.real {z | threshold ≤ sourceInitialHiddenQuadraticMatrixForm Q (xi z)} :=
      measureReal_mono hmajorantSubset
    _ = P.real {z | threshold ≤ ∑ k,
        spectral.eigenvalue k * (spectral.diagonalizer (xi z)) k ^ 2} := by
      rw [hdiagonalSet]
    _ = P.real {z | threshold ≤ ∑ k, spectral.eigenvalue k * (xi z) k ^ 2} := hrotate
    _ ≤ Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹ := by
      simpa [P, xi, initializationStandardizedOutputAmplitudeEuclideanVector] using
        initialization_standardizedOutputAmplitude_weighted_sq_measureReal_ge_chernoff
          n r hn spectral.eigenvalue threshold c hc spectral.eigenvalue_nonneg hcv

/-- The same spectral quadratic-Gaussian tail in the extended-nonnegative
measure form consumed by initialization certificates. -/
theorem measure_norm_quadraticGaussianImage_ge_chernoff_of_spectralDiagonalization
    {n r : ℕ} {F : Type*} [NormedAddCommGroup F]
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q)
    (R : InitialAmplitudeEuclideanSpace n → F) (threshold c : ℝ) (hn : n ≠ 0)
    (hc : 0 ≤ c)
    (hmajorant : ∀ xi, ‖R xi‖ ≤ sourceInitialHiddenQuadraticMatrixForm Q xi)
    (hcv : ∀ k, c * spectral.eigenvalue k * (1 / 3 : ℝ) < 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | threshold ≤ ‖R (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤
      ENNReal.ofReal (Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let event : Set (InitializationCoordinate n r → ℝ) :=
    {z | threshold ≤ ‖R (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖}
  have hreal : P.real event ≤ Real.exp (-(c * threshold / 2)) *
      ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹ := by
    simpa only [P, event] using
      measureReal_norm_quadraticGaussianImage_ge_chernoff_of_spectralDiagonalization
        Q spectral R threshold c hn hc hmajorant hcv
  have hfinite : P event ≠ ∞ := MeasureTheory.measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfinite]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using hreal)

/-- Applied to the literal degree-two hidden-kick remainder, a PSD quadratic
majorant and its spectral data produce a finite Gaussian Chernoff tail.  The
remaining analytic task is to prove such a majorant uniformly on the desired
environment event with manuscript-scale eigenvalue bounds. -/
theorem
    measureReal_literalQuadraticRemainder_ge_chernoff_of_spectralMajorant
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (Q : Matrix (Fin n) (Fin n) ℝ)
    (spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q)
    (threshold c : ℝ) (hn : n ≠ 0) (hc : 0 ≤ c)
    (hmajorant : ∀ xi,
      ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
        sourceInitialHiddenQuadraticMatrixForm Q xi)
    (hcv : ∀ k, c * spectral.eigenvalue k * (1 / 3 : ℝ) < 1) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).real
      {z | threshold ≤ ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e
        (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} ≤
      Real.exp (-(c * threshold / 2)) *
        ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹ := by
  exact measureReal_norm_quadraticGaussianImage_ge_chernoff_of_spectralDiagonalization
    Q spectral (sourceInitialHiddenKickQuadraticLiteralRemainder target v a e)
    threshold c hn hc hmajorant hcv

end

end MMNNTrain
