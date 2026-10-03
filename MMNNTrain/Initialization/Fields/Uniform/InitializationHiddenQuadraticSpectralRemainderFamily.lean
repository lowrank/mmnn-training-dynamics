import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticCovarianceCertificate
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticGeneralGaussianTail

/-!
The environment-indexed spectral quadratic-remainder route to the direct
hidden-score covariance certificate.

Unlike the fixed-matrix spectral wrapper, this file lets the positive
semidefinite quadratic majorant depend on the frozen non-amplitude
environment.  No measurability of that family is needed for the fiberwise
certificate: each fiber is charged by its own literal Gaussian Chernoff tail,
and one explicit uniform tail envelope is what the final certificate retains.
The determinant and trace premises remain those of the literal row Gram.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The finite Gaussian Chernoff charge supplied by one spectral quadratic
majorant at a specified remainder radius. -/
def sourceInitialHiddenQuadraticSpectralChernoffTail
    {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q)
    (threshold c : ℝ) : ℝ :=
  Real.exp (-(c * threshold / 2)) *
    ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹

/-- Environment-indexed spectral quadratic majorants construct the same
direct five-dimensional covariance certificate as a fixed majorant.  The
only extra input is a uniform envelope for the fiberwise Chernoff charges;
the Chernoff-domain condition, literal majorant, and literal row-Gram
determinant/trace estimates all remain explicit analytic hypotheses. -/
noncomputable def
    hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_spectralRemainderFamily
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta d T c : ℝ)
    (Q : NonAmplitudeEnvironment n r → Matrix (Fin n) (Fin n) ℝ)
    (spectral : ∀ e ∈ E,
      HasSourceInitialHiddenQuadraticSpectralDiagonalization n r (Q e))
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hmajorant : ∀ e ∈ E, ∀ xi,
      ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
        sourceInitialHiddenQuadraticMatrixForm (Q e) xi)
    (hcv : ∀ e (he : e ∈ E) k,
      c * (spectral e he).eigenvalue k * (1 / 3 : ℝ) < 1)
    (htail : ∀ e (he : e ∈ E),
      sourceInitialHiddenQuadraticSpectralChernoffTail (spectral e he) delta c ≤ eta)
    (hdet : ∀ e ∈ E,
      d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det)
    (htrace : ∀ e ∈ E,
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T)
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) * (d / T ^ 4)) :
    HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn n r target v a E sigma delta
      eta := by
  apply hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_literalLinearization
    target v a E sigma delta eta d T htarget hv
    (fun e ↦ {xi | ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤ delta})
  · intro e he xi hxi
    exact hxi
  · intro e he
    calc
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
          {z | initializationStandardizedOutputAmplitudeEuclideanVector n r z ∈
            ({xi | ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤ delta})ᶜ} ≤
          (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
            {z | delta ≤ ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e
              (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖} := by
        apply measure_mono
        intro z hz
        change ¬ ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ delta at hz
        exact (not_le.mp hz).le
      _ ≤ ENNReal.ofReal
          (sourceInitialHiddenQuadraticSpectralChernoffTail (spectral e he) delta c) := by
        simpa only [sourceInitialHiddenQuadraticSpectralChernoffTail] using
          measure_norm_quadraticGaussianImage_ge_chernoff_of_spectralDiagonalization
            (Q e) (spectral e he)
            (sourceInitialHiddenKickQuadraticLiteralRemainder target v a e)
            delta c hn hc (hmajorant e he) (hcv e he)
      _ ≤ ENNReal.ofReal eta := ENNReal.ofReal_le_ofReal (htail e he)
  · exact hdet
  · exact htrace
  · exact hT
  · exact hsigma

end

end MMNNTrain
