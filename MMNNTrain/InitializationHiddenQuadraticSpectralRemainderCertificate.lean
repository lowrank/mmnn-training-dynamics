import MMNNTrain.InitializationHiddenQuadraticCovarianceCertificate
import MMNNTrain.InitializationHiddenQuadraticGeneralGaussianTail

/-!
The spectral quadratic-remainder route to the direct hidden-score covariance
certificate.

The good set is now the literal remainder ball, rather than a coordinatewise
amplitude box.  A positive semidefinite quadratic majorant, a diagonalization
preserving the actual amplitude law, and the Chernoff-domain condition charge
its complement directly.  The separate literal row-Gram determinant and trace
bounds supply the five covariance directions.  Thus the only remaining input
is the intended analytic one: uniform majorant, spectral, and row-Gram bounds
on the selected non-amplitude environment event.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A uniform spectral quadratic majorant for the literal hidden-kick
remainder, together with literal row-Gram determinant and trace bounds,
constructs the direct five-dimensional covariance certificate.  The failure
budget is the finite spectral Gaussian Chernoff bound at the requested
remainder radius. -/
noncomputable def
    hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_spectralRemainder
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta d T c : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r Q)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hmajorant : ∀ e ∈ E, ∀ xi,
      ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
        sourceInitialHiddenQuadraticMatrixForm Q xi)
    (hcv : ∀ k, c * spectral.eigenvalue k * (1 / 3 : ℝ) < 1)
    (hdet : ∀ e ∈ E,
      d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det)
    (htrace : ∀ e ∈ E,
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T)
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) * (d / T ^ 4)) :
    HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn n r target v a E sigma delta
      (Real.exp (-(c * delta / 2)) *
        ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹) := by
  apply hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_literalLinearization
    target v a E sigma delta
    (Real.exp (-(c * delta / 2)) *
      ∏ k, (Real.sqrt (1 - c * spectral.eigenvalue k * (1 / 3 : ℝ)))⁻¹) d T
    htarget hv
    (fun e ↦ {xi | ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤ delta})
  · intro e he xi hxi
    exact hxi
  · intro e he
    apply (measure_mono ?_).trans
      (measure_norm_quadraticGaussianImage_ge_chernoff_of_spectralDiagonalization
        Q spectral (sourceInitialHiddenKickQuadraticLiteralRemainder target v a e)
        delta c hn hc (hmajorant e he) hcv)
    intro z hz
    change ¬ ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)‖ ≤ delta at hz
    exact (not_le.mp hz).le
  · exact hdet
  · exact htrace
  · exact hT
  · exact hsigma

end

end MMNNTrain
