import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticEnergyMajorant
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticSpectralTraceCertificate

/-!
The concrete coefficient-energy trace certificate for the hidden quadratic
remainder.

The energy-majorant matrix is literal, and its deterministic norm majorization
has already been proved.  This wrapper therefore removes the generic matrix
and generic-majorant hypotheses from the trace-effective spectral certificate.
The remaining spectral, tail-calibration, and row-Gram hypotheses are the
actual analytic inputs needed for the sharp initialization path.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- The literal coefficient-energy quadratic majorant, together with an
environment-indexed spectral trace tail, constructs the direct five-dimensional
hidden-score covariance certificate.  No separate PSD or norm-majorization
premise appears: both are built into the chosen energy-majorant matrix. -/
noncomputable def
    hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_energyTraceRemainderFamily
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta d T c : ℝ)
    (spectral : ∀ e ∈ E,
      HasSourceInitialHiddenQuadraticSpectralDiagonalization n r
        (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e))
    (traceBound : NonAmplitudeEnvironment n r → ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hhalf_domain : ∀ e (he : e ∈ E) k,
      0 ≤ c * (spectral e he).eigenvalue k * (1 / 3 : ℝ) ∧
        c * (spectral e he).eigenvalue k * (1 / 3 : ℝ) ≤ 1 / 2)
    (heigenvalue_sum : ∀ e (he : e ∈ E),
      (∑ k, (spectral e he).eigenvalue k) ≤ traceBound e)
    (hexp_tail : ∀ e (he : e ∈ E),
      Real.exp (-(c * delta / 2) + c * traceBound e / 3) ≤ eta)
    (hdet : ∀ e ∈ E,
      d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det)
    (htrace : ∀ e ∈ E,
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T)
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) * (d / T ^ 4)) :
    HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn n r target v a E sigma delta
      eta := by
  apply
    hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_spectralTraceRemainderFamily
      target v a E sigma delta eta d T c
    (fun e ↦ sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e)
    spectral traceBound hn hc htarget hv
  · intro e he xi
    exact norm_sourceInitialHiddenKickQuadraticLiteralRemainder_le_energyMajorant
      target v a e xi
  · exact hhalf_domain
  · exact heigenvalue_sum
  · exact hexp_tail
  · exact hdet
  · exact htrace
  · exact hT
  · exact hsigma

end

end MMNNTrain
