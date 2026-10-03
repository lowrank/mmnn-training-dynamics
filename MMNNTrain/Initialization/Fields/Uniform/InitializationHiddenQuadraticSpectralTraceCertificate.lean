import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticSpectralChernoffTrace

/-!
The trace-effective, environment-indexed spectral remainder certificate.

This file composes the literal spectral-remainder family with the deterministic
half-domain Chernoff-to-trace estimate.  It does not make the missing analytic
inputs implicit: the quadratic majorant, spectral family, half-domain,
eigenvalue-sum/trace comparison, exponential tail budget, and literal row-Gram
bounds remain hypotheses.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- Environment-indexed trace control of the spectral quadratic remainder
constructs the direct five-dimensional covariance certificate.  The explicit
half-domain both supplies the trace-effective product estimate and implies the
strict Chernoff integrability condition required by the underlying family
certificate. -/
noncomputable def
    hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_spectralTraceRemainderFamily
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta d T c : ℝ)
    (Q : NonAmplitudeEnvironment n r → Matrix (Fin n) (Fin n) ℝ)
    (spectral : ∀ e ∈ E,
      HasSourceInitialHiddenQuadraticSpectralDiagonalization n r (Q e))
    (traceBound : NonAmplitudeEnvironment n r → ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (hmajorant : ∀ e ∈ E, ∀ xi,
      ‖sourceInitialHiddenKickQuadraticLiteralRemainder target v a e xi‖ ≤
        sourceInitialHiddenQuadraticMatrixForm (Q e) xi)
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
  apply hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_spectralRemainderFamily
    target v a E sigma delta eta d T c Q spectral hn hc htarget hv hmajorant
  · intro e he k
    exact (hhalf_domain e he k).2.trans_lt (by norm_num)
  · intro e he
    exact (sourceInitialHiddenQuadraticSpectralChernoffTail_le_exp_trace_of_half_domain
      (Q e) (spectral e he) delta c (traceBound e) hc (hhalf_domain e he)
      (heigenvalue_sum e he)).trans (hexp_tail e he)
  · exact hdet
  · exact htrace
  · exact hT
  · exact hsigma

end

end MMNNTrain
