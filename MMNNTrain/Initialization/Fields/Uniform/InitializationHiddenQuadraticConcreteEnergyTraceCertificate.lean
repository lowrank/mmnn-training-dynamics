import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticEnergyTraceCertificate
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPSDMatrixSpectralData

/-!
The concrete trace-effective hidden quadratic certificate.

The PSD coefficient-energy majorant has a literal Hermitian spectral
diagonalization, so this module removes the caller-supplied spectral family
and eigenvalue-sum premise from the energy-trace certificate.  A matrix-trace
bound controls every nonnegative eigenvalue, hence a scalar trace half-domain
calibration controls every Chernoff coordinate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- A nonnegative PSD eigenvalue is bounded by any upper bound for the trace
of its coefficient-energy majorant. -/
theorem sourceInitialHiddenKickQuadraticEnergyMajorant_eigenvalue_le_traceBound
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (hn : n ≠ 0)
    (traceBound : NonAmplitudeEnvironment n r → ℝ)
    (htraceBound :
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace ≤ traceBound e)
    (k : Fin n) :
    (sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization v a e hn).eigenvalue k ≤
      traceBound e := by
  let spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e) :=
    sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization v a e hn
  change spectral.eigenvalue k ≤ traceBound e
  have hnonneg (i : Fin n) : 0 ≤ spectral.eigenvalue i := spectral.eigenvalue_nonneg i
  have hsum : (∑ i, spectral.eigenvalue i) =
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace := by
    simpa only [spectral] using
      sourceInitialHiddenKickQuadraticEnergyMajorantSpectral_eigenvalue_sum_eq_trace v a e hn
  calc
    spectral.eigenvalue k ≤ ∑ i, spectral.eigenvalue i :=
      Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ k)
    _ = (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace := hsum
    _ ≤ traceBound e := htraceBound

/-- The scalar trace half-domain automatically yields the coordinatewise
Chernoff half-domain for the concrete PSD energy-majorant spectrum. -/
theorem sourceInitialHiddenKickQuadraticEnergyMajorant_half_domain_of_traceBound
    {n r : ℕ} (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (e : NonAmplitudeEnvironment n r) (hn : n ≠ 0) (c : ℝ) (hc : 0 ≤ c)
    (traceBound : NonAmplitudeEnvironment n r → ℝ)
    (htraceBound :
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace ≤ traceBound e)
    (htraceHalf : c * traceBound e / 3 ≤ 1 / 2) (k : Fin n) :
    0 ≤ c *
        (sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization v a e hn).eigenvalue k *
          (1 / 3 : ℝ) ∧
      c *
          (sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization v a e hn).eigenvalue k *
          (1 / 3 : ℝ) ≤
        1 / 2 := by
  let spectral : HasSourceInitialHiddenQuadraticSpectralDiagonalization n r
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e) :=
    sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization v a e hn
  have heigen_nonneg : 0 ≤ spectral.eigenvalue k := spectral.eigenvalue_nonneg k
  have heigen_le : spectral.eigenvalue k ≤ traceBound e := by
    exact sourceInitialHiddenKickQuadraticEnergyMajorant_eigenvalue_le_traceBound
      v a e hn traceBound htraceBound k
  constructor
  · exact mul_nonneg (mul_nonneg hc heigen_nonneg) (by norm_num)
  · calc
      c * spectral.eigenvalue k * (1 / 3 : ℝ) =
          (c * spectral.eigenvalue k) * (1 / 3 : ℝ) := by ring
      _ ≤ (c * traceBound e) * (1 / 3 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left heigen_le hc) (by norm_num)
      _ = c * traceBound e / 3 := by ring
      _ ≤ 1 / 2 := htraceHalf

/-- The concrete coefficient-energy majorant and its Hermitian spectral data
give the five-score covariance certificate.  The only tail calibration left
is a literal majorant-trace bound and its scalar Chernoff half-domain. -/
noncomputable def
    hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_concreteEnergyTrace
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ) (a : Fin 5 → Fin r)
    (E : Set (NonAmplitudeEnvironment n r)) (sigma delta eta d T c : ℝ)
    (traceBound : NonAmplitudeEnvironment n r → ℝ)
    (hn : n ≠ 0) (hc : 0 ≤ c)
    (htarget : Continuous target) (hv : ∀ j, Continuous (v j))
    (htraceBound : ∀ e ∈ E,
      (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e).trace ≤ traceBound e)
    (htraceHalf : ∀ e ∈ E, c * traceBound e / 3 ≤ 1 / 2)
    (hexp_tail : ∀ e ∈ E,
      Real.exp (-(c * delta / 2) + c * traceBound e / 3) ≤ eta)
    (hdet : ∀ e ∈ E,
      d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det)
    (htrace : ∀ e ∈ E,
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T)
    (hT : 0 < T) (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) * (d / T ^ 4)) :
    HasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn n r target v a E sigma delta
      eta := by
  apply hasSourceInitialHiddenKickQuadraticFiveCovarianceCertificateOn_of_energyTraceRemainderFamily
    target v a E sigma delta eta d T c
    (fun e (_he : e ∈ E) ↦
      (sourceInitialHiddenKickQuadraticEnergyMajorantSpectralDiagonalization v a e hn :
        HasSourceInitialHiddenQuadraticSpectralDiagonalization n r
          (sourceInitialHiddenKickQuadraticEnergyMajorantMatrix v a e)))
    traceBound hn hc htarget hv
  · intro e he k
    exact sourceInitialHiddenKickQuadraticEnergyMajorant_half_domain_of_traceBound
      v a e hn c hc traceBound (htraceBound e he) (htraceHalf e he) k
  · intro e he
    rw [sourceInitialHiddenKickQuadraticEnergyMajorantSpectral_eigenvalue_sum_eq_trace]
    exact htraceBound e he
  · exact hexp_tail
  · exact hdet
  · exact htrace
  · exact hT
  · exact hsigma

end

end MMNNTrain
