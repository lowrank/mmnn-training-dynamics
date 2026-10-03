import MMNNTrain.Initialization.Schedules.InitializationExplicitTailLogDegree

/-!
An explicit logarithmic degree for the full-entry radius-two Cauchy tail.
This closes the scalar degree-selection step for a fixed full-entry envelope;
it does not claim that the resulting degree has the manuscript's width rate.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The degree-independent amplitude in the explicit full-entry Cauchy tail. -/
noncomputable def fullEntryDirectTaylorExplicitTailAmplitude (n r : ℕ) (W H : ℝ) : ℝ :=
  √(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
    √(1 + (r : ℝ) * W ^ 2)

/-- The explicit full-entry Cauchy amplitude is strictly positive. -/
theorem fullEntryDirectTaylorExplicitTailAmplitude_pos (n r : ℕ) (W H : ℝ) :
    0 < fullEntryDirectTaylorExplicitTailAmplitude n r W H := by
  unfold fullEntryDirectTaylorExplicitTailAmplitude
  have hmain : 0 < entryComplexOuterFeatureRadiusTwoEnvelope n r W H := by
    unfold entryComplexOuterFeatureRadiusTwoEnvelope
    exact Real.exp_pos _
  have hinner : 0 < 1 + (r : ℝ) * W ^ 2 := by positivity
  exact mul_pos (mul_pos (Real.sqrt_pos.2 (by norm_num)) hmain)
    (Real.sqrt_pos.2 hinner)

/-- The parameter-only logarithmic degree chosen for the explicit full-entry
Cauchy tail. -/
noncomputable def fullEntryDirectTaylorExplicitTailLogDegree
    (n r : ℕ) (W H ε : ℝ) : ℕ :=
  invTwoPowElevenLogDegree (fullEntryDirectTaylorExplicitTailAmplitude n r W H) ε

/-- The logarithmic degree supplies the explicit full-entry tail certificate
at every positive tolerance. -/
theorem fullEntryDirectTaylorExplicitTailLogDegree_certificate
    (n r : ℕ) (W H ε : ℝ) (hε : 0 < ε) :
    FullEntryDirectTaylorExplicitTailDegreeCertificate n r W H
      (fullEntryDirectTaylorExplicitTailLogDegree n r W H ε) ε := by
  refine ⟨ten_le_invTwoPowElevenLogDegree
    (fullEntryDirectTaylorExplicitTailAmplitude n r W H) ε, ?_⟩
  have htail := invTwo_pow_succ_mul_pow_eleven_mul_le_of_logDegree
    (fullEntryDirectTaylorExplicitTailAmplitude n r W H) ε
    (fullEntryDirectTaylorExplicitTailAmplitude_pos n r W H) hε
  change ((2 : ℝ)⁻¹) ^ (fullEntryDirectTaylorExplicitTailLogDegree n r W H ε + 1) *
      (√(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H ε + 1 : ℝ) ^ 11 *
          √(1 + (r : ℝ) * W ^ 2)) ≤ ε
  change ((2 : ℝ)⁻¹) ^
      (invTwoPowElevenLogDegree (fullEntryDirectTaylorExplicitTailAmplitude n r W H) ε + 1) *
      (√(11 : ℝ) * entryComplexOuterFeatureRadiusTwoEnvelope n r W H *
        (invTwoPowElevenLogDegree (fullEntryDirectTaylorExplicitTailAmplitude n r W H) ε + 1 : ℝ) ^
          11 * √(1 + (r : ℝ) * W ^ 2)) ≤ ε
  convert htail using 1
  unfold fullEntryDirectTaylorExplicitTailAmplitude
  ring

/-- On the full-entry event, the explicit logarithmic degree bounds the
Euclidean direct-Taylor source error by the requested positive tolerance. -/
theorem fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_logDegree
    {n r : ℕ} (B A W H ε : ℝ) (hn : n ≠ 0) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (hε : 0 < ε) :
    ‖sourceInitialAmplitudeDirectTaylorEuclideanError
        (nonAmplitudeEnvironmentTuple n r z)
        (fullEntryDirectTaylorExplicitTailLogDegree n r W H ε)‖ ≤ ε :=
  fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorEuclideanError_le_of_explicitTailDegreeCertificate
    B A W H hn hH hW z hz (fullEntryDirectTaylorExplicitTailLogDegree n r W H ε) ε
    (fullEntryDirectTaylorExplicitTailLogDegree_certificate n r W H ε hε)

/-- The same degree bounds the source operator on its direct-Taylor null
sector by the requested positive tolerance. -/
theorem
    fullEntryEvent_opNorm_sourceInitialAmplitudeDirectTaylorNull_le_of_logDegree
    {n r : ℕ} (B A W H ε : ℝ) (hn : n ≠ 0) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (hε : 0 < ε) :
    ‖(sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
        (nonAmplitudeEnvironmentTuple n r z)).comp
        (sourceDirectTaylorNullSingularProjection
          (nonAmplitudeEnvironmentTuple n r z)
          (fullEntryDirectTaylorExplicitTailLogDegree n r W H ε))‖ ≤ ε :=
  fullEntryEvent_opNorm_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_comp_sourceDirectTaylorNullSingularProjection_le_of_explicitTailDegreeCertificate
    B A W H hn hH hW z hz (fullEntryDirectTaylorExplicitTailLogDegree n r W H ε) ε
    (fullEntryDirectTaylorExplicitTailLogDegree_certificate n r W H ε hε)

end

end MMNNTrain
