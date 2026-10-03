import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskStrictProjection
import MMNNTrain.Initialization.Fields.Score.InitializationInitialHiddenDiskProjectionErrorScale

/-!
# Disk-controlled strict localized covariance event

The existing analytic-net event and the disk-controlled projected lower-chord
event share one full-entry condition. Their intersection feeds the localized
Gaussian covariance shell, while its failure ledger charges full entry once.
-/

namespace MMNNTrain

open MeasureTheory Set Filter Topology

noncomputable section

/-- The strict analytic-kernel event, projected source/score shell, and
initialized hidden-disk shell on one initialization sample. -/
def initializationFullHiddenDiskStrictLocalizedGoodEvent
    {n r d L N M Ndisk : ℕ} (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion tau highRadius complementRadius u
      R nodeBound energyBound biasBound : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  initializationPostKickStrictProjectionLocalizedGoodEvent
      (d := d) (L := L) (N := N) (M := M)
      target B A Aproj W H step epsilon expansion tau highRadius complementRadius u ∩
    initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R Ndisk nodeBound energyBound biasBound

/-- The disk-controlled projected lower chord and analytic curve-net shell
place the actual exposed environment/high pair in the localized shell. -/
theorem initializationFullHiddenDiskStrictLocalizedGoodEvent_mem_covarianceShell
    {n r d L N M Ndisk : ℕ} (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion tau highRadius complementRadius u
      projectedLower R nodeBound energyBound biasBound : ℝ)
    (hn : n ≠ 0) (hA : 0 ≤ A) (hAproj : Real.sqrt (n : ℝ) * A < Aproj)
    (hB : 0 ≤ B) (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius)
    (hR : 0 < R) (hNdisk : 0 < Ndisk) (hsource : 2 ≤ R)
    (hnodeBound : 0 ≤ nodeBound) (hbiasBound : 0 ≤ biasBound)
    (hu : 0 ≤ u) (hprojectedLower : 0 ≤ projectedLower)
    (hscoreMargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) *
        (initializationComplexDiskLatticeFullHiddenEnvelope
          n R Ndisk nodeBound energyBound biasBound) ^ 2))
    (hlowerMargin : Real.sqrt projectedLower +
      (r : ℝ) * |expansion| *
        (complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) *
          (initializationComplexDiskLatticeFullHiddenEnvelope
            n R Ndisk nodeBound energyBound biasBound) ^ 2)) ^ 2))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationFullHiddenDiskStrictLocalizedGoodEvent
      (d := d) (L := L) (N := N) (M := M) (Ndisk := Ndisk)
        target B A Aproj W H step epsilon expansion tau highRadius complementRadius u
          R nodeBound energyBound biasBound) :
    initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
      initializationPostKickStrictReferenceLocalizedCovarianceEnvironmentShell
        d L N target B Aproj W H step epsilon expansion
        (initializationPostKickStrictProjectionChordLowerEnvironmentShell
          target expansion projectedLower) := by
  have hnet := strictProjectedFrozenSample_mem_analyticCurveNetGoodEvent
    (M := M) hn target hA hAproj hz.1.1
  have hlower :=
    initializationFullHiddenDiskStrictProjectionChordLowerGoodEvent_implies_lower
      target hn expansion hB hhighRadius hcomplementRadius hR hNdisk hsource
        hnodeBound hbiasBound hu hprojectedLower hscoreMargin hlowerMargin
          ⟨hz.1.2, hz.2⟩
  change initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z ∈
    initializationPostKickStrictProjectionChordLowerEnvironmentShell
      target expansion projectedLower at hlower
  exact ⟨hnet, hlower⟩

/-- The full-entry, analytic-net, score, and two source-tail charges are
inherited from the existing joint ledger; the disk costs one extra charge. -/
theorem measure_initializationFullHiddenDiskStrictLocalizedGoodEvent_compl_le
    {n r d L N M Ndisk : ℕ} (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion tau highRadius complementRadius u
      R nodeBound energyBound biasBound : ℝ)
    {entryFailure netFailure scoreFailure highFailure complementFailure diskFailure : ENNReal}
    (hentry : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure)
    (hnet : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationPostKickFiniteCurveNetEndpointGridBadEvent
          (n := n) (N := N)
          (postKickAnalyticTaylorCoefficientGrid r d L
            (initializationPostFirstKickAnalyticTaylorCoefficientRadius
              n r B Aproj W H target expansion) step) epsilon) ≤ netFailure)
    (hscore : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H ∩
          compactifiedExactScoreEndpointSmallEvent (n := n) (r := r) target u) ≤
      scoreFailure)
    (hhigh : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictHighSourceTailEvent n r M tau highRadius) ≤
      highFailure)
    (hcomplement : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationActualStrictComplementSourceTailEvent
          n r M tau complementRadius) ≤ complementFailure)
    (hdisk : (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R Ndisk nodeBound energyBound biasBound)ᶜ ≤ diskFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ))
      (initializationFullHiddenDiskStrictLocalizedGoodEvent
        (d := d) (L := L) (N := N) (M := M) (Ndisk := Ndisk)
          target B A Aproj W H step epsilon expansion tau highRadius complementRadius u
            R nodeBound energyBound biasBound)ᶜ ≤
      entryFailure + netFailure + scoreFailure + highFailure +
        complementFailure + diskFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let G := initializationPostKickStrictProjectionLocalizedGoodEvent
    (n := n) (r := r) (d := d) (L := L) (N := N) (M := M)
      target B A Aproj W H step epsilon expansion tau highRadius complementRadius u
  let disk := initializationComplexDiskLatticeFullHiddenGoodEvent
    n r R Ndisk nodeBound energyBound biasBound
  have hbase : μ Gᶜ ≤
      entryFailure + netFailure + scoreFailure + highFailure + complementFailure := by
    exact measure_initializationPostKickStrictProjectionLocalizedGoodEvent_compl_le
      (d := d) (L := L) (N := N) (M := M)
        target B A Aproj W H step epsilon expansion tau highRadius complementRadius u
          hentry hnet hscore hhigh hcomplement
  change μ (G ∩ disk)ᶜ ≤
    entryFailure + netFailure + scoreFailure + highFailure +
      complementFailure + diskFailure
  rw [Set.compl_inter]
  exact (measure_union_le Gᶜ diskᶜ).trans (add_le_add hbase hdisk)

/-- The disk-controlled localized event gives the literal strict-reference
finite-source covariance bound through the existing Schur calibration. -/
theorem initializationActualStrictReferenceCandidateCovariance_le_one_div_64_of_diskLocalizedGoodEvent
    {n r d L N M Ndisk : ℕ} (target : RealTrigPolynomial)
    (B A Aproj W H step epsilon expansion tau highRadius complementRadius u
      projectedLower R nodeBound energyBound biasBound : ℝ)
    (hn : n ≠ 0) (hr : r ≠ 0) (hN : 0 < N)
    (hA : 0 ≤ A) (hAproj : Real.sqrt (n : ℝ) * A < Aproj)
    (hAproj0 : 0 ≤ Aproj) (hB : 0 ≤ B) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hstep : 0 < step) (hepsilon : 0 ≤ epsilon)
    (hreach : 2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
      n r B Aproj W H target expansion ≤ step * L)
    (hprojectedLower : 0 < projectedLower)
    (hgrowth : postKickPopulationGaussianCanonicalLowerChordThreshold r ≤ projectedLower)
    (hoperatorError : initializationPostKickAnalyticCurveNetOperatorError
      n r d L N B Aproj W H step epsilon target expansion ≤ 1 / 128)
    (hhighRadius : 0 ≤ highRadius)
    (hcomplementRadius : 0 ≤ complementRadius)
    (hR : 0 < R) (hNdisk : 0 < Ndisk) (hsource : 2 ≤ R)
    (hnodeBound : 0 ≤ nodeBound) (hbiasBound : 0 ≤ biasBound)
    (hu : 0 ≤ u)
    (hscoreMargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) *
        (initializationComplexDiskLatticeFullHiddenEnvelope
          n R Ndisk nodeBound energyBound biasBound) ^ 2))
    (hlowerMargin : Real.sqrt projectedLower +
      (r : ℝ) * |expansion| *
        (complementRadius *
          (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
      Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) *
          (initializationComplexDiskLatticeFullHiddenEnvelope
            n R Ndisk nodeBound energyBound biasBound) ^ 2)) ^ 2))
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationFullHiddenDiskStrictLocalizedGoodEvent
      (d := d) (L := L) (N := N) (M := M) (Ndisk := Ndisk)
        target B A Aproj W H step epsilon expansion tau highRadius complementRadius u
          R nodeBound energyBound biasBound) :
    ‖finiteSourceFeatureCovariance
      (initializationPostFirstKickStrictReferenceCandidateFeatureMap target
        (etaKick n r expansion)
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).1
        (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2)‖ ≤
      1 / 64 := by
  let lowerShell := initializationPostKickStrictProjectionChordLowerEnvironmentShell
    (n := n) (r := r) target expansion projectedLower
  have heh := initializationFullHiddenDiskStrictLocalizedGoodEvent_mem_covarianceShell
    target B A Aproj W H step epsilon expansion tau highRadius complementRadius u
      projectedLower R nodeBound energyBound biasBound hn hA hAproj hB
        hhighRadius hcomplementRadius hR hNdisk hsource hnodeBound hbiasBound
          hu hprojectedLower.le hscoreMargin hlowerMargin hz
  have hcov :=
    finiteSourceFeatureCovariance_strictReferenceCandidate_le_one_div_64_on_localizedEnvironmentShell
      hn hr hN target expansion hB hAproj0 hW hH hstep hepsilon hreach
        hprojectedLower hgrowth hoperatorError (lowerChordShell := lowerShell) (by
          intro e high hh
          exact hh)
  exact hcov _ _ heh

/-- The two real-valued lower-chord premises of the disk-localized event
are simultaneously met by the shared Gaussian manuscript schedule. -/
theorem eventually_initialHiddenDisk_strictProjectedChordMarginPremises_sharedGaussian
    (target : RealTrigPolynomial) {R : ℝ} (hR : 0 < R)
    (Dtail diskD zeta D delta : ℝ) (hDtail : 0 ≤ Dtail)
    (hdiskD : 0 ≤ diskD) (hD : 1 ≤ D) (hdelta : 0 < delta) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let δtail := logarithmicTailTolerance n Dtail
      let δdisk := logarithmicTailTolerance n diskD
      let B := fullEntryGaussianTrainableThreshold n r δtail
      let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
        (complexDiskLatticeNodeThreshold r 2 n (δdisk / 2))
        (complexDiskLatticeEnergyThreshold n r (δdisk / 2))
        (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δdisk)
      let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)
      let u := logarithmicTailTolerance n zeta
      let highRadius := (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10
      let complementRadius := 1 / (n : ℝ) ^ 10
      0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * C ^ 2) ∧
      Real.sqrt (postKickPopulationGaussianCanonicalLowerChordThreshold r) +
        (r : ℝ) * |expansion| *
          (complementRadius *
            (B + target.coefficientSum + 2 * highRadius + complementRadius)) ≤
        Real.sqrt ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
          Real.sqrt ((r : ℝ) * C ^ 2)) ^ 2) := by
  have hmargin := eventually_initialHiddenDisk_projectedChordMargin_sharedGaussian
    target hR Dtail diskD zeta D delta hDtail hdiskD hD hdelta
  filter_upwards [hmargin, eventually_ge_atTop 2] with n hmargin hn
  dsimp only at hmargin ⊢
  let r := logarithmicHiddenRank R n
  let δtail := logarithmicTailTolerance n Dtail
  let δdisk := logarithmicTailTolerance n diskD
  let B := fullEntryGaussianTrainableThreshold n r δtail
  let C := initializationComplexDiskLatticeFullHiddenEnvelope n 2 n
    (complexDiskLatticeNodeThreshold r 2 n (δdisk / 2))
    (complexDiskLatticeEnergyThreshold n r (δdisk / 2))
    (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δdisk)
  let expansion := (Real.log (n : ℝ)) ^ (manuscriptLambdaExponent zeta D delta)
  let u := logarithmicTailTolerance n zeta
  let highRadius := (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 10
  let complementRadius := 1 / (n : ℝ) ^ 10
  have hnpos : 0 < n := by omega
  have hC : 0 ≤ C :=
    initializationComplexDiskLatticeFullHiddenEnvelope_nonneg n 2 n
      (complexDiskLatticeNodeThreshold r 2 n (δdisk / 2))
      (complexDiskLatticeEnergyThreshold n r (δdisk / 2))
      (initializationComplexDiskLatticeFullHiddenBiasThreshold n r δdisk)
      (by norm_num) hnpos (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hu : 0 ≤ u :=
    (logarithmicTailTolerance_pos (by omega : 1 < n) zeta).le
  have hB : 0 ≤ B := by
    dsimp only [B, fullEntryGaussianTrainableThreshold]
    positivity
  have herror : 0 ≤ (r : ℝ) * |expansion| *
      (complementRadius *
        (B + target.coefficientSum + 2 * highRadius + complementRadius)) := by
    have hhigh : 0 ≤ highRadius := by dsimp only [highRadius]; positivity
    have hcomp : 0 ≤ complementRadius := by dsimp only [complementRadius]; positivity
    have hbracket : 0 ≤
        B + target.coefficientSum + 2 * highRadius + complementRadius := by
      have hsum := add_nonneg hB target.coefficientSum_nonneg
      positivity
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (mul_nonneg hcomp hbracket)
  have hscore : Real.sqrt (u ^ 2) = u := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
  have hinitial : Real.sqrt ((r : ℝ) * C ^ 2) = Real.sqrt (r : ℝ) * C := by
    rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
  have hscoreMargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| *
      Real.sqrt (u ^ 2) - Real.sqrt ((r : ℝ) * C ^ 2) := by
    rw [hscore, hinitial]
    have hthreshold := Real.sqrt_nonneg (6144 * Real.pi * (r : ℝ))
    linarith
  have hlower := canonicalLowerChordThreshold_disk_projection_margin
    r hC hu herror hmargin
  exact ⟨hscoreMargin, by
    simpa only [postKickPopulationGaussianCanonicalLowerChordThreshold]
      using hlower⟩

end

end MMNNTrain
