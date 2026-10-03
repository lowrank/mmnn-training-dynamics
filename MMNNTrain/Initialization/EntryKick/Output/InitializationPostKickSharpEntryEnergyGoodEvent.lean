import MMNNTrain.Initialization.EntryEvent.InitializationFullEntryGaussianBudgetCalibration
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickSharpEntryEnergyAssembly
import MMNNTrain.Initialization.EntryKick.Reference.InitializationPostKickStrictReferenceLedgerFullEntryBounds
import MMNNTrain.Initialization.Fields.Residual.InitializationResidualL2AmplitudeEnergyCeiling

/-!
# Measurable sharp post-kick entry-energy event

Full entry already controls the target/bias term and both exact output-block
corrections.  Thus the only genuinely new stochastic component needed for
the sharp energy cap is the initialized-amplitude field evaluated at the
literal post-kick hidden curve.  This file isolates that component as one
measurable tail event and records the exact complement-union ledger.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

/-- The sole additional bad event in the sharp entry-energy argument. -/
def initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
    (target : RealTrigPolynomial) (n r : ℕ) (eta radius : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | radius < ‖initializationPostFirstKickOutputInitialAmplitudeField target eta z‖}

/-- Joint measurability of the concrete post-kick field norm makes its tail
event measurable.  This is separated from any quantitative tail estimate. -/
theorem measurableSet_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
    (target : RealTrigPolynomial) (n r : ℕ) (eta radius : ℝ)
    (hfield : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      ‖initializationPostFirstKickOutputInitialAmplitudeField target eta z‖)) :
    MeasurableSet
      (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
        target n r eta radius) := by
  exact measurableSet_lt measurable_const hfield

/-- Full entry intersected with the sharp post-kick field event. -/
def initializationPostKickSharpEntryEnergyGoodEvent
    (target : RealTrigPolynomial) (n r : ℕ) (B A W H eta : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  fullEntryEvent n r B A W H ∩
    (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
      target n r eta (3 / 4))ᶜ

/-- The sharp entry-energy good event is measurable whenever the one new
field-norm component is measurable. -/
theorem measurableSet_initializationPostKickSharpEntryEnergyGoodEvent
    (target : RealTrigPolynomial) (n r : ℕ) (B A W H eta : ℝ)
    (hfield : Measurable (fun z : InitializationCoordinate n r → ℝ ↦
      ‖initializationPostFirstKickOutputInitialAmplitudeField target eta z‖)) :
    MeasurableSet
      (initializationPostKickSharpEntryEnergyGoodEvent target n r B A W H eta) := by
  exact (measurableSet_fullEntryEvent n r B A W H).inter
    (measurableSet_initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
      target n r eta (3 / 4) hfield).compl

/-- The complement is exactly the union of the already-charged full-entry
failure and the one new post-kick field tail. -/
theorem initializationPostKickSharpEntryEnergyGoodEvent_compl_eq_failure_union
    (target : RealTrigPolynomial) (n r : ℕ) (B A W H eta : ℝ) :
    (initializationPostKickSharpEntryEnergyGoodEvent target n r B A W H eta)ᶜ =
      (fullEntryEvent n r B A W H)ᶜ ∪
        initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
          target n r eta (3 / 4) := by
  ext z
  simp only [initializationPostKickSharpEntryEnergyGoodEvent,
    initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent,
    mem_compl_iff, mem_inter_iff, mem_union, mem_ofPred_eq]
  tauto

/-- Membership in the sharp entry event supplies the three component norm
bounds used by both the entry-energy and smooth-filter ledgers. -/
theorem initializationPostFirstKickOutputResidual_component_norms_of_mem_sharpEntryEnergyGoodEvent
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (B A W H etaKick : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickSharpEntryEnergyGoodEvent
      target n r B A W H etaKick)
    (htargetBias :
      ‖initializationPostFirstKickTargetBiasResidual target z‖ ≤ 9 / 8)
    (hcorrections :
      |etaKick| * ((n : ℝ) + 1) *
        (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 8) :
    ‖initializationPostFirstKickTargetBiasResidual target z‖ ≤ 9 / 8 ∧
      ‖initializationPostFirstKickOutputInitialAmplitudeField target etaKick z‖ ≤ 3 / 4 ∧
        ‖initializationPostFirstKickOutputBiasCorrection target etaKick z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ ≤ 1 / 8 := by
  have hzEntry : z ∈ fullEntryEvent n r B A W H := hz.1
  have hinitialized :
      ‖initializationPostFirstKickOutputInitialAmplitudeField target etaKick z‖ ≤ 3 / 4 := by
    exact le_of_not_gt hz.2
  have hbias := fullEntryEvent_norm_initializationPostFirstKickOutputBiasCorrection_le
    B A W H hB hA z hzEntry target etaKick
  have hamplitude :=
    fullEntryEvent_norm_initializationPostFirstKickOutputAmplitudeCorrection_le
      B A W H hB hA z hzEntry target etaKick
  have hcorrectionNorms :
      ‖initializationPostFirstKickOutputBiasCorrection target etaKick z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ ≤ 1 / 8 := by
    calc
      ‖initializationPostFirstKickOutputBiasCorrection target etaKick z‖ +
          ‖initializationPostFirstKickOutputAmplitudeCorrection target etaKick z‖ ≤
          |etaKick| * (B + (n : ℝ) * A + target.coefficientSum) +
            |etaKick| * ((n : ℝ) *
              (B + (n : ℝ) * A + target.coefficientSum)) :=
        add_le_add hbias hamplitude
      _ = |etaKick| * ((n : ℝ) + 1) *
          (B + (n : ℝ) * A + target.coefficientSum) := by ring
      _ ≤ 1 / 8 := hcorrections
  exact ⟨htargetBias, hinitialized, hcorrectionNorms⟩

/-- Membership supplies the three component bounds in the sharp deterministic
assembly, and hence the post-entry loss cap. The scalar assumptions involve
only deterministic parameters. -/
theorem initializedMMNNPostEntryLoss_zero_le_two_of_mem_sharpEntryEnergyGoodEvent
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (B A W H etaKick etaInfinity : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (htargetBias : B + target.coefficientSum ≤ 9 / 8)
    (hcorrections :
      |etaKick| * ((n : ℝ) + 1) *
        (B + (n : ℝ) * A + target.coefficientSum) ≤ 1 / 8)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPostKickSharpEntryEnergyGoodEvent
      target n r B A W H etaKick) :
    initializedMMNNPostEntryLoss target etaKick etaInfinity z 0 ≤ 2 := by
  have hoffset := target.norm_initialResidualL2Offset_le_fullEntry B A W H z hz.1
  have heq : initializationPostFirstKickTargetBiasResidual target z =
      initialResidualL2Offset (nonAmplitudeEnvironmentTuple n r z) target := by
    unfold initializationPostFirstKickTargetBiasResidual initialResidualL2Offset
    rw [initialOutputBiasFromEnvironment_nonAmplitudeEnvironmentTuple]
  have htarget :
      ‖initializationPostFirstKickTargetBiasResidual target z‖ ≤ 9 / 8 := by
    rw [heq]
    exact hoffset.trans htargetBias
  obtain ⟨htarget, hinitialized, hcorrectionNorms⟩ :=
    initializationPostFirstKickOutputResidual_component_norms_of_mem_sharpEntryEnergyGoodEvent
      target hn B A W H etaKick hB hA hz htarget hcorrections
  exact initializedMMNNPostEntryLoss_zero_le_two_of_component_norms
    target hn etaKick etaInfinity z htarget hinitialized hcorrectionNorms

/-- The exact complement union gives the explicit probability ledger.  The
only new quantitative premise is the tail charge for the concrete post-kick
initialized-amplitude field. -/
theorem measureReal_initializationPostKickSharpEntryEnergyGoodEvent_compl_le
    (target : RealTrigPolynomial) {n r : ℕ} (B A W H eta fieldFailure : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hfieldTail :
      (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostFirstKickOutputInitialAmplitudeFieldTailEvent
          target n r eta (3 / 4)) ≤ fieldFailure) :
    (initializationProbabilitySpace n r :
      Measure (InitializationCoordinate n r → ℝ)).real
        (initializationPostKickSharpEntryEnergyGoodEvent
          target n r B A W H eta)ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H + fieldFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) :=
    initializationProbabilitySpace n r
  have hentry : μ.real (fullEntryEvent n r B A W H)ᶜ ≤
      fullEntryGaussianFailureBudget n r B A W H := by
    have hgood := initialization_fullEntry_measure_lower_bound_calibrated
      n r hB hA hW hH
    have hsum : μ.real (fullEntryEvent n r B A W H) +
        μ.real (fullEntryEvent n r B A W H)ᶜ = 1 :=
      probReal_add_probReal_compl (measurableSet_fullEntryEvent n r B A W H)
    change 1 - fullEntryGaussianFailureBudget n r B A W H ≤
      μ.real (fullEntryEvent n r B A W H) at hgood
    linarith
  rw [initializationPostKickSharpEntryEnergyGoodEvent_compl_eq_failure_union]
  exact (measureReal_union_le _ _).trans (add_le_add hentry hfieldTail)

end

end MMNNTrain
