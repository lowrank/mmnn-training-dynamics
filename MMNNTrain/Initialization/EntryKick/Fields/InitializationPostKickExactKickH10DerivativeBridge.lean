import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickRefinedPhysicalShellTailReduction
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickFiniteDerivativeShellPhysical
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedPostKickHiddenCurve
import MMNNTrain.Paper.ExactKickPointH10ChordSchedule

/-!
# Exact-kick `H^10` tail to the physical post-kick curvature correction

The order-two derivative of the actual first-kick correction is the exact
point-score derivative multiplied by the kick scale. The scheduled coordinate
`H^10` event therefore supplies the sharper `Lambda * polylog(n)` coordinate
cap needed by the physical shell, without the full-entry factor `n`.
-/

namespace MMNNTrain

open Set Filter MeasureTheory

noncomputable section

/-- The initialized physical hidden-curve derivative, in the same Euclidean
coordinate space as its literal post-kick counterpart. -/
noncomputable def initializationInitialPhysicalHiddenDerivativeVector
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ) (m : ℕ) (x : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun i ↦ iteratedDerivWithin m
    (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
    (Icc (-1 : ℝ) 1) x)

/-- The scheduled exact-kick `H^10` event controls every physical derivative
correction from order two through eight, both coordinatewise and in Euclidean
norm. -/
theorem exactKickPointH10Event_controls_physical_derivative_corrections
    {n r : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold K : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ)) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∉ exactKickPointH10ScheduledChordFailureEvent n r threshold K target)
    (expansion : ℝ) :
    (∀ (j : Fin 9) (i : Fin r) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 →
      |iteratedDerivWithin j.1
          (hiddenCoordinate (decodeInitialization z).1
            (simultaneousStep (decodeInitialization z).2
              (populationGradient (decodeInitialization z).1
                (decodeInitialization z).2 target.eval)
              (etaKick n r expansion)) i)
          (Icc (-1 : ℝ) 1) x -
        iteratedDerivWithin j.1
          (hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i)
          (Icc (-1 : ℝ) 1) x| ≤ 3 * |expansion| * (Real.log (n : ℝ)) ^ K) ∧
    (∀ (m : Fin 7) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 →
      ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z
          (m.1 + 2) x -
        initializationInitialPhysicalHiddenDerivativeVector z (m.1 + 2) x‖ ≤
          3 * Real.sqrt (r : ℝ) * |expansion| * (Real.log (n : ℝ)) ^ K) := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let a := initializationOutputAmplitudeVector n r z
  let fixed := (decodeInitialization z).1
  let initial := (decodeInitialization z).2
  let post := simultaneousStep initial
    (populationGradient fixed initial target.eval) (etaKick n r expansion)
  let score (i : Fin r) (u : ℝ) := initialHiddenKickPointScore e target.eval a fixed u i
  let c : ℝ := -Real.sqrt (r : ℝ) * expansion
  let E := exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
  let G := exactKickUpperAmplitudeMomentGoodSampleEvent n r threshold
  have hGnot : z ∉ Gᶜ := by
    intro hbad
    apply hz
    change z ∈ Gᶜ ∪ _
    exact Or.inl hbad
  have hG : z ∈ G := by
    by_contra h
    have hbad : z ∈ Gᶜ := by simpa only [Set.mem_compl_iff] using h
    exact hGnot hbad
  have hpre : G = (nonAmplitudeEnvironmentTuple n r) ⁻¹' E := by
    dsimp [G, E]
    exact (exactKickUpperAmplitudeMomentGoodEnvironment_preimage_eq n r threshold).symm
  have hzpre : z ∈ (nonAmplitudeEnvironmentTuple n r) ⁻¹' E := by
    rw [← hpre]
    exact hG
  have he : e ∈ E := by
    change nonAmplitudeEnvironmentTuple n r z ∈ E
    exact Set.mem_preimage.mp hzpre
  have henv := exactKickUpperAmplitudeMomentGoodEnvironment_bounds
    hr threshold hthreshold e he target htarget
  have hfixed : exactKickH10FixedFromEnvironment e = fixed := by
    calc
      exactKickH10FixedFromEnvironment e = exactKickUpperEnvironmentFixedParameters e :=
        (exactKickUpperEnvironmentFixedParameters_eq_h10Fixed e).symm
      _ = (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1 := rfl
      _ = (decodeInitialization z).1 :=
        decodeInitialization_fixed_eq_nonAmplitudeEnvironmentLift e z rfl
  have hfrequency : ∀ j, |fixed.innerFrequency j| ≤ 1 := by
    intro j
    have h := henv.2.2.2.2 j
    rw [exactKickUpperEnvironmentFixedParameters_eq_h10Fixed e, hfixed] at h
    exact h
  have hsections := (exactKickPointH10ScheduledChord_bounds_of_not_mem_failureEvent
    hn hr threshold K hthreshold hlog target htarget z hz).2.2.1
  rw [hfixed] at hsections
  have hsectionNorms := (exactKickPointH10ScheduledChord_bounds_of_not_mem_failureEvent
    hn hr threshold K hthreshold hlog target htarget z hz).2.2.2
  rw [hfixed] at hsectionNorms
  have hscore (i : Fin r) : ContDiff ℝ 10 (score i) := by
    dsimp [score]
    exact contDiff_initialHiddenKickPointScore_ten e target.eval a fixed i
      target.continuous_eval hn hfrequency
  have hpost (i : Fin r) : ContDiff ℝ 10 (hiddenCoordinate fixed post i) := by
    dsimp [fixed, post, initial]
    unfold hiddenCoordinate innerFeature
    fun_prop
  have hinitial (i : Fin r) : ContDiff ℝ 10 (hiddenCoordinate fixed initial i) := by
    dsimp [fixed, post, initial]
    unfold hiddenCoordinate innerFeature
    fun_prop
  have hdisplacement (i : Fin r) (u : ℝ) :
      hiddenCoordinate fixed post i u - hiddenCoordinate fixed initial i u = c * score i u := by
    have hphysical : initialHiddenKickDisplacement z target.eval expansion u i =
        hiddenCoordinate fixed post i u - hiddenCoordinate fixed initial i u := by
      simpa [fixed, post, initial] using
        initialHiddenKickDisplacement_eq_post_sub_initial z target.eval expansion u i
    have hscore' : initialHiddenKickDisplacement z target.eval expansion u i = c * score i u := by
      simpa [c, score, e, a, fixed] using
        initialHiddenKickDisplacement_eq_pointScore z target.continuous_eval
          (Nat.ne_of_gt hn) expansion u i
    exact hphysical.symm.trans hscore'
  have hcorrection (i : Fin r) (j : Fin 9) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      iteratedDerivWithin j.1 (hiddenCoordinate fixed post i) (Icc (-1 : ℝ) 1) x -
        iteratedDerivWithin j.1 (hiddenCoordinate fixed initial i) (Icc (-1 : ℝ) 1) x =
          c * initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i j.1 x := by
    have hiter := congrFun
      (iteratedDeriv_initialHiddenKickPointScore_eq_iteratedScore
        e target.eval a fixed i target.continuous_eval hn hfrequency j.1) x
    have hscorej : ContDiff ℝ j.1 (score i) := (hscore i).of_le (by
      exact_mod_cast (show j.1 ≤ 10 by omega))
    have hpostj : ContDiff ℝ j.1 (hiddenCoordinate fixed post i) :=
      (hpost i).of_le (by exact_mod_cast (show j.1 ≤ 10 by omega))
    have hinitialj : ContDiff ℝ j.1 (hiddenCoordinate fixed initial i) :=
      (hinitial i).of_le (by exact_mod_cast (show j.1 ≤ 10 by omega))
    rw [← iteratedDerivWithin_sub hx (uniqueDiffOn_Icc (by norm_num))
      hpostj.contDiffWithinAt hinitialj.contDiffWithinAt]
    have hfun : hiddenCoordinate fixed post i - hiddenCoordinate fixed initial i =
        fun u ↦ c * score i u := by
      funext u
      exact hdisplacement i u
    rw [hfun, iteratedDerivWithin_const_mul_field,
      iteratedDerivWithin_eq_iteratedDeriv (n := j.1)
        (uniqueDiffOn_Icc (by norm_num)) hscorej.contDiffAt hx, hiter]
  have hsqrtR : 0 < Real.sqrt (r : ℝ) := by
    apply Real.sqrt_pos.2
    exact_mod_cast (show 0 < r by omega)
  have hcabs : |c| = Real.sqrt (r : ℝ) * |expansion| := by
    dsimp [c]
    rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcoordinate : ∀ (j : Fin 9) (i : Fin r) (x : ℝ)
      (hx : x ∈ Icc (-1 : ℝ) 1),
      |iteratedDerivWithin j.1 (hiddenCoordinate fixed post i) (Icc (-1 : ℝ) 1) x -
        iteratedDerivWithin j.1 (hiddenCoordinate fixed initial i) (Icc (-1 : ℝ) 1) x| ≤
          3 * |expansion| * (Real.log (n : ℝ)) ^ K := by
    intro j i x hx
    have hscoreBound := hsections i j x hx
    have hcorr := hcorrection i j x hx
    calc
      _ = |c| *
          |initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i j.1 x| := by
        rw [hcorr, abs_mul]
      _ = Real.sqrt (r : ℝ) * |expansion| *
          |initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i j.1 x| := by
        rw [hcabs]
      _ ≤ Real.sqrt (r : ℝ) * |expansion| *
          (3 * (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hscoreBound (by positivity)
      _ = 3 * |expansion| * (Real.log (n : ℝ)) ^ K := by
        field_simp [ne_of_gt hsqrtR]
  have hvector (m : Fin 7) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z
          (m.1 + 2) x -
        initializationInitialPhysicalHiddenDerivativeVector z (m.1 + 2) x =
          c • WithLp.toLp 2 (fun i ↦
            initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i
              (m.1 + 2) x) := by
    let j : Fin 9 := ⟨m.1 + 2, by omega⟩
    ext i
    change iteratedDerivWithin (m.1 + 2) (hiddenCoordinate fixed post i)
        (Icc (-1 : ℝ) 1) x -
      iteratedDerivWithin (m.1 + 2) (hiddenCoordinate fixed initial i)
        (Icc (-1 : ℝ) 1) x =
      c * initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i
        (m.1 + 2) x
    exact hcorrection i j x hx
  have hscoreNorm (m : Fin 7) (x : ℝ) :
      ‖WithLp.toLp 2 (fun i ↦
        initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i
          (m.1 + 2) x)‖ =
        Real.sqrt (∑ i : Fin r,
          (initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i
            (m.1 + 2) x) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_⟩
  · intro j i x hx
    simpa [fixed, initial, post] using hcoordinate j i x hx
  · intro m x hx
    let j : Fin 9 := ⟨m.1 + 2, by omega⟩
    have hscoreBound := hsectionNorms j x hx
    calc
      ‖initializationPostFirstKickPhysicalHiddenDerivativeVector target expansion z
          (m.1 + 2) x -
        initializationInitialPhysicalHiddenDerivativeVector z (m.1 + 2) x‖ =
          Real.sqrt (r : ℝ) * |expansion| *
            Real.sqrt (∑ i : Fin r,
              (initialHiddenKickPointScoreIteratedDerivative e target.eval a fixed i
                (m.1 + 2) x) ^ 2) := by
          rw [hvector m x hx, norm_smul, Real.norm_eq_abs, hscoreNorm, hcabs]
      _ ≤ Real.sqrt (r : ℝ) * |expansion| *
          (3 * (Real.log (n : ℝ)) ^ K) :=
        mul_le_mul_of_nonneg_left hscoreBound (by positivity)
      _ = 3 * Real.sqrt (r : ℝ) * |expansion| * (Real.log (n : ℝ)) ^ K := by ring

/-- The scheduled exact-kick `H^10` event controls the literal physical
second-derivative correction by the sharp coordinate scale. -/
theorem abs_initializationPostFirstKickPhysicalSecondDerivativeCorrection_le_of_exactKickPointH10Event
    {n r : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold K : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (hlog : 1 < Real.log (n : ℝ)) (target : RealTrigPolynomial)
    (htarget : populationNormSq target.eval = 1)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∉ exactKickPointH10ScheduledChordFailureEvent n r threshold K target)
    (expansion : ℝ) (i : Fin r) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |initializationPostFirstKickPhysicalSecondDerivativeCorrection
        target expansion z i x| ≤ 3 * |expansion| * (Real.log (n : ℝ)) ^ K := by
  have hbound := exactKickPointH10Event_controls_physical_derivative_corrections
    hn hr threshold K hthreshold hlog target htarget z hz expansion
  simpa [initializationPostFirstKickPhysicalSecondDerivativeCorrection,
    initializationInitialPhysicalHiddenSecondDerivative] using
    hbound.1 ⟨2, by omega⟩ i x hx

/-- The sharp physical curvature correction inherits the existing scheduled
`H^10` failure charge, uniformly in the kick expansion. -/
theorem eventually_measureReal_postFirstKickPhysicalSecondDerivativeCorrectionTail_le_H10
    {R D K : ℝ} (hR : 2 ≤ R) (hD : 0 < D) (hK : 0 < K)
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      ∀ expansion : ℝ,
        (initializationProbabilitySpace n r :
          Measure (InitializationCoordinate n r → ℝ)).real
          (initializationPostFirstKickPhysicalSecondDerivativeCorrectionTailEvent
            n r target expansion (3 * |expansion| * (Real.log (n : ℝ)) ^ K)) ≤
          100 * (D + 20) * logarithmicTailTolerance n D +
            2 * ((n : ℝ) ^ D)⁻¹ + logarithmicTailTolerance n D := by
  have hRpos : 0 < R := by linarith
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop (1 : ℝ))
  filter_upwards [eventually_measureReal_exactKickPointH10ScheduledChordFailureEvent_le
      hR hD hK target htarget,
    eventually_projectedRowNet_threshold_le_half_div_power_failure R D hRpos hD,
    (tendsto_logarithmicHiddenRank_atTop hRpos).eventually (eventually_ge_atTop 25),
    eventually_gt_atTop (0 : ℕ), hlog] with n htail hthreshold hr hn hlog
  dsimp only at ⊢
  intro expansion
  apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) htail
  intro z hz
  by_contra hgood
  obtain ⟨i, x, hx, hbad⟩ := hz
  exact (not_lt_of_ge
    (abs_initializationPostFirstKickPhysicalSecondDerivativeCorrection_le_of_exactKickPointH10Event
      hn hr _ K hthreshold hlog target htarget z hgood expansion i hx)) hbad

#print axioms exactKickPointH10Event_controls_physical_derivative_corrections
#print axioms
  abs_initializationPostFirstKickPhysicalSecondDerivativeCorrection_le_of_exactKickPointH10Event
#print axioms
  eventually_measureReal_postFirstKickPhysicalSecondDerivativeCorrectionTail_le_H10

end

end MMNNTrain
