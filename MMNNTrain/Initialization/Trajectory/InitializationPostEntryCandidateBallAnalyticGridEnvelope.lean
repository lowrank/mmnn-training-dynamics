import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickDeterministicAnalyticCurveGridCover
import MMNNTrain.Initialization.Compression.Taylor.InitializationDeterministicAnalyticCurveGridEnvelope
import MMNNTrain.Dynamics.Descent.CandidateSegment
import MMNNTrain.Model.Network.InitializedRun
import MMNNTrain.Model.Operators.InnerKernel
import MMNNTrain.Model.Network.TrainableMetric
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickMixedAnalyticCurveNetSchedule
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickStrictFrozenHighFixed

/-!
# Analytic-grid envelope on the literal post-entry candidate ball

The full-entry coefficient grid covers the hidden curve at the actual first
post-entry iterate.  A coordinatewise Lipschitz estimate in the genuine
trainable Euclidean metric extends that cover's value envelope to every
literal post-entry candidate segment contained in the same ball.

This is a deterministic transfer only.  It proves neither the initialized
Gaussian matrix-field tail nor the directional row-fourth event; both remain
separate stochastic inputs to the Gaussian-field Hessian bridge.
-/

namespace MMNNTrain

open Set Filter Topology

noncomputable section

private theorem abs_candidate_hiddenBias_sub_le_trainableEuclideanDistance
    {n r : ℕ} (center parameters : TrainableParameters n r) (i : Fin r) :
    |parameters.hiddenBias i - center.hiddenBias i| ≤
      trainableEuclideanDistance center parameters := by
  rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, Real.sq_sqrt (trainableDistanceSq_nonneg center parameters)]
  unfold trainableDistanceSq
  have hBias :
      (parameters.hiddenBias i - center.hiddenBias i) ^ 2 ≤
        ∑ j, (parameters.hiddenBias j - center.hiddenBias j) ^ 2 :=
    Finset.single_le_sum
      (f := fun j ↦ (parameters.hiddenBias j - center.hiddenBias j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hOutputBias : 0 ≤ (parameters.outputBias - center.outputBias) ^ 2 := sq_nonneg _
  have hAmplitude : 0 ≤ ∑ k,
      (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hWeight : 0 ≤ ∑ i, ∑ j,
      (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

private theorem abs_candidate_hiddenWeight_sub_le_trainableEuclideanDistance
    {n r : ℕ} (center parameters : TrainableParameters n r)
    (i : Fin r) (j : Fin n) :
    |parameters.hiddenWeight i j - center.hiddenWeight i j| ≤
      trainableEuclideanDistance center parameters := by
  rw [trainableEuclideanDistance_eq_sqrt_trainableDistanceSq]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, Real.sq_sqrt (trainableDistanceSq_nonneg center parameters)]
  unfold trainableDistanceSq
  have hWeight :
      (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 ≤
        ∑ i, ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 := by
    calc
      (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 ≤
          ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
        Finset.single_le_sum
          (f := fun j ↦ (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2 :=
        Finset.single_le_sum
          (f := fun i ↦ ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) ^ 2)
          (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)
  have hOutputBias : 0 ≤ (parameters.outputBias - center.outputBias) ^ 2 := sq_nonneg _
  have hAmplitude : 0 ≤ ∑ k,
      (parameters.outputAmplitude k - center.outputAmplitude k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBias : 0 ≤ ∑ i, (parameters.hiddenBias i - center.hiddenBias i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- Changing only trainable parameters changes one hidden value by at most
`(n + 1)` times their Euclidean/Frobenius distance. -/
private theorem abs_candidate_hiddenCoordinate_sub_le_distance_mul_width_add_one
    {n r : ℕ} (fixed : FixedParameters n r)
    (center parameters : TrainableParameters n r) (i : Fin r) (x : ℝ) :
    |hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x| ≤
      ((n : ℝ) + 1) * trainableEuclideanDistance center parameters := by
  have hsub :
      hiddenCoordinate fixed parameters i x - hiddenCoordinate fixed center i x =
        (parameters.hiddenBias i - center.hiddenBias i) +
          ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) *
            innerFeature fixed j x := by
    unfold hiddenCoordinate
    calc
      parameters.hiddenBias i + ∑ j, parameters.hiddenWeight i j * innerFeature fixed j x -
          (center.hiddenBias i + ∑ j, center.hiddenWeight i j * innerFeature fixed j x) =
          (parameters.hiddenBias i - center.hiddenBias i) +
            (∑ j, parameters.hiddenWeight i j * innerFeature fixed j x -
              ∑ j, center.hiddenWeight i j * innerFeature fixed j x) := by ring
      _ = (parameters.hiddenBias i - center.hiddenBias i) +
            ∑ j, (parameters.hiddenWeight i j * innerFeature fixed j x -
              center.hiddenWeight i j * innerFeature fixed j x) := by
        rw [Finset.sum_sub_distrib]
      _ = _ := by
        apply congrArg ((parameters.hiddenBias i - center.hiddenBias i) + ·)
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hdistance : 0 ≤ trainableEuclideanDistance center parameters := by
    unfold trainableEuclideanDistance
    exact dist_nonneg
  rw [hsub]
  calc
    |(parameters.hiddenBias i - center.hiddenBias i) +
        ∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) *
          innerFeature fixed j x| ≤
        |parameters.hiddenBias i - center.hiddenBias i| +
          |∑ j, (parameters.hiddenWeight i j - center.hiddenWeight i j) *
            innerFeature fixed j x| := abs_add_le _ _
    _ ≤ trainableEuclideanDistance center parameters +
          ∑ j, |(parameters.hiddenWeight i j - center.hiddenWeight i j) *
            innerFeature fixed j x| := by
      gcongr
      · exact abs_candidate_hiddenBias_sub_le_trainableEuclideanDistance center parameters i
      · exact Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = trainableEuclideanDistance center parameters +
          ∑ j, |parameters.hiddenWeight i j - center.hiddenWeight i j| *
            |innerFeature fixed j x| := by simp only [abs_mul]
    _ ≤ trainableEuclideanDistance center parameters +
          ∑ _j : Fin n, trainableEuclideanDistance center parameters * 1 := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul
        (abs_candidate_hiddenWeight_sub_le_trainableEuclideanDistance center parameters i j)
        (abs_innerFeature_le_one fixed j x) (abs_nonneg _) hdistance
    _ = ((n : ℝ) + 1) * trainableEuclideanDistance center parameters := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- The full-entry coefficient grid and a ball containing the literal
post-entry candidate segments give a uniform bound for every hidden value on
those segments.  The grid center is exactly
`(initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z)
 .postEntryTrajectory 0`; the path being bounded is that run's actual
`postEntryCandidateSegment`, not an independently chosen affine surrogate.

The right side is the coefficient-grid polynomial envelope, plus the proved
Taylor/grid approximation error at the post-entry center, plus the explicit
parameter-ball Lipschitz loss.  No Gaussian matrix-field-tail or row-fourth
assumption is made here; those remain separate requirements for stochastic
regularity. -/
theorem initializedPostEntryCandidateBall_hiddenCoordinate_abs_le_of_analyticCoefficientGrid
    {n r : ℕ} (d L : ℕ) (B A W H expansion etaInfinity radius : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) {step : ℝ}
    (hstep : 0 < step)
    (hreach : 2 * initializationPostFirstKickAnalyticTaylorCoefficientRadius
        n r B A W H target expansion ≤ step * L)
    (hball : ∀ t : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      trainableEuclideanDistance
        (ScheduledMMNNRun.postEntryTrajectory
          (initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z) 0)
        (ScheduledMMNNRun.postEntryCandidateSegment
          (initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z) t s)
          ≤ radius) :
    ∀ t : ℕ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ i : Fin r,
        |hiddenCoordinate (decodeInitialization z).1
            (ScheduledMMNNRun.postEntryCandidateSegment
              (initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z)
              t s) i x| ≤
          (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
              (initializationPostFirstKickAnalyticTaylorCoefficientRadius
                n r B A W H target expansion + step * L) +
            (Real.sqrt (n : ℝ) *
                analyticSineColumnFrobeniusNorm
                  (initializationPostFirstKickAnalyticColumn target expansion z)) *
                2 ^ (d + 1) / d.factorial +
              (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
                (Real.sqrt r * (Real.sqrt (r * (d + 1) : ℕ) * step)) +
              ((n : ℝ) + 1) * radius := by
  let run := initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z
  let R := initializationPostFirstKickAnalyticTaylorCoefficientRadius
    n r B A W H target expansion
  let gridError := (Real.sqrt (n : ℝ) *
      analyticSineColumnFrobeniusNorm
        (initializationPostFirstKickAnalyticColumn target expansion z)) *
        2 ^ (d + 1) / d.factorial +
      (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
        (Real.sqrt r * (Real.sqrt (r * (d + 1) : ℕ) * step))
  have hR : 0 ≤ R := by
    dsimp [R, initializationPostFirstKickAnalyticTaylorCoefficientRadius]
    apply le_trans _ (le_max_left _ _)
    exact mul_nonneg (by positivity)
      (postFirstKickHiddenWeightCoordinateUpper_nonneg n r B A W H target expansion
        hB hA hW hH)
  obtain ⟨u, hu⟩ := fullEntryEvent_exists_analyticTaylorCoefficientGridCurve_close
    d L B A W H hB hA hW hH z hz target expansion hstep hreach
  have hcenter : run.postEntryTrajectory 0 =
      simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval)
        (etaKick n r expansion) := by
    change (initializedPopulationGradientRun target (etaKick n r expansion) etaInfinity z).trajectory
        1 = _
    simp [initializedPopulationGradientRun, exactPopulationGradientRun,
      concreteScheduledMMNNRun, populationGradientTrajectory, learningRate_zero]
  intro t s hs x hx i
  have hgridApprox :
      |hiddenCoordinate (decodeInitialization z).1 (run.postEntryTrajectory 0) i x -
        analyticTaylorCoefficientGridCurve r d L R step u x i| ≤ gridError := by
    have h := hu x hx i
    rw [initializationPostFirstKickHiddenCurveContinuousMap_apply] at h
    rw [← hcenter] at h
    simpa [R, gridError, hiddenCurve] using h
  have hgridValue :
      |analyticTaylorCoefficientGridCurve r d L R step u x i| ≤
        (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) * (R + step * L) :=
    abs_analyticTaylorCoefficientGridCurve_apply_le r d L hR hstep.le u hx i
  have hcenterValue :
      |hiddenCoordinate (decodeInitialization z).1 (run.postEntryTrajectory 0) i x| ≤
        (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) * (R + step * L) +
          gridError := by
    calc
      _ = |(hiddenCoordinate (decodeInitialization z).1 (run.postEntryTrajectory 0) i x -
            analyticTaylorCoefficientGridCurve r d L R step u x i) +
            analyticTaylorCoefficientGridCurve r d L R step u x i| := by
        congr 1
        ring
      _ ≤ |hiddenCoordinate (decodeInitialization z).1 (run.postEntryTrajectory 0) i x -
            analyticTaylorCoefficientGridCurve r d L R step u x i| +
          |analyticTaylorCoefficientGridCurve r d L R step u x i| := abs_add_le _ _
      _ ≤ gridError +
          (∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) * (R + step * L) :=
        add_le_add hgridApprox hgridValue
      _ = _ := by ring
  have hmovement := abs_candidate_hiddenCoordinate_sub_le_distance_mul_width_add_one
    (decodeInitialization z).1 (run.postEntryTrajectory 0)
    (run.postEntryCandidateSegment t s) i x
  have hmovement' :
      |hiddenCoordinate (decodeInitialization z).1
          (run.postEntryCandidateSegment t s) i x -
        hiddenCoordinate (decodeInitialization z).1 (run.postEntryTrajectory 0) i x| ≤
        ((n : ℝ) + 1) * radius := by
    calc
      _ ≤ ((n : ℝ) + 1) * trainableEuclideanDistance
          (run.postEntryTrajectory 0) (run.postEntryCandidateSegment t s) := hmovement
      _ ≤ ((n : ℝ) + 1) * radius :=
        mul_le_mul_of_nonneg_left (hball t s hs) (by positivity)
  calc
    _ = |(hiddenCoordinate (decodeInitialization z).1
          (run.postEntryCandidateSegment t s) i x -
          hiddenCoordinate (decodeInitialization z).1 (run.postEntryTrajectory 0) i x) +
          hiddenCoordinate (decodeInitialization z).1 (run.postEntryTrajectory 0) i x| := by
      congr 1
      ring
    _ ≤ |hiddenCoordinate (decodeInitialization z).1
          (run.postEntryCandidateSegment t s) i x -
          hiddenCoordinate (decodeInitialization z).1 (run.postEntryTrajectory 0) i x| +
        |hiddenCoordinate (decodeInitialization z).1 (run.postEntryTrajectory 0) i x| :=
      abs_add_le _ _
    _ ≤ ((n : ℝ) + 1) * radius +
          ((∑ k ∈ Finset.range (d + 1), (2 : ℝ) ^ k / k.factorial) *
              (R + step * L) + gridError) :=
      add_le_add hmovement' hcenterValue
    _ = _ := by
      simp only [R, gridError]
      ring

private theorem norm_toLp_fin_le_sqrt_card_mul_of_abs_le
    {m : ℕ} (v : Fin m → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hcoord : ∀ i, |v i| ≤ C) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ ≤ Real.sqrt m * C := by
  have henergy :
      (∑ i, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m)) i‖ ^ 2) ≤
        (m : ℝ) * C ^ 2 := by
    calc
      _ = ∑ i, |v i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin m, C ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (m : ℝ) * C ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ i, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m)) i‖ ^ 2) ≤
        Real.sqrt ((m : ℝ) * C ^ 2) := Real.sqrt_le_sqrt henergy
    _ = Real.sqrt m * C := by
      rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]

/-- A stopped candidate within Euclidean trainable distance `radius` of the
literal first post-entry iterate remains in the paper's analytic sine class,
provided the full-entry coordinate cap is at most `n^2`.  This is the
coefficient-budget bridge needed to apply the uniform deterministic-tube grid
event to actual candidate curves; the selected-schedule proof of `hcap` is
kept separate. -/
theorem initializedPostEntryCandidate_analyticSineCoefficientBudget_of_ball
    {n r : ℕ} (target : RealTrigPolynomial) (B A W H expansion radius : ℝ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hn : 40 ≤ n) (hrank : (r : ℝ) ≤ 2 * (n : ℝ))
    (hradius : 0 ≤ radius) (hradiusCap : radius ≤ (n : ℝ))
    (hcap : postFirstKickHiddenWeightCoordinateUpper
      n r B A W H target expansion ≤ (n : ℝ) ^ 2)
    (z : InitializationCoordinate n r → ℝ)
    (hz : z ∈ fullEntryEvent n r B A W H)
    (parameters : TrainableParameters n r)
    (hball : trainableEuclideanDistance
      (simultaneousStep (decodeInitialization z).2
        (populationGradient (decodeInitialization z).1
          (decodeInitialization z).2 target.eval) (etaKick n r expansion)) parameters ≤
        radius) :
    ‖(WithLp.toLp 2 parameters.hiddenBias : EuclideanSpace ℝ (Fin r))‖ +
      analyticSineColumnFrobeniusNorm
        (fun j ↦ WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j)) ≤
      (n : ℝ) ^ 4 := by
  let center := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1
      (decodeInitialization z).2 target.eval) (etaKick n r expansion)
  let cap := postFirstKickHiddenWeightCoordinateUpper n r B A W H target expansion
  have hcap0 : 0 ≤ cap :=
    postFirstKickHiddenWeightCoordinateUpper_nonneg n r B A W H target expansion
      hB hA hW hH
  have hcoef : 0 ≤ cap + radius := add_nonneg hcap0 hradius
  have hnreal : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hcoefCap : cap + radius ≤ 2 * (n : ℝ) ^ 2 := by
    calc
      cap + radius ≤ (n : ℝ) ^ 2 + n := add_le_add hcap hradiusCap
      _ ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  have hcenterBias : ∀ i, |center.hiddenBias i| ≤ cap := by
    intro i
    exact fullEntryEvent_abs_populationGradientStep_hiddenBias_le
      B A W H (etaKick n r expansion) hB hA hW z hz target i
  have hcenterWeight : ∀ i j, |center.hiddenWeight i j| ≤ cap := by
    intro i j
    exact fullEntryEvent_abs_populationGradientStep_hiddenWeight_le
      B A W H (etaKick n r expansion) hB hA hW z hz target i j
  have hparameterBias : ∀ i, |parameters.hiddenBias i| ≤ cap + radius := by
    intro i
    calc
      |parameters.hiddenBias i| =
          |(parameters.hiddenBias i - center.hiddenBias i) + center.hiddenBias i| := by
            congr 1
            ring
      _ ≤ |parameters.hiddenBias i - center.hiddenBias i| + |center.hiddenBias i| :=
        abs_add_le _ _
      _ ≤ radius + cap := add_le_add
        ((abs_candidate_hiddenBias_sub_le_trainableEuclideanDistance center parameters i).trans
          hball) (hcenterBias i)
      _ = cap + radius := by ring
  have hparameterWeight : ∀ i j, |parameters.hiddenWeight i j| ≤ cap + radius := by
    intro i j
    calc
      |parameters.hiddenWeight i j| =
          |(parameters.hiddenWeight i j - center.hiddenWeight i j) +
            center.hiddenWeight i j| := by
            congr 1
            ring
      _ ≤ |parameters.hiddenWeight i j - center.hiddenWeight i j| +
          |center.hiddenWeight i j| := abs_add_le _ _
      _ ≤ radius + cap := add_le_add
        ((abs_candidate_hiddenWeight_sub_le_trainableEuclideanDistance center parameters
          i j).trans hball) (hcenterWeight i j)
      _ = cap + radius := by ring
  have hbiasNorm :
      ‖(WithLp.toLp 2 parameters.hiddenBias : EuclideanSpace ℝ (Fin r))‖ ≤
        Real.sqrt r * (cap + radius) :=
    norm_toLp_fin_le_sqrt_card_mul_of_abs_le parameters.hiddenBias hcoef hparameterBias
  have hcolumnNorm (j : Fin n) :
      ‖(WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j) :
        EuclideanSpace ℝ (Fin r))‖ ≤ Real.sqrt r * (cap + radius) :=
    norm_toLp_fin_le_sqrt_card_mul_of_abs_le
      (fun i ↦ parameters.hiddenWeight i j) hcoef (fun i ↦ hparameterWeight i j)
  have hweightFrob : analyticSineColumnFrobeniusNorm
      (fun j ↦ WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j)) ≤
        Real.sqrt ((n : ℝ) * (r : ℝ)) * (cap + radius) := by
    have hweightEnergy :
        (∑ j, ‖(WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j) :
          EuclideanSpace ℝ (Fin r))‖ ^ 2) ≤
          (n : ℝ) * (r : ℝ) * (cap + radius) ^ 2 := by
      calc
      ∑ j, ‖(WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j) :
        EuclideanSpace ℝ (Fin r))‖ ^ 2 ≤
          ∑ _j : Fin n, (Real.sqrt r * (cap + radius)) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ (norm_nonneg _) (hcolumnNorm j) 2
      _ = (n : ℝ) * (Real.sqrt r * (cap + radius)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      _ = (n : ℝ) * (r : ℝ) * (cap + radius) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
        ring
    unfold analyticSineColumnFrobeniusNorm
    calc
      Real.sqrt (∑ j, ‖(WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j) :
        EuclideanSpace ℝ (Fin r))‖ ^ 2) ≤
          Real.sqrt ((n : ℝ) * (r : ℝ) * (cap + radius) ^ 2) :=
        Real.sqrt_le_sqrt hweightEnergy
      _ = Real.sqrt ((n : ℝ) * (r : ℝ)) * (cap + radius) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
          abs_of_nonneg hcoef]
  have hrle : (r : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hsqrtR : Real.sqrt (r : ℝ) ≤ n :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hsqrtNR : Real.sqrt ((n : ℝ) * (r : ℝ)) ≤ 2 * n :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  calc
    _ ≤ Real.sqrt (r : ℝ) * (cap + radius) +
          Real.sqrt ((n : ℝ) * (r : ℝ)) * (cap + radius) :=
      add_le_add hbiasNorm hweightFrob
    _ ≤ n * (cap + radius) + 2 * n * (cap + radius) := by
      gcongr
    _ = 3 * n * (cap + radius) := by ring
    _ ≤ 6 * (n : ℝ) ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hcoefCap (by positivity)]
    _ ≤ (n : ℝ) ^ 4 := by
      calc
        6 * (n : ℝ) ^ 3 ≤ n * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (n : ℝ) ^ 4 := by ring

end

/-- At the selected schedule the literal frozen-high post-kick curve lies
in the `n^4` analytic coefficient ball whenever the exposed standardized
amplitude norm is at most `sqrt n`. -/
theorem eventually_frozenHighPostKick_analyticSineCoefficientBudget
    (target : RealTrigPolynomial) {R D lambda : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      let expansion := (Real.log (n : ℝ)) ^ lambda
      ∀ z : InitializationCoordinate n r → ℝ, z ∈ fullEntryEvent n r B B W B →
      ∀ high : InitialAmplitudeEuclideanSpace n, ‖high‖ ≤ Real.sqrt (n : ℝ) →
      let frozen := initializationPostFirstKickStrictFrozenHighSample
        (nonAmplitudeEnvironmentTuple n r z) high
      ‖initializationPostFirstKickAnalyticCenter target expansion frozen‖ +
        analyticSineColumnFrobeniusNorm
          (initializationPostFirstKickAnalyticColumn target expansion frozen) ≤ (n : ℝ) ^ 4 := by
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D + 5) (by linarith)
  have hW := eventually_fullEntryGaussianOuterThreshold_logarithmicRank_le_two
    (D := D + 5) hR (by linarith)
  have heta := eventually_abs_etaKick_logKick_le_one_fiftieth R lambda
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  have htarget : ∀ᶠ n : ℕ in atTop, target.coefficientSum ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop target.coefficientSum)
  filter_upwards [eventually_ge_atTop (40 : ℕ), hB, hW, heta, hrank, htarget] with
    n hn hB hW heta hrank htarget
  dsimp only at hB hW ⊢
  intro z hz high hhigh
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  let expansion := (Real.log (n : ℝ)) ^ lambda
  let frozen := initializationPostFirstKickStrictFrozenHighSample
    (nonAmplitudeEnvironmentTuple n r z) high
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hentry : frozen ∈ fullEntryEvent n r B 2 W B := by
    apply fullEntryEvent_postFirstKickStrictFrozenHighSample z high hz
    intro k
    have hcoordinate : |high k| ≤ ‖high‖ := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le high k)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hsqrt.le)]
    calc
      _ ≤ (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left (hcoordinate.trans hhigh) (inv_nonneg.mpr hsqrt.le)
      _ = 1 := inv_mul_cancel₀ hsqrt.ne'
      _ < 2 := by norm_num
  have hcap := postFirstKickHiddenWeightCoordinateUpper_le_sq_width_of_smallCaps
    target (A := 2) hn hB0 (by norm_num) hW0 hB (by norm_num) hW hB htarget heta
  let parameters := simultaneousStep (decodeInitialization frozen).2
    (populationGradient (decodeInitialization frozen).1
      (decodeInitialization frozen).2 target.eval) (etaKick n r expansion)
  have hbudget := initializedPostEntryCandidate_analyticSineCoefficientBudget_of_ball
    target B 2 W B expansion 0 hB0 (by norm_num) hW0 hB0 hn hrank
    (by norm_num) (Nat.cast_nonneg n) hcap frozen hentry
    parameters (by simp [parameters, trainableEuclideanDistance, r])
  change ‖initializationPostFirstKickAnalyticCenter target expansion frozen‖ +
    analyticSineColumnFrobeniusNorm
      (initializationPostFirstKickAnalyticColumn target expansion frozen) ≤ _
  rw [show initializationPostFirstKickAnalyticCenter target expansion frozen =
      WithLp.toLp 2 parameters.hiddenBias by rfl,
    show initializationPostFirstKickAnalyticColumn target expansion frozen =
      (fun j ↦ WithLp.toLp 2 (fun i ↦ parameters.hiddenWeight i j)) by funext j; rfl]
  exact hbudget

#print axioms eventually_frozenHighPostKick_analyticSineCoefficientBudget

/-- The initial analytic coefficient budget is unchanged by the frozen-high
replacement and needs no amplitude norm premise. -/
theorem eventually_frozenHighInitial_analyticSineCoefficientBudget
    (target : RealTrigPolynomial) {R D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      let r := logarithmicHiddenRank R n
      let q := logarithmicTailTolerance n (D + 5)
      let B := fullEntryGaussianTrainableThreshold n r q
      let W := fullEntryGaussianOuterThreshold n r q
      ∀ z : InitializationCoordinate n r → ℝ, z ∈ fullEntryEvent n r B B W B →
      ∀ high : InitialAmplitudeEuclideanSpace n,
      let frozen := initializationPostFirstKickStrictFrozenHighSample
        (nonAmplitudeEnvironmentTuple n r z) high
      ‖initializationInitialAnalyticCenter frozen‖ +
        analyticSineColumnFrobeniusNorm (initializationInitialAnalyticColumn frozen) ≤
          (n : ℝ) ^ 4 := by
  have hB := eventually_fullEntryGaussianTrainableThreshold_logarithmicRank_le_two
    (R := R) (D := D + 5) (by linarith)
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  filter_upwards [eventually_ge_atTop (40 : ℕ), hB, hrank] with n hn hB hrank
  dsimp only at hB ⊢
  intro z hz high
  let r := logarithmicHiddenRank R n
  let q := logarithmicTailTolerance n (D + 5)
  let B := fullEntryGaussianTrainableThreshold n r q
  let W := fullEntryGaussianOuterThreshold n r q
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hcap : postFirstKickHiddenWeightCoordinateUpper n r B B W B target 0 ≤
      (n : ℝ) ^ 2 := by
    simp only [postFirstKickHiddenWeightCoordinateUpper, etaKick, mul_zero,
      zero_div, abs_zero, zero_mul, add_zero]
    have hnreal : (40 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hbudget := initializedPostEntryCandidate_analyticSineCoefficientBudget_of_ball
    target B B W B 0 0 hB0 hB0 hW0 hB0 hn hrank (by norm_num)
    (Nat.cast_nonneg n) hcap z hz
    (simultaneousStep (decodeInitialization z).2
      (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
      (etaKick n r 0)) (by simp [trainableEuclideanDistance, r])
  change ‖initializationInitialAnalyticCenter z‖ +
    analyticSineColumnFrobeniusNorm (initializationInitialAnalyticColumn z) ≤ _
  rw [show initializationInitialAnalyticCenter z =
      WithLp.toLp 2 (decodeInitialization z).2.hiddenBias by rfl,
    show initializationInitialAnalyticColumn z =
      (fun j ↦ WithLp.toLp 2 (fun i ↦ (decodeInitialization z).2.hiddenWeight i j)) by
        funext j; rfl]
  simpa [simultaneousStep, etaKick] using hbudget

#print axioms eventually_frozenHighInitial_analyticSineCoefficientBudget

/-- The selected Gaussian schedule supplies the first-kick coordinate cap
needed by the candidate-ball analytic-class bridge.  Thus the `n^4`
coefficient budget holds eventually for every full-entry sample and every
candidate in an eventual radius-at-most-`n` ball around the first post-entry
iterate. -/
theorem eventually_initializedPostEntryCandidate_analyticSineCoefficientBudget_of_selectedSchedule
    (target : RealTrigPolynomial) {R D lambda : ℝ} (hR : 2 ≤ R) (hD : 0 < D)
    (radius : ℕ → ℝ)
    (hradius : ∀ᶠ n : ℕ in atTop, 0 ≤ radius n)
    (hradiusCap : ∀ᶠ n : ℕ in atTop, radius n ≤ (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ z : InitializationCoordinate n (logarithmicHiddenRank R n) → ℝ,
        z ∈ fullEntryEvent n (logarithmicHiddenRank R n)
          (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n D))
          (fullEntryGaussianOuterThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n D))
          (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n D))
          (fullEntryGaussianTrainableThreshold n (logarithmicHiddenRank R n)
            (logarithmicTailTolerance n D)) →
        ∀ parameters : TrainableParameters n (logarithmicHiddenRank R n),
          trainableEuclideanDistance
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval)
                (etaKick n (logarithmicHiddenRank R n)
                  ((Real.log (n : ℝ)) ^ lambda))) parameters ≤ radius n →
            ‖(WithLp.toLp 2 parameters.hiddenBias :
                EuclideanSpace ℝ (Fin (logarithmicHiddenRank R n)))‖ +
              analyticSineColumnFrobeniusNorm
                (fun j ↦ WithLp.toLp 2
                  (fun i ↦ parameters.hiddenWeight i j)) ≤ (n : ℝ) ^ 4 := by
  have hcap := eventually_selected_postFirstKickHiddenWeightCoordinateUpper_le_sq_width
    target hR hD (lambda := lambda)
  have hrank := eventually_logarithmicHiddenRank_cast_le_two_mul (R := R)
  filter_upwards [hcap, hrank, hradius, hradiusCap,
    eventually_ge_atTop (40 : ℕ)] with n hcap hrank hradius hradiusCap hn
  let r := logarithmicHiddenRank R n
  let δ := logarithmicTailTolerance n D
  let T := fullEntryGaussianTrainableThreshold n r δ
  let O := fullEntryGaussianOuterThreshold n r δ
  let expansion := (Real.log (n : ℝ)) ^ lambda
  have hcap' :
      postFirstKickHiddenWeightCoordinateUpper n r T O T T target expansion ≤
        (n : ℝ) ^ 2 := by
    exact hcap
  have hrank' : (r : ℝ) ≤ 2 * (n : ℝ) := by
    simpa only [r] using hrank
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hO : 0 ≤ O := Real.sqrt_nonneg _
  intro z hz parameters hball
  exact initializedPostEntryCandidate_analyticSineCoefficientBudget_of_ball
    target T O T T expansion (radius n) hT hO hT hT hn hrank' hradius hradiusCap
    hcap' z hz parameters hball

#print axioms
  eventually_initializedPostEntryCandidate_analyticSineCoefficientBudget_of_selectedSchedule

#print axioms initializedPostEntryCandidateBall_hiddenCoordinate_abs_le_of_analyticCoefficientGrid
#print axioms initializedPostEntryCandidate_analyticSineCoefficientBudget_of_ball

end MMNNTrain
