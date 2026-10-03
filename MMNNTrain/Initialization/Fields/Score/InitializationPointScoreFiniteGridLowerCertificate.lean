import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticPointKernelConcreteTail
import MMNNTrain.Initialization.Trajectory.InitializationSelectedScoreEnergyAntiConcentration
import MMNNTrain.Initialization.EntryKick.Fields.InitializationPostKickPointScoreSeparation
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickUpper

/-!
# A finite-grid lower certificate for the exact point score

The point-kernel small-box theorem already controls the full score energy at
one source point after selecting five hidden rows.  This file takes only the
finite union needed for a prescribed source grid and packages the resulting
event as the uniform-on-that-grid input to the post-kick separation theorem.
No new covariance, determinant, or analytic hypothesis is introduced.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

noncomputable section

/-- Every point in a prescribed finite grid has exact point-score energy
strictly larger than `t²`. -/
def initializationPointScoreFiniteGridLowerEvent {n r m : ℕ}
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (grid : Fin m → ℝ) (t : ℝ) :
    Set (InitializationCoordinate n r → ℝ) :=
  {z | ∀ j, t ^ 2 < ∑ i,
    (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) fixed (grid j) i) ^ 2}

/-- Membership is exactly the uniform finite-grid lower-score certificate
needed by the deterministic first-kick point geometry. -/
theorem initializationPointScoreFiniteGridLowerEvent_scoreEnergyAtLeast
    {n r m : ℕ} {target : ℝ → ℝ} {fixed : FixedParameters n r}
    {grid : Fin m → ℝ} {t : ℝ} {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationPointScoreFiniteGridLowerEvent target fixed grid t) (j : Fin m) :
    initialHiddenKickPointScoreEnergyAtLeast (nonAmplitudeEnvironmentTuple n r z) target
      (initializationOutputAmplitudeVector n r z) fixed (grid j) (t ^ 2) := by
  exact le_of_lt (hz j)

/-- The complement of the finite-grid event is the finite union of the
literal point-score energy small balls. -/
theorem initializationPointScoreFiniteGridLowerEvent_compl_eq_iUnion
    {n r m : ℕ} (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (grid : Fin m → ℝ) (t : ℝ) :
    (initializationPointScoreFiniteGridLowerEvent target fixed grid t)ᶜ =
      ⋃ j : Fin m, {z | ∑ i,
        (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) fixed (grid j) i) ^ 2 ≤ t ^ 2} := by
  ext z
  simp only [initializationPointScoreFiniteGridLowerEvent, mem_compl_iff, mem_setOf_eq,
    mem_iUnion]
  push_neg
  rfl

/-- A one-point five-score box estimate bounds failure of the full exact
point-score energy at that point. -/
theorem measure_pointScoreEnergy_le_sq_of_fiveBox
    {n r : ℕ} (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ)
    (a : Fin 5 → Fin r) {t : ℝ} (ht : 0 ≤ t) {failure : ℝ≥0∞}
    (hbox :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (finiteFiveAbsBoxEvent
          (initializationActualHiddenKickScoreFamily n r 5 target
            (fun _ ↦ innerKernel fixed x) a) t) ≤ failure) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) fixed x i) ^ 2 ≤ t ^ 2} ≤ failure := by
  simpa only [initialHiddenKickPointScore] using
    (measure_initialHiddenKickScore_sum_sq_le_of_selected_five_box
      target (innerKernel fixed x) a ht hbox)

/-- On full entry, one exact point-score coordinate has the explicit source
Lipschitz modulus inherited from the already-proved compactified score cap. -/
theorem fullEntryEvent_abs_initialHiddenKickPointScore_sub_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (x y : ℝ) (i : Fin r) :
    |initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i -
      initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 y i| ≤
      fullEntryCompactifiedExactScoreCoordinateUpper n B A W target * |x - y| := by
  by_cases hxy : x = y
  · subst y
    simp
  · have hcompact := fullEntryEvent_abs_initialHiddenKickCompactifiedChordScore_le
      B A W H hB hA hW z hz target hn x y i
    rw [initialHiddenKickCompactifiedChordScore_eq_pointScore_quotient
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 hxy
      target.continuous_eval i, abs_div] at hcompact
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mp hcompact

/-- Euclidean form of the full-entry point-score modulus. -/
theorem fullEntryEvent_norm_initialHiddenKickPointScoreEuclideanVector_sub_le
    {n r : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (x y : ℝ) :
    ‖initialHiddenKickPointScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x -
      initialHiddenKickPointScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 y‖ ≤
      Real.sqrt (r : ℝ) * fullEntryCompactifiedExactScoreCoordinateUpper n B A W target *
        |x - y| := by
  let C := fullEntryCompactifiedExactScoreCoordinateUpper n B A W target
  let d := |x - y|
  have hC : 0 ≤ C := by
    exact mul_nonneg
      (add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg n) hA))
        target.coefficientSum_nonneg)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hA) hW)
  have hcoordinate (i : Fin r) :
      |(initialHiddenKickPointScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x -
        initialHiddenKickPointScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 y) i| ≤ C * d := by
    change |initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i -
      initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 y i| ≤ C * d
    simpa only [C, d] using
      fullEntryEvent_abs_initialHiddenKickPointScore_sub_le
        B A W H hB hA hW z hz target hn x y i
  have hsq :
      ‖initialHiddenKickPointScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x -
        initialHiddenKickPointScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 y‖ ^ 2 ≤
        (r : ℝ) * (C * d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i, ‖(initialHiddenKickPointScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x -
        initialHiddenKickPointScoreEuclideanVector
          (nonAmplitudeEnvironmentTuple n r z) target.eval
          (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 y) i‖ ^ 2 ≤
          ∑ _i : Fin r, (C * d) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoordinate i) 2
      _ = (r : ℝ) * (C * d) ^ 2 := by simp [mul_comm]
  have hsqrt : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)
  change _ ≤ Real.sqrt (r : ℝ) * C * d
  have hright : 0 ≤ Real.sqrt (r : ℝ) * C * d :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) (abs_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg
    (initialHiddenKickPointScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x -
    initialHiddenKickPointScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 y)) hright).mp
  calc
    ‖initialHiddenKickPointScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x -
      initialHiddenKickPointScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 y‖ ^ 2 ≤
        (r : ℝ) * (C * d) ^ 2 := hsq
    _ = (Real.sqrt (r : ℝ) * C * d) ^ 2 := by
      calc
        (r : ℝ) * (C * d) ^ 2 = Real.sqrt (r : ℝ) ^ 2 * (C * d) ^ 2 :=
          congrArg (fun q : ℝ ↦ q * (C * d) ^ 2) hsqrt.symm
        _ = (Real.sqrt (r : ℝ) * C * d) ^ 2 := by ring

/-- A finite-grid lower certificate upgrades deterministically to every point
of `[-1,1]` once the grid radius pays the explicit full-entry score modulus. -/
theorem fullEntryEvent_finiteGridLowerEvent_uniformPointScoreEnergyAtLeast
    {n r m : ℕ} (B A W H : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (z : InitializationCoordinate n r → ℝ) (hz : z ∈ fullEntryEvent n r B A W H)
    (target : RealTrigPolynomial) (hn : n ≠ 0) (grid : Fin m → ℝ)
    (mesh u t : ℝ) (hmesh : 0 ≤ mesh) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hcover : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ j, |x - grid j| ≤ mesh)
    (hbudget : u + Real.sqrt (r : ℝ) *
      fullEntryCompactifiedExactScoreCoordinateUpper n B A W target * mesh ≤ t)
    (hgrid : z ∈ initializationPointScoreFiniteGridLowerEvent target.eval
      (decodeInitialization z).1 grid t) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      initialHiddenKickPointScoreEnergyAtLeast (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x (u ^ 2) := by
  intro x hx
  rcases hcover x hx with ⟨j, hj⟩
  let score := fun y ↦ initialHiddenKickPointScoreEuclideanVector
    (nonAmplitudeEnvironmentTuple n r z) target.eval
    (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 y
  have hC : 0 ≤ fullEntryCompactifiedExactScoreCoordinateUpper n B A W target := by
    exact mul_nonneg
      (add_nonneg (add_nonneg hB (mul_nonneg (Nat.cast_nonneg n) hA))
        target.coefficientSum_nonneg)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hA) hW)
  have hmod : ‖score x - score (grid j)‖ ≤ Real.sqrt (r : ℝ) *
      fullEntryCompactifiedExactScoreCoordinateUpper n B A W target * mesh := by
    exact (fullEntryEvent_norm_initialHiddenKickPointScoreEuclideanVector_sub_le
      B A W H hB hA hW z hz target hn x (grid j)).trans
        (mul_le_mul_of_nonneg_left hj (mul_nonneg (Real.sqrt_nonneg _)
          hC))
  have hgridNorm : t < ‖score (grid j)‖ := by
    have henergy := hgrid j
    change t < ‖initialHiddenKickPointScoreEuclideanVector
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 (grid j)‖
    rw [norm_initialHiddenKickPointScoreEuclideanVector]
    have hnonneg := Real.sqrt_nonneg (∑ i,
      (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 (grid j) i) ^ 2)
    have hsumsq : 0 ≤ ∑ i,
      (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 (grid j) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [Real.sq_sqrt hsumsq]
  have hxnorm : u ≤ ‖score x‖ := by
    have htriangle : ‖score (grid j)‖ ≤ ‖score x - score (grid j)‖ + ‖score x‖ := by
      calc
        ‖score (grid j)‖ = ‖score x - (score x - score (grid j))‖ := by
          congr 1
          abel
        _ ≤ ‖score x‖ + ‖score x - score (grid j)‖ := norm_sub_le _ _
        _ = ‖score x - score (grid j)‖ + ‖score x‖ := add_comm _ _
    linarith
  change u ^ 2 ≤ ∑ i,
    (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1 x i) ^ 2
  rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← norm_initialHiddenKickPointScoreEuclideanVector]
  exact pow_le_pow_left₀ hu hxnorm 2

/-- The strongest direct finite-grid consequence of the existing concrete
point-kernel ledger.  Every displayed charge is inherited verbatim from the
one-point determinant/small-box theorem; the only extra cost is the finite
union over the grid. -/
theorem measure_initializationPointScoreFiniteGridLowerEvent_compl_le
    {n r m : ℕ} (target : ℝ → ℝ) (fixed : FixedParameters n r)
    (grid : Fin m → ℝ) (a : Fin 5 → Fin r)
    (sigma delta eta d B A W H c : ℝ) {targetBound : ℝ}
    (hn : n ≠ 0) (hc : 0 ≤ c) (htarget : Continuous target)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (htargetBound : ∀ y, |target y| ≤ targetBound)
    (htrace : 0 < sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n
      (B + targetBound) W)
    (hsigma : sigma ^ 2 ≤ (1 / 3 : ℝ) *
      (d / sourceInitialHiddenKickQuadraticInnerKernelRowGramTraceBound n
        (B + targetBound) W ^ 4))
    (htraceHalf : c * sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W / 3 ≤
      1 / 2)
    (hexpTail : Real.exp (-(c * delta / 2) +
      c * sourceInitialHiddenKickQuadraticInnerKernelEnergyTraceBound n W / 3) ≤ eta)
    (R rho : ℝ)
    (E : Set ((Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ))
    (hE : MeasurableSet E) (hrho : 0 ≤ rho)
    (hresidual : ∀ e ∈ E, ∀ y,
      |outerFeatureMatrixFiberInitialResidualOffset e target y| ≤ R)
    (hmargin : ∀ j, ∀ e ∈ E, ∀ G : Matrix (Fin 5) (Fin 5) ℝ,
      (∀ i k, |G i k -
        outerFeatureMatrixFiberPointScoreTruncatedMeanMatrix e target fixed
          (fun _ ↦ grid j) a W i k| ≤ rho) → d ≤ G.det)
    {t : ℝ} (ht : 0 ≤ t) (hsigmaPos : 0 < sigma) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      (initializationPointScoreFiniteGridLowerEvent target fixed grid t)ᶜ ≤
      ∑ _j : Fin m, (
        (((initializationProbabilitySpace n r :
              Measure (InitializationCoordinate n r → ℝ)).map
              (outerFeatureMatrixEnvironmentTuple n r) Eᶜ +
            ENNReal.ofReal
              ((∑ _k : Fin n, ∑ _i : Fin r,
                2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
                50 * Real.exp (-rho ^ 2 /
                  (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
                    (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
                    (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W))))) +
          ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H)) +
          (ENNReal.ofReal eta +
            (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
              ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5)) := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let failure : ℝ≥0∞ :=
    ((μ.map (outerFeatureMatrixEnvironmentTuple n r) Eᶜ +
        ENNReal.ofReal
          ((∑ _k : Fin n, ∑ _i : Fin r,
            2 * Real.exp (-W ^ 2 / (2 * (outerWeightVariance r : ℝ)))) +
            50 * Real.exp (-rho ^ 2 /
              (2 * ∑ _k : Fin n, boundedIntervalSubgaussianVariance
                (-outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W)
                (outerFeatureMatrixFiberPointScoreGramEntryEnvelope n R W))))) +
      ENNReal.ofReal (fullEntryGaussianFailureBudget n r B A W H)) +
      (ENNReal.ofReal eta +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (Real.sqrt (5 : ℝ) * t + delta))) ^ 5)
  have hpoint (j : Fin m) :
      μ {z | ∑ i, (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
        (initializationOutputAmplitudeVector n r z) fixed (grid j) i) ^ 2 ≤ t ^ 2} ≤
        failure := by
    apply measure_pointScoreEnergy_le_sq_of_fiveBox target fixed (grid j) a ht
    simpa only [μ, failure] using
      (measure_hiddenKickFiveBox_le_innerKernel_concreteFiberDeterminantLedger
        target fixed (fun _ ↦ grid j) a sigma delta eta d B A W H c hn hc htarget
        hB hA hW hH htargetBound htrace hsigma htraceHalf hexpTail R rho E hE hrho
        hresidual (hmargin j) ht hsigmaPos)
  rw [initializationPointScoreFiniteGridLowerEvent_compl_eq_iUnion]
  calc
    μ (⋃ j : Fin m, {z | ∑ i,
        (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
          (initializationOutputAmplitudeVector n r z) fixed (grid j) i) ^ 2 ≤ t ^ 2}) ≤
        ∑ j : Fin m, μ {z | ∑ i,
          (initialHiddenKickPointScore (nonAmplitudeEnvironmentTuple n r z) target
            (initializationOutputAmplitudeVector n r z) fixed (grid j) i) ^ 2 ≤ t ^ 2} :=
      measure_iUnion_fintype_le μ _
    _ ≤ ∑ _j : Fin m, failure := Finset.sum_le_sum fun j _ ↦ hpoint j
    _ = _ := by
      simp only [failure, μ, add_assoc]

end

end MMNNTrain
