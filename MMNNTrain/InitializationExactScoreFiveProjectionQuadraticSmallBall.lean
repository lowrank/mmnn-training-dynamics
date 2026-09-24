import MMNNTrain.InitializationActualScoreGaussianPolynomialBridge
import MMNNTrain.GaussianHilbertCovarianceFiveSmallBallShift

/-!
# Five-projection small ball for the exact frozen score

The exact score is a shifted Gaussian vector plus five centered Hermitian
quadratic forms. A covariance margin controls the Gaussian vector, while
signed spectral budgets control the nonlinear remainder. No independence
between these two parts is used.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The joint linear Gaussian map for five fixed hidden-space projections of
the exact score at one frozen section. -/
def exactScoreFiveProjectionLinearMap {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ) :
    InitialAmplitudeEuclideanSpace n →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦
      innerSL ℝ (exactScoreProjectedLinearCovector e target v (w j)))

/-- The deterministic trace shift in the five projected exact scores. -/
def exactScoreFiveProjectionShift {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun j ↦ (1 / 3 : ℝ) *
    (exactScoreProjectedHermitianMatrix e v (w j)).trace

/-- The five centered quadratic remainders in the exact score polynomial. -/
def exactScoreFiveProjectionQuadraticPart {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ)
    (z : InitializationCoordinate n r → ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun j ↦ sourceInitialHiddenQuadraticHermitianCenteredForm
    (exactScoreProjectedHermitianMatrix e v (w j))
    (initializationStandardizedOutputAmplitudeEuclideanVector n r z)

/-- The vector of five exact score projections on a fixed environment. -/
def exactScoreFiveProjectionVector {n r : ℕ}
    (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (w : Fin 5 → Fin r → ℝ)
    (z : InitializationCoordinate n r → ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun j ↦ exactScoreProjectedAtInitialization e target v (w j) z

private theorem exactScoreFiveProjectionVector_eq_decomposition
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (w : Fin 5 → Fin r → ℝ)
    (z : InitializationCoordinate n r → ℝ)
    (htarget : Continuous target) (hv : Continuous v) :
    exactScoreFiveProjectionVector e target v w z =
    exactScoreFiveProjectionShift e v w +
        exactScoreFiveProjectionLinearMap e target v w
          (initializationStandardizedOutputAmplitudeEuclideanVector n r z) +
        exactScoreFiveProjectionQuadraticPart e v w z := by
  ext j
  simp [exactScoreFiveProjectionVector, exactScoreFiveProjectionShift,
    exactScoreFiveProjectionLinearMap, exactScoreFiveProjectionQuadraticPart,
    EuclideanSpace.equiv, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, PiLp.toLp_apply]
  have h := exactScoreProjectedAtInitialization_eq_gaussianPart_add_centeredQuadratic
    hn e target v (w j) z htarget hv
  simp only [exactScoreProjectedGaussianPart] at h
  rw [h]
  ring_nf

/-- A five-dimensional covariance margin plus a uniform signed spectral
budget gives a small-ball bound for the *literal* exact score. The quadratic
term may be dependent on the Gaussian term; the proof only removes it by a
union bound. -/
theorem measure_exactScoreFiveProjectionVector_norm_le_of_quadratic_spectral_budget
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target v : ℝ → ℝ) (w : Fin 5 → Fin r → ℝ)
    {sigma radius remainderRadius tau spectralMass : ℝ}
    (htarget : Continuous target) (hv : Continuous v)
    (hsigma : 0 < sigma)
    (hsingular : sigma ≤
      LinearMap.singularValues
        ((Real.sqrt (1 / 3 : ℝ) • exactScoreFiveProjectionLinearMap e target v w).toLinearMap) 4)
    (hremainder : 0 ≤ remainderRadius) (htau : 0 ≤ tau)
    (hpositiveMass : ∀ j,
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
        (exactScoreProjectedHermitianMatrix e v (w j))
        (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)) k ^ 2 ≤ spectralMass)
    (hnegativeMass : ∀ j,
      ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue
        (-exactScoreProjectedHermitianMatrix e v (w j))
        (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)).neg k ^ 2 ≤ spectralMass)
    (hhalfPos : ∀ j k, tau * |sourceInitialHiddenSignedQuadraticEigenvalue
      (exactScoreProjectedHermitianMatrix e v (w j))
      (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)) k| / 3 ≤ 1 / 2)
    (hhalfNeg : ∀ j k, tau * |sourceInitialHiddenSignedQuadraticEigenvalue
      (-exactScoreProjectedHermitianMatrix e v (w j))
      (exactScoreProjectedHermitianMatrix_isHermitian e v (w j)).neg k| / 3 ≤ 1 / 2) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ‖exactScoreFiveProjectionVector e target v w z‖ ≤ radius} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (radius + remainderRadius))) ^ 5 +
      5 * ENNReal.ofReal (2 * Real.exp
        (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
          (tau ^ 2 / 9) * spectralMass)) := by
  let P : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let xi := initializationStandardizedOutputAmplitudeEuclideanVector n r
  let L := exactScoreFiveProjectionLinearMap e target v w
  let C := exactScoreFiveProjectionShift e v w
  let Q := exactScoreFiveProjectionQuadraticPart e v w
  have hGaussian : HasGaussianLaw (fun z ↦ L (xi z)) P := by
    simpa only [L, xi] using
      (initialization_standardizedOutputAmplitudeEuclideanVector_hasGaussianLaw n r).map_fun L
  let H : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (Real.sqrt (1 / 3 : ℝ) • L).toLinearMap
  have hcovariance : ∀ a b : EuclideanSpace ℝ (Fin 5),
      cov[fun z ↦ inner ℝ a (L (xi z)), fun z ↦ inner ℝ b (L (xi z)); P] =
        inner ℝ a ((H ∘ₗ H.adjoint) b) := by
    intro a b
    have h := covariance_initializationStandardizedOutputAmplitudeEuclidean_inner_comp
      (r := r) hn L a b
    have hadjoint : (Real.sqrt (1 / 3 : ℝ) • L).toLinearMap.adjoint =
        (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L).toLinearMap := by
      rw [ContinuousLinearMap.adjoint_toLinearMap]
      simp
    change cov[fun z ↦ inner ℝ a (L (xi z)),
      fun z ↦ inner ℝ b (L (xi z)); P] = _ at h ⊢
    rw [h]
    rw [hadjoint]
    change (1 / 3 : ℝ) * inner ℝ a (L (ContinuousLinearMap.adjoint L b)) =
      inner ℝ a (Real.sqrt (1 / 3 : ℝ) •
        L (Real.sqrt (1 / 3 : ℝ) • ContinuousLinearMap.adjoint L b))
    rw [map_smul, smul_smul, real_inner_smul_right,
      Real.mul_self_sqrt (by norm_num : 0 ≤ (1 / 3 : ℝ))]
  have hlinearSmall : P {z | ‖C + L (xi z)‖ ≤ radius + remainderRadius} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
        ENNReal.ofReal (2 * (radius + remainderRadius))) ^ 5 := by
    simpa only [P, H, C, L, xi] using
      measure_norm_const_add_le_of_hilbertGaussian_fifthMargin
        (F := EuclideanSpace ℝ (Fin 5))
        (exactScoreFiveProjectionShift e v w) hGaussian H hcovariance hsigma hsingular
          (u := radius + remainderRadius)
  have hquadraticCoord (j : Fin 5) (z : InitializationCoordinate n r → ℝ) :
      |Q z j| = |sourceInitialHiddenQuadraticHermitianCenteredForm
        (exactScoreProjectedHermitianMatrix e v (w j)) (xi z)| := by
    rfl
  have hquadraticTail (j : Fin 5) :
      P {z | remainderRadius / Real.sqrt 5 < |Q z j|} ≤
        ENNReal.ofReal (2 * Real.exp
          (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
            (tau ^ 2 / 9) * spectralMass)) := by
    let Mj := exactScoreProjectedHermitianMatrix e v (w j)
    let hMj := exactScoreProjectedHermitianMatrix_isHermitian e v (w j)
    have htail := measureReal_sourceInitialHiddenQuadraticHermitianCenteredForm_abs_gt_le
      (r := r) hn Mj hMj (threshold := remainderRadius / Real.sqrt 5) (tau := tau) htau
      (fun k ↦ hhalfPos j k) (fun k ↦ hhalfNeg j k)
    have hsumPos : ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Mj hMj k ^ 2 ≤
        spectralMass := by simpa only [Mj, hMj] using hpositiveMass j
    have hsumNeg : ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue (-Mj) hMj.neg k ^ 2 ≤
        spectralMass := by simpa only [Mj, hMj] using hnegativeMass j
    have hreal : P.real {z | remainderRadius / Real.sqrt 5 < |Q z j|} ≤
        2 * Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
          (tau ^ 2 / 9) * spectralMass) := by
      have hposExp : Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
          (tau ^ 2 / 9) * ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Mj hMj k ^ 2) ≤
          Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
            (tau ^ 2 / 9) * spectralMass) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_left hsumPos
          (by positivity : 0 ≤ (tau ^ 2 / 9 : ℝ))
        linarith
      have hnegExp : Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
          (tau ^ 2 / 9) * ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue (-Mj) hMj.neg k ^ 2) ≤
          Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
            (tau ^ 2 / 9) * spectralMass) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_left hsumNeg
          (by positivity : 0 ≤ (tau ^ 2 / 9 : ℝ))
        linarith
      calc
        P.real {z | remainderRadius / Real.sqrt 5 < |Q z j|} =
            P.real {z | remainderRadius / Real.sqrt 5 <
              |sourceInitialHiddenQuadraticHermitianCenteredForm Mj
                (xi z)|} := by
              rfl
        _ ≤ Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
              (tau ^ 2 / 9) * ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue Mj hMj k ^ 2) +
            Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
              (tau ^ 2 / 9) * ∑ k, sourceInitialHiddenSignedQuadraticEigenvalue (-Mj) hMj.neg k ^ 2) :=
              htail
        _ ≤ _ := by
          calc
            _ ≤ _ := add_le_add hposExp hnegExp
            _ = 2 * Real.exp (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
                (tau ^ 2 / 9) * spectralMass) := by ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Measure.real] using hreal)
  have hbad : {z | remainderRadius < ‖Q z‖} ⊆
      ⋃ j : Fin 5, {z | remainderRadius / Real.sqrt 5 < |Q z j|} := by
    intro z hz
    by_contra hall
    have hcoord : ∀ j, |Q z j| ≤ remainderRadius / Real.sqrt 5 := by
      intro j
      have hnot : z ∉ {z | remainderRadius / Real.sqrt 5 < |Q z j|} := by
        intro hzj
        exact hall (Set.mem_iUnion.mpr ⟨j, hzj⟩)
      exact le_of_not_gt hnot
    have hsum : ∑ j : Fin 5, (Q z j) ^ 2 ≤ remainderRadius ^ 2 := by
      calc
        ∑ j : Fin 5, (Q z j) ^ 2 ≤ ∑ _j : Fin 5,
            (remainderRadius / Real.sqrt 5) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]
            exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcoord j)
        _ = remainderRadius ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin]
          have hroot : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
          field_simp [ne_of_gt hroot]
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
          ring
    have hnorm : ‖Q z‖ ^ 2 = ∑ j : Fin 5, (Q z j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    have hle : ‖Q z‖ ≤ remainderRadius := by
      nlinarith [norm_nonneg (Q z), sq_nonneg (‖Q z‖), sq_nonneg remainderRadius]
    exact (not_lt_of_ge hle) hz
  have hbadMeasure : P {z | remainderRadius < ‖Q z‖} ≤
      ∑ j : Fin 5, ENNReal.ofReal (2 * Real.exp
        (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
          (tau ^ 2 / 9) * spectralMass)) := by
    calc
      P {z | remainderRadius < ‖Q z‖} ≤ P (⋃ j : Fin 5,
          {z | remainderRadius / Real.sqrt 5 < |Q z j|}) := measure_mono hbad
      _ ≤ ∑ j : Fin 5, P {z | remainderRadius / Real.sqrt 5 < |Q z j|} :=
        measure_iUnion_fintype_le P _
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hquadraticTail j
  have hsubset :
      {z | ‖exactScoreFiveProjectionVector e target v w z‖ ≤ radius} ⊆
        {z | remainderRadius < ‖Q z‖} ∪
          {z | ‖C + L (xi z)‖ ≤ radius + remainderRadius} := by
    intro z hz
    by_cases hq : remainderRadius < ‖Q z‖
    · exact Or.inl hq
    · right
      have hq' : ‖Q z‖ ≤ remainderRadius := le_of_not_gt hq
      have hdecomp := exactScoreFiveProjectionVector_eq_decomposition
        hn e target v w z htarget hv
      have hlinear : C + L (xi z) =
          exactScoreFiveProjectionVector e target v w z - Q z := by
        rw [hdecomp]
        abel
      change ‖C + L (xi z)‖ ≤ radius + remainderRadius
      rw [hlinear]
      calc
        ‖exactScoreFiveProjectionVector e target v w z - Q z‖ ≤
            ‖exactScoreFiveProjectionVector e target v w z‖ + ‖Q z‖ := norm_sub_le _ _
        _ ≤ radius + remainderRadius := add_le_add hz hq'
  calc
    P {z | ‖exactScoreFiveProjectionVector e target v w z‖ ≤ radius} ≤
        P ({z | remainderRadius < ‖Q z‖} ∪
          {z | ‖C + L (xi z)‖ ≤ radius + remainderRadius}) := measure_mono hsubset
    _ ≤ P {z | remainderRadius < ‖Q z‖} +
        P {z | ‖C + L (xi z)‖ ≤ radius + remainderRadius} := measure_union_le _ _
    _ ≤ (∑ j : Fin 5, ENNReal.ofReal (2 * Real.exp
          (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
            (tau ^ 2 / 9) * spectralMass))) +
        (ENNReal.ofReal ((√(2 * Real.pi) * sigma)⁻¹) *
          ENNReal.ofReal (2 * (radius + remainderRadius))) ^ 5 :=
      add_le_add hbadMeasure hlinearSmall
    _ = _ := by simp [Finset.sum_const, add_comm]

end

#print axioms measure_exactScoreFiveProjectionVector_norm_le_of_quadratic_spectral_budget

end MMNNTrain
