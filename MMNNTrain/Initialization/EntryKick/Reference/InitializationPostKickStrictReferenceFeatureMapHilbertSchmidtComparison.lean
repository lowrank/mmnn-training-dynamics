import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickActualFeatureMap
import MMNNTrain.Initialization.EntryKick.Covariance.InitializationPostKickStrictScoreCovariance
import MMNNTrain.Initialization.Reference.InitializationStrictComplementHilbertSchmidtReduction

/-!
The width-correct actual-versus-frozen feature-map comparison.

Covariance proximity cannot be inverted to control feature maps.  The direct
first-kick score comparison does control every normalized output feature,
however.  Summing the squared coordinate bounds cancels the `n⁻¹ᐟ²` source
normalization and gives the finite Hilbert--Schmidt estimate needed for the
literal discrepancy field.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Source high/complement bounds and an outer-row envelope control the
coordinate Hilbert--Schmidt norm of the actual-minus-frozen-high post-kick
feature map.  Unlike covariance comparison, this is a direct map estimate
with no width loss. -/
theorem euclideanBasisHilbertSchmidtNorm_initializationPostFirstKickOutputFeature_sub_candidate_le
    (target : RealTrigPolynomial) {n r M : ℕ} (hn : n ≠ 0)
    (tau expansion : ℝ) (z : InitializationCoordinate n r → ℝ)
    (D H E L : ℝ)
    (hD : ‖initialResidualOffsetL2 (nonAmplitudeEnvironmentTuple n r z) target.eval
      target.continuous_eval‖ ≤ D)
    (hH : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2‖ ≤ H)
    (hE : ‖sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
      (nonAmplitudeEnvironmentTuple n r z)
      (initializationActualStrictComplement (n := n) (r := r) M tau z)‖ ≤ E)
    (hL : 0 ≤ L)
    (hrow : ∀ k : Fin n, ∑ i, |(decodeInitialization z).1.outerWeight k i| ≤ L) :
    euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickOutputFeatureEuclideanSynthesis target
          (etaKick n r expansion) z -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion)
          (nonAmplitudeEnvironmentTuple n r z)
          (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2) ≤
      L * (Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))) := by
  let high := (initializationActualStrictEnvironmentHigh (n := n) (r := r) M tau z).2
  let hiddenError : ℝ :=
    Real.sqrt (r : ℝ) * |expansion| * (2 * E * (D + 2 * H + E))
  let actual := simultaneousStep (decodeInitialization z).2
    (populationGradient (decodeInitialization z).1 (decodeInitialization z).2 target.eval)
    (etaKick n r expansion)
  let frozen := initializationPostFirstKickStrictFrozenHighSample
    (nonAmplitudeEnvironmentTuple n r z) high
  let frozenParameters := initializationPostFirstKickStrictFrozenHighParameters target
    (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high
  have hnreal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
  have hinv : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := (inv_pos.mpr hsqrt).le
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have hH0 : 0 ≤ H := (norm_nonneg _).trans hH
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  have hhiddenError : 0 ≤ hiddenError := by
    dsimp only [hiddenError]
    positivity
  have hfixed : (decodeInitialization z).1 = (decodeInitialization frozen).1 := by
    dsimp only [frozen, high]
    exact decodeInitialization_fixed_eq_postFirstKickStrictFrozenHighSample z _
  have hrow' (k : Fin n) :
      ∑ i, |(decodeInitialization frozen).1.outerWeight k i| ≤ L := by
    simpa only [hfixed] using hrow k
  have hhidden (i : Fin r) (x : ℝ) :
      |hiddenCoordinate (decodeInitialization frozen).1 actual i x -
        hiddenCoordinate (decodeInitialization frozen).1 frozenParameters i x| ≤
        hiddenError := by
    dsimp only [actual, frozenParameters, hiddenError]
    simpa only [hfixed, initializationPostFirstKickStrictFrozenHighParameters] using
      (abs_hiddenCoordinate_etaKick_sub_postFirstKickStrictFrozenHigh_le_of_sourceL2_bounds
        target hn tau expansion z x i D H E hD hH hE)
  have hfeature (k : Fin n) :
      ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target
          (etaKick n r expansion) z -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high)
          (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ≤
        (Real.sqrt (n : ℝ))⁻¹ * (L * hiddenError) := by
    have houter :
        ‖outerFeatureL2 (decodeInitialization frozen).1 actual k -
          outerFeatureL2 (decodeInitialization frozen).1 frozenParameters k‖ ≤
          L * hiddenError := by
      calc
        ‖outerFeatureL2 (decodeInitialization frozen).1 actual k -
            outerFeatureL2 (decodeInitialization frozen).1 frozenParameters k‖ ≤
            (∑ i, |(decodeInitialization frozen).1.outerWeight k i|) * hiddenError :=
          norm_sub_outerFeatureL2_le_of_uniform_hiddenCoordinate_parameter_difference
            (decodeInitialization frozen).1 frozenParameters actual k hiddenError
            hhiddenError hhidden
        _ ≤ L * hiddenError :=
          mul_le_mul_of_nonneg_right (hrow' k) hhiddenError
    change ‖normalizedOutputFeatureEuclideanSynthesis (decodeInitialization z).1 actual
        (EuclideanSpace.basisFun (Fin n) ℝ k) -
      normalizedOutputFeatureEuclideanSynthesis (decodeInitialization frozen).1 frozenParameters
        (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ≤ _
    rw [hfixed, normalizedOutputFeatureEuclideanSynthesis_basisFun,
      normalizedOutputFeatureEuclideanSynthesis_basisFun, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt)]
    exact mul_le_mul_of_nonneg_left houter hinv
  have hbound : 0 ≤ L * hiddenError := mul_nonneg hL hhiddenError
  have hnorm : 0 ≤ euclideanBasisHilbertSchmidtNorm
      (initializationPostFirstKickOutputFeatureEuclideanSynthesis target
          (etaKick n r expansion) z -
        initializationPostFirstKickStrictReferenceCandidateFeatureMap target
          (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high) := by
    unfold euclideanBasisHilbertSchmidtNorm
    exact norm_nonneg _
  apply (sq_le_sq₀ hnorm hbound).mp
  rw [euclideanBasisHilbertSchmidtNorm_sq]
  calc
    ∑ k : Fin n,
        ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target
            (etaKick n r expansion) z -
          initializationPostFirstKickStrictReferenceCandidateFeatureMap target
            (etaKick n r expansion) (nonAmplitudeEnvironmentTuple n r z) high)
            (EuclideanSpace.basisFun (Fin n) ℝ k)‖ ^ 2 ≤
        ∑ _k : Fin n, ((Real.sqrt (n : ℝ))⁻¹ * (L * hiddenError)) ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hinv hbound)).mpr (hfeature k)
    _ = (L * hiddenError) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hscale : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2 = 1 := by
        calc
          (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2 =
              (Real.sqrt (n : ℝ)) ^ 2 * (Real.sqrt (n : ℝ))⁻¹ ^ 2 := by
                rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          _ = 1 := by
            rw [← mul_pow]
            simp [ne_of_gt hsqrt]
      calc
        (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * (L * hiddenError)) ^ 2 =
            ((n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2) * (L * hiddenError) ^ 2 := by
              ring
        _ = (L * hiddenError) ^ 2 := by rw [hscale, one_mul]

end

end MMNNTrain
