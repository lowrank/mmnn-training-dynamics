import MMNNTrain.Initialization.Fields.Score.InitializationExactScoreLinearCovarianceMatrixIdentity
import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenQuadraticRowGramCovariance
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterWeightNormalProjectionCoordinateChartSchurMargin
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Exact-score singular margin from the literal selected row Gram

For coordinate-selected hidden directions, the five exact-score amplitude
covectors are exactly the rows of the literal standardized linearization
matrix. Its row Gram already contains the factor `1 / n` from amplitude
standardization. The Gaussian covariance contributes one further factor
`1 / 3`, hence a row-Gram determinant floor `d` and trace ceiling `T` give
the fifth singular-value floor `sqrt (d / (3 * T^4))`.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- Coordinate selection identifies the five exact-score linear amplitude
map with the literal `5 × n` standardized coefficient map. In particular,
both sides include the coefficient normalization `1 / sqrt n`. -/
theorem exactScoreFiveProjectionLinearMap_coordinateTuple_eq_literalLinearization
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (a : Fin 5 → Fin r) :
    exactScoreFiveProjectionLinearMap e target v (outerWeightNormalCoordinateTuple r a) =
      sourceInitialHiddenKickQuadraticLiteralLinearization target (fun _ ↦ v) a e := by
  ext xi j
  rw [exactScoreFiveProjectionLinearMap_apply_coordinate,
    sourceInitialHiddenKickQuadraticLiteralLinearization_apply]
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, exactScoreProjectedLinearCovector,
    EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
    PiLp.continuousLinearEquiv_apply, PiLp.toLp_apply,
    outerWeightNormalCoordinateTuple]
  simp [Pi.single_apply]

private theorem inner_literalRowGram_toEuclideanLin_eq_dotProduct
    (G : Matrix (Fin 5) (Fin 5) ℝ) (y : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ y (G.toEuclideanLin y) =
      dotProduct (fun i ↦ y i) (G.mulVec fun i ↦ y i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [star_trivial]
  change G.mulVec y.ofLp ⬝ᵥ y.ofLp = y.ofLp ⬝ᵥ G.mulVec y.ofLp
  rw [dotProduct_comm]

private theorem literalRowGram_quadratic_lower_of_det_trace
    {n r : ℕ} (target : ℝ → ℝ) (v : Fin 5 → ℝ → ℝ)
    (a : Fin 5 → Fin r) (e : NonAmplitudeEnvironment n r)
    {d T : ℝ}
    (hdet : d ≤
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).det)
    (htrace :
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).trace ≤ T)
    (hT : 0 < T) (y : EuclideanSpace ℝ (Fin 5)) :
    (d / T ^ 4) * ‖y‖ ^ 2 ≤
      inner ℝ y
        ((sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram
          target v a e).toEuclideanLin y) := by
  have hquadratic := Matrix.quadratic_lower_fin_five_of_posSemidef_det_lower_trace_upper
    (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
    (posSemidef_sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e)
    hdet htrace hT (fun i ↦ y i)
  rw [inner_literalRowGram_toEuclideanLin_eq_dotProduct]
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    (d / T ^ 4) * ∑ i, (y i) ^ 2 =
        (d / T ^ 4) * dotProduct (fun i ↦ y i) (fun i ↦ y i) := by
          simp only [dotProduct, pow_two]
    _ ≤ dotProduct (fun i ↦ y i)
        ((sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target v a e).mulVec
          (fun i ↦ y i)) := hquadratic

/-- A determinant floor `d` and trace ceiling `T` for the literal selected
row Gram give an explicit positive lower bound for singular-value index `4`
of the correctly variance-scaled exact-score amplitude map. The selected
directions are `outerWeightNormalCoordinateTuple r a`; the score map and the
literal row Gram use the same `1 / sqrt n` normalization, while the Gaussian
amplitude covariance supplies the additional `sqrt (1 / 3)` scaling. -/
theorem
    exactScoreFiveProjectionLinearMap_singularValue_four_lower_of_literalSelectedRowGram_det_trace
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (target v : ℝ → ℝ)
    (a : Fin 5 → Fin r) {d T : ℝ} (hd : 0 < d)
    (hdet : d ≤
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target (fun _ ↦ v) a e).det)
    (htrace :
      (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram
        target (fun _ ↦ v) a e).trace ≤ T)
    (hT : 0 < T) :
    0 < Real.sqrt (d / (3 * T ^ 4)) ∧
      Real.sqrt (d / (3 * T ^ 4)) ≤ LinearMap.singularValues
        ((Real.sqrt (1 / 3 : ℝ) •
          exactScoreFiveProjectionLinearMap e target v
            (outerWeightNormalCoordinateTuple r a)).toLinearMap) 4 := by
  let G : Matrix (Fin 5) (Fin 5) ℝ :=
    sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target (fun _ ↦ v) a e
  let L : InitialAmplitudeEuclideanSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (Real.sqrt (1 / 3 : ℝ) •
      exactScoreFiveProjectionLinearMap e target v
        (outerWeightNormalCoordinateTuple r a)).toLinearMap
  have hdetG : d ≤ G.det := by simpa only [G] using hdet
  have htraceG : G.trace ≤ T := by simpa only [G] using htrace
  have hdetPos : 0 < G.det := lt_of_lt_of_le hd hdetG
  have hsourcePos : 0 < LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        sourceInitialHiddenKickQuadraticLiteralLinearization
          target (fun _ ↦ v) a e).toLinearMap)
      4 := by
    exact scaledLiteralLinearization_singularValue_four_pos_of_rowGram_det_pos
      target (fun _ ↦ v) a e hdetPos
  have hLsource : L =
      (Real.sqrt (1 / 3 : ℝ) •
        sourceInitialHiddenKickQuadraticLiteralLinearization
          target (fun _ ↦ v) a e).toLinearMap := by
    simp only [L, exactScoreFiveProjectionLinearMap_coordinateTuple_eq_literalLinearization]
  have hsingularPos : 0 < L.singularValues 4 := by
    simpa only [hLsource] using hsourcePos
  have hrange : 4 < Module.finrank ℝ L.range :=
    L.singularValues_pos_iff_lt_finrank_range.mp hsingularPos
  have hdim : 5 ≤ Module.finrank ℝ (InitialAmplitudeEuclideanSpace n) :=
    Nat.succ_le_iff.mpr (hrange.trans_le (LinearMap.finrank_range_le L))
  let x : InitialAmplitudeEuclideanSpace n :=
    L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim (4 : Fin 5))
  have hx : (L.adjoint ∘ₗ L) x = L.singularValues 4 ^ 2 • x := by
    dsimp [x]
    change (L.adjoint ∘ₗ L)
        (L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim (4 : Fin 5))) =
      L.singularValues 4 ^ 2 •
        L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl (Fin.castLE hdim (4 : Fin 5))
    rw [L.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl,
      ← L.sq_singularValues_fin rfl]
    simp only [Fin.val_castLE]
    simp [RCLike.ofReal_real_eq_id]
  have hxne : x ≠ 0 := by
    dsimp [x]
    exact L.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl |>.orthonormal.ne_zero _
  have hsingularSqPos : 0 < L.singularValues 4 ^ 2 := sq_pos_of_pos hsingularPos
  have hyne : L x ≠ 0 :=
    map_ne_zero_of_adjoint_comp_self_eigenvector_of_pos L hsingularSqPos hxne hx
  have hcodomainEigen : (L ∘ₗ L.adjoint) (L x) = L.singularValues 4 ^ 2 • L x :=
    map_adjoint_comp_self_eigenvector_to_self_comp_adjoint L hx
  have hGram : L ∘ₗ L.adjoint = (1 / 3 : ℝ) • G.toEuclideanLin := by
    rw [hLsource]
    simpa only [G] using
      scaledLiteralLinearization_comp_adjoint_eq_one_third_rowGram target (fun _ ↦ v) a e
  have hquadratic : (d / (3 * T ^ 4)) * ‖L x‖ ^ 2 ≤
      inner ℝ (L x) ((L ∘ₗ L.adjoint) (L x)) := by
    have hbase := literalRowGram_quadratic_lower_of_det_trace
      target (fun _ ↦ v) a e hdetG htraceG hT (L x)
    calc
      (d / (3 * T ^ 4)) * ‖L x‖ ^ 2 =
          (1 / 3 : ℝ) * ((d / T ^ 4) * ‖L x‖ ^ 2) := by
            field_simp [ne_of_gt hT]
      _ ≤ (1 / 3 : ℝ) * inner ℝ (L x) (G.toEuclideanLin (L x)) :=
        mul_le_mul_of_nonneg_left hbase (by norm_num)
      _ = inner ℝ (L x) ((L ∘ₗ L.adjoint) (L x)) := by
        rw [hGram, LinearMap.smul_apply, real_inner_smul_right]
  have hsingularSq : d / (3 * T ^ 4) ≤ L.singularValues 4 ^ 2 := by
    have hnormPos : 0 < ‖L x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyne)
    apply le_of_mul_le_mul_right _ hnormPos
    calc
      (d / (3 * T ^ 4)) * ‖L x‖ ^ 2 ≤
          inner ℝ (L x) ((L ∘ₗ L.adjoint) (L x)) := hquadratic
      _ = inner ℝ (L x) (L.singularValues 4 ^ 2 • L x) := by rw [hcodomainEigen]
      _ = L.singularValues 4 ^ 2 * ‖L x‖ ^ 2 := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hfloorPos : 0 < d / (3 * T ^ 4) := div_pos hd (by positivity)
  have hsigmaPos : 0 < Real.sqrt (d / (3 * T ^ 4)) := Real.sqrt_pos.2 hfloorPos
  have hsigmaSq : (Real.sqrt (d / (3 * T ^ 4))) ^ 2 ≤ L.singularValues 4 ^ 2 := by
    rw [Real.sq_sqrt hfloorPos.le]
    exact hsingularSq
  refine ⟨hsigmaPos, ?_⟩
  have hscaled : L.singularValues 4 = LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) •
        exactScoreFiveProjectionLinearMap e target v
          (outerWeightNormalCoordinateTuple r a)).toLinearMap)
      4 := by rfl
  rw [← hscaled]
  exact (sq_le_sq₀ hsigmaPos.le (L.singularValues_nonneg 4)).mp hsigmaSq

/-- A determinant floor and trace ceiling for the literal point-score row
Gram feed directly into the exact point-score small-ball estimate. The
quadratic spectral budget is supplied by the outer-weight cap. -/
theorem measure_initialHiddenKickScore_energy_le_sq_of_selectedRowGram_det_trace_outerWeightCap
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ) (a : Fin 5 → Fin r)
    {d T t remainderRadius tau W : ℝ}
    (htarget : Continuous target) (hd : 0 < d)
    (hdet : d ≤ (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram target
      (fun _ ↦ innerKernel fixed x) a e).det)
    (htrace : (sourceInitialHiddenKickQuadraticLiteralLinearizationRowGram
      target (fun _ ↦ innerKernel fixed x) a e).trace ≤ T)
    (hT : 0 < T) (ht : 0 ≤ t) (hremainder : 0 ≤ remainderRadius) (htau : 0 ≤ tau)
    (hW : 0 < W) (hhalf : tau * (2 * W) / 3 ≤ 1 / 2)
    (hweight : ∀ k i, |initialOuterWeightFromEnvironment e k i| ≤ W) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | ∑ i, (initialHiddenKickScore e target
        (initializationOutputAmplitudeVector n r z) (innerKernel fixed x) i) ^ 2 ≤ t ^ 2} ≤
      (ENNReal.ofReal ((√(2 * Real.pi) * Real.sqrt (d / (3 * T ^ 4)))⁻¹) *
        ENNReal.ofReal (2 * (Real.sqrt 5 * t + remainderRadius))) ^ 5 +
      5 * ENNReal.ofReal (2 * Real.exp
        (-(tau * (remainderRadius / Real.sqrt 5) / 2) +
          (tau ^ 2 / 9) * (2 * W) ^ 2)) := by
  have hmargin :=
    exactScoreFiveProjectionLinearMap_singularValue_four_lower_of_literalSelectedRowGram_det_trace
      e target (innerKernel fixed x) a hd hdet htrace hT
  have hselectors : exactScoreCoordinateSelector a = outerWeightNormalCoordinateTuple r a := by
    funext j i
    simp [exactScoreCoordinateSelector, outerWeightNormalCoordinateTuple, Pi.single_apply]
  have hsingular : Real.sqrt (d / (3 * T ^ 4)) ≤ LinearMap.singularValues
      ((Real.sqrt (1 / 3 : ℝ) • exactScoreFiveProjectionLinearMap e target
        (innerKernel fixed x) (exactScoreCoordinateSelector a)).toLinearMap) 4 := by
    simpa only [hselectors] using hmargin.2
  exact measure_initialHiddenKickScore_energy_le_sq_of_exactScoreFiveProjection_outerWeightCap
    (sigma := Real.sqrt (d / (3 * T ^ 4))) hn e target fixed x a htarget hmargin.1
    hsingular ht hremainder htau hW hhalf hweight

#print axioms measure_initialHiddenKickScore_energy_le_sq_of_selectedRowGram_det_trace_outerWeightCap

end

end MMNNTrain
