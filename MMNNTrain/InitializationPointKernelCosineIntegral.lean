import MMNNTrain.InitializationPointKernelSparseMinorWitness
import MMNNTrain.ParametricNormalizedIntervalIntegral

/-!
# The scalar cosine factor of a point-score row coefficient

The literal coefficient is its selected outer weight times a scalar source
integral. At the zero outer row, that scalar integral is the simpler
residual--kernel pairing. This isolates the analytic nonvanishing target.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The part of a fixed-fiber point-score row coefficient left after
factoring out its selected outer-weight coordinate. -/
def outerFeatureMatrixFiberPointScoreCosineIntegral
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ)
    (k : Fin n) (p : ℝ × (Fin r → ℝ)) : ℝ :=
  ∫ y, outerFeatureMatrixFiberInitialResidualOffset e target y *
    Real.cos (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y) *
      innerKernel fixed x y ∂normalizedIntervalMeasure

/-- The literal point-score row coefficient is exactly the selected outer
weight times the scalar cosine integral. -/
theorem outerFeatureMatrixFiberPointScoreLinearCoefficient_eq_weight_mul_cosineIntegral
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ)
    (i : Fin r) (k : Fin n) (p : ℝ × (Fin r → ℝ)) :
    outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
      e target fixed x i k p =
        p.2 i * outerFeatureMatrixFiberPointScoreCosineIntegral
          e target fixed x k p := by
  unfold outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
    initialHiddenKickScoreLinearCoefficient
    outerFeatureMatrixFiberPointScoreCosineIntegral
  have hres (y : ℝ) :
      initialResidualOffset
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) target y =
        outerFeatureMatrixFiberInitialResidualOffset e target y := rfl
  have hphase (y : ℝ) :
      initialOuterPhaseFromEnvironment
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) k y =
        p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y := rfl
  have hweight :
      initialOuterWeightFromEnvironment
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))) k i =
        p.2 i := rfl
  simp_rw [hres, initialHiddenResponseFeature, hphase, hweight]
  calc
    (∫ y, outerFeatureMatrixFiberInitialResidualOffset e target y *
        (Real.cos (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y) * p.2 i) *
          innerKernel fixed x y ∂normalizedIntervalMeasure) =
        ∫ y, (outerFeatureMatrixFiberInitialResidualOffset e target y *
          Real.cos (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y) *
            innerKernel fixed x y) * p.2 i ∂normalizedIntervalMeasure := by
      congr 1
      funext y
      ring
    _ = (∫ y, outerFeatureMatrixFiberInitialResidualOffset e target y *
          Real.cos (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y) *
            innerKernel fixed x y ∂normalizedIntervalMeasure) * p.2 i := by
      rw [integral_mul_const]
    _ = p.2 i * _ := by ring

/-- At the zero complete outer row the cosine factor equals the bare
residual--point-kernel pairing. -/
theorem outerFeatureMatrixFiberPointScoreCosineIntegral_zeroRow
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (fixed : FixedParameters n r) (x : ℝ) (k : Fin n) :
    outerFeatureMatrixFiberPointScoreCosineIntegral e target fixed x k
      (0 : ℝ × (Fin r → ℝ)) =
        ∫ y, outerFeatureMatrixFiberInitialResidualOffset e target y *
          innerKernel fixed x y ∂normalizedIntervalMeasure := by
  simp [outerFeatureMatrixFiberPointScoreCosineIntegral,
    outerFeatureMatrixRowPhaseOffset]

/-- The scalar cosine factor varies continuously with the complete outer
phase/weight row for a fixed common environment and point kernel. -/
theorem continuous_outerFeatureMatrixFiberPointScoreCosineIntegral
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (fixed : FixedParameters n r) (x : ℝ) (k : Fin n) :
    Continuous (outerFeatureMatrixFiberPointScoreCosineIntegral
      e target fixed x k) := by
  let env : (ℝ × (Fin r → ℝ)) → NonAmplitudeEnvironment n r := fun p ↦
    nonAmplitudeEnvironmentTuple n r
      (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))
  have henv : Continuous env :=
    (continuous_nonAmplitudeEnvironmentTuple n r).comp
      (continuous_outerFeatureMatrixConstantRowReassembly e)
  have hres0 : Continuous (outerFeatureMatrixFiberInitialResidualOffset e target) := by
    unfold outerFeatureMatrixFiberInitialResidualOffset initialResidualOffset
    fun_prop
  have hres : Continuous (fun py : (ℝ × (Fin r → ℝ)) × ℝ ↦
      outerFeatureMatrixFiberInitialResidualOffset e target py.2) :=
    hres0.comp continuous_snd
  have hphase : Continuous (fun py : (ℝ × (Fin r → ℝ)) × ℝ ↦
      py.1.1 + outerFeatureMatrixRowPhaseOffset e k py.1.2 py.2) := by
    have hphase' := (continuous_uncurry_initialOuterPhaseFromEnvironment k).comp
      ((henv.comp continuous_fst).prodMk continuous_snd)
    convert hphase' using 1
    ext py
    rfl
  have hkernel : Continuous (fun py : (ℝ × (Fin r → ℝ)) × ℝ ↦
      innerKernel fixed x py.2) :=
    (continuous_innerKernel_right fixed x).comp continuous_snd
  have hjoint : Continuous (fun py : (ℝ × (Fin r → ℝ)) × ℝ ↦
      outerFeatureMatrixFiberInitialResidualOffset e target py.2 *
        Real.cos (py.1.1 + outerFeatureMatrixRowPhaseOffset e k py.1.2 py.2) *
          innerKernel fixed x py.2) :=
    (hres.mul (Real.continuous_cos.comp hphase)).mul hkernel
  let F : (ℝ × (Fin r → ℝ)) → ℝ → ℝ := fun p y ↦
      outerFeatureMatrixFiberInitialResidualOffset e target y *
      Real.cos (p.1 + outerFeatureMatrixRowPhaseOffset e k p.2 y) *
        innerKernel fixed x y
  have hF : Continuous F.uncurry := hjoint
  have hIntegral := continuous_parametric_normalizedInterval_integral_of_continuous F hF
  exact hIntegral

/-- If the bare residual--kernel pairing is nonzero, an arbitrarily small
positive one-coordinate outer weight makes the literal coefficient nonzero. -/
theorem exists_small_nonzero_outerWeight_pointScoreCoefficient_of_pairing_ne_zero
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : ℝ → ℝ) (htarget : Continuous target)
    (fixed : FixedParameters n r) (x : ℝ) (i : Fin r) (k : Fin n)
    (W : ℝ) (hW : 0 < W)
    (hpairing : (∫ y, outerFeatureMatrixFiberInitialResidualOffset e target y *
      innerKernel fixed x y ∂normalizedIntervalMeasure) ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t < W ∧
      outerFeatureMatrixFiberInitialHiddenKickPointScoreLinearCoefficient
        e target fixed x i k (0, Pi.single i t) ≠ 0 := by
  let f : ℝ → ℝ := fun t ↦ outerFeatureMatrixFiberPointScoreCosineIntegral
    e target fixed x k (0, Pi.single i t)
  have hsingle : Continuous (fun t : ℝ ↦ (Pi.single i t : Fin r → ℝ)) :=
    continuous_single (A := fun _ : Fin r ↦ ℝ) i
  have hf : Continuous f :=
    (continuous_outerFeatureMatrixFiberPointScoreCosineIntegral
      e target htarget fixed x k).comp
        (continuous_const.prodMk hsingle)
  have hf0 : f 0 ≠ 0 := by
    change outerFeatureMatrixFiberPointScoreCosineIntegral e target fixed x k
      (0, Pi.single i 0) ≠ 0
    have hzero : (0, Pi.single i (0 : ℝ)) = (0 : ℝ × (Fin r → ℝ)) := by simp
    rw [hzero, outerFeatureMatrixFiberPointScoreCosineIntegral_zeroRow]
    exact hpairing
  have hopen : IsOpen {t : ℝ | f t ≠ 0} := isOpen_ne_fun hf continuous_const
  obtain ⟨δ, hδ, hball⟩ := (Metric.isOpen_iff.mp hopen) 0 hf0
  let t : ℝ := min (W / 2) (δ / 2)
  have htpos : 0 < t := lt_min (half_pos hW) (half_pos hδ)
  have htW : t < W := (min_le_left _ _).trans_lt (half_lt_self hW)
  have htδ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hft : f t ≠ 0 := by
    apply hball
    simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_of_pos htpos] using htδ
  refine ⟨t, htpos, htW, ?_⟩
  rw [outerFeatureMatrixFiberPointScoreLinearCoefficient_eq_weight_mul_cosineIntegral]
  simpa only [Pi.single_eq_same, f] using mul_ne_zero (ne_of_gt htpos) hft

#print axioms outerFeatureMatrixFiberPointScoreLinearCoefficient_eq_weight_mul_cosineIntegral
#print axioms outerFeatureMatrixFiberPointScoreCosineIntegral_zeroRow
#print axioms continuous_outerFeatureMatrixFiberPointScoreCosineIntegral
#print axioms exists_small_nonzero_outerWeight_pointScoreCoefficient_of_pairing_ne_zero

end

end MMNNTrain
