import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickActualFeatureMap
import MMNNTrain.Initialization.SourceOutput.InitializationSourceHiddenResponseContraction
import MMNNTrain.Initialization.Conditioning.Amplitudes.InitializationAmplitudeL2HilbertFields
import MMNNTrain.Paper.DeterministicTubeRenewalHilbertRow
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The actual source-to-post-kick renewal operator

This module identifies the action of the literal post-first-kick synthesis
composed with the adjoint of the full initial source map.  The identity is
finite-rank algebra, with the two source fields entering in their exact
`n⁻¹ᐟ²` normalization.  In particular, it identifies the scalar sine--sine
block and the right weighted sine--cosine block; no covariance approximation
or probabilistic assertion is used.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

private theorem inner_initialOutputAmplitudeL2LinearMap_single
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n)
    (g : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (initialOutputAmplitudeL2LinearMap e (Pi.single k 1)) g =
      ∫ y, initialOuterFeatureFromEnvironment e k y * g y
        ∂normalizedIntervalMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [initialOutputAmplitudeL2LinearMap_coeFn_ae e (Pi.single k 1)]
    with y hy
  rw [hy, Real.inner_apply]
  simp [initialOutputAmplitudeLinearMap, Pi.single_apply]

private theorem inner_initialHiddenResponseL2LinearMap_single
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r)
    (g : Lp ℝ 2 normalizedIntervalMeasure) :
    inner ℝ (initialHiddenResponseL2LinearMap e i (Pi.single k 1)) g =
      ∫ y, initialHiddenResponseFeature e k i y * g y
        ∂normalizedIntervalMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [initialHiddenResponseL2LinearMap_coeFn_ae e i (Pi.single k 1)]
    with y hy
  rw [hy, Real.inner_apply]
  simp [initialHiddenResponseLinearMap, initialHiddenResponseFeature,
    Pi.single_apply]

private theorem sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basis_none
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (EuclideanSpace.basisFun (Fin n) ℝ k)) none =
      (Real.sqrt (n : ℝ))⁻¹ •
        initialOutputAmplitudeL2LinearMap e (Pi.single k 1) := by
  rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply]
  have hcoordinate :
      (EuclideanSpace.equiv (Fin n) ℝ)
        (EuclideanSpace.basisFun (Fin n) ℝ k) = Pi.single k 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [hcoordinate]
  rw [sourceInitialAmplitudeL2HilbertContinuousLinearMap_apply, map_smul]
  change ((Real.sqrt (n : ℝ))⁻¹ •
      initialAmplitudeL2HilbertLinearMap e (Pi.single k 1)) none = _
  rw [WithLp.ofLp_smul]
  change (Real.sqrt (n : ℝ))⁻¹ •
      initialAmplitudeL2HilbertLinearMap e (Pi.single k 1) none = _
  rw [initialAmplitudeL2HilbertLinearMap_apply_none]

private theorem sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basis_some
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r) :
    (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (EuclideanSpace.basisFun (Fin n) ℝ k)) (some i) =
      (Real.sqrt (n : ℝ))⁻¹ •
        initialHiddenResponseL2LinearMap e i (Pi.single k 1) := by
  rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply]
  have hcoordinate :
      (EuclideanSpace.equiv (Fin n) ℝ)
        (EuclideanSpace.basisFun (Fin n) ℝ k) = Pi.single k 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [hcoordinate]
  rw [sourceInitialAmplitudeL2HilbertContinuousLinearMap_apply, map_smul]
  change ((Real.sqrt (n : ℝ))⁻¹ •
      initialAmplitudeL2HilbertLinearMap e (Pi.single k 1)) (some i) = _
  rw [WithLp.ofLp_smul]
  change (Real.sqrt (n : ℝ))⁻¹ •
      initialAmplitudeL2HilbertLinearMap e (Pi.single k 1) (some i) = _
  rw [initialAmplitudeL2HilbertLinearMap_apply_some]

private theorem sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_adjoint_basis
    {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (f : InitialAmplitudeL2HilbertField r) (k : Fin n) :
    ContinuousLinearMap.adjoint
        (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e) f k =
      (Real.sqrt (n : ℝ))⁻¹ *
        (∫ y, initialOuterFeatureFromEnvironment e k y * f none y
          ∂normalizedIntervalMeasure +
          ∑ i, ∫ y, initialHiddenResponseFeature e k i y * f (some i) y
            ∂normalizedIntervalMeasure) := by
  let U := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
  calc
    ContinuousLinearMap.adjoint U f k =
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)
          (ContinuousLinearMap.adjoint U f) := by
            rw [EuclideanSpace.basisFun_inner]
    _ = inner ℝ (U (EuclideanSpace.basisFun (Fin n) ℝ k)) f := by
          rw [ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by
          change inner ℝ
            (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
              (EuclideanSpace.basisFun (Fin n) ℝ k)) f = _
          rw [PiLp.inner_apply, Fintype.sum_option]
          simp_rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basis_none,
            sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basis_some]
          simp only [inner_smul_left, starRingEnd_apply, star_trivial]
          simp_rw [inner_initialOutputAmplitudeL2LinearMap_single,
            inner_initialHiddenResponseL2LinearMap_single]
          rw [← Finset.mul_sum]
          ring

private theorem outerPhase_eq_initializationOuterFeatureMatrixRowPhase
    {n r : ℕ} (z : InitializationCoordinate n r → ℝ)
    (parameters : TrainableParameters n r) (k : Fin n) (x : ℝ) :
    outerPhase (decodeInitialization z).1 parameters k x =
      (initializationOuterFeatureMatrix n r z k).1 +
        ∑ i, (initializationOuterFeatureMatrix n r z k).2 i *
          hiddenCurve (decodeInitialization z).1 parameters x i := by
  simp [outerPhase, hiddenCurve, initializationOuterFeatureMatrix,
    initializationOuterFeatureRowPair, initializationOuterWeightRowVector,
    decodeInitialization]

private theorem deterministicTubeRenewalThreeBlockRowValue_scalar_apply
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (x y : ℝ) :
    deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y
        (Sum.inl (0 : Fin 1)) =
      Real.sin (p.1 + ∑ i, p.2 i * Theta x i) *
        Real.sin (p.1 + ∑ i, p.2 i * Psi y i) := by
  simp [deterministicTubeRenewalThreeBlockRowValue,
    deterministicTubeRenewalDirectSumValue]

private theorem deterministicTubeRenewalThreeBlockRowValue_right_apply
    {r : ℕ} (Theta Psi : ℝ → Fin r → ℝ)
    (p : ℝ × (Fin r → ℝ)) (x y : ℝ) (i : Fin r) :
    deterministicTubeRenewalThreeBlockRowValue Theta Psi p x y
        (Sum.inr (Sum.inr i)) =
      Real.sin (p.1 + ∑ j, p.2 j * Theta x j) * p.2 i *
        Real.cos (p.1 + ∑ j, p.2 j * Psi y j) := by
  simp [deterministicTubeRenewalThreeBlockRowValue,
    deterministicTubeRenewalDirectSumValue]

/-- The actual post-first-kick synthesis composed with the adjoint of the
full initial source map acts by the empirical three-block renewal kernel.
The scalar block pairs with the output field `f none`; the right weighted
block pairs with each hidden field `f (some i)`.  Both source maps contribute
their prescribed `n⁻¹ᐟ²` factor, giving the paper's exact `1/n` normalization.
-/
theorem initializationActualRenewalCrossOperatorAction
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (expansion : ℝ) (z : InitializationCoordinate n r → ℝ)
    (f : InitialAmplitudeL2HilbertField r) :
    (initializationPostFirstKickOutputFeatureEuclideanSynthesis target
      (etaKick n r expansion) z).comp
        (ContinuousLinearMap.adjoint
          (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap
            (nonAmplitudeEnvironmentTuple n r z))) f =ᵐ[normalizedIntervalMeasure]
      fun x ↦ (n : ℝ)⁻¹ * ∑ k,
        (∫ y,
          deterministicTubeRenewalThreeBlockRowValue
            (hiddenCurve (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval)
                (etaKick n r expansion)))
            (hiddenCurve (decodeInitialization z).1 (decodeInitialization z).2)
            (initializationOuterFeatureMatrix n r z k) x y
            (Sum.inl (0 : Fin 1)) * f none y ∂normalizedIntervalMeasure +
        ∑ i, ∫ y,
          deterministicTubeRenewalThreeBlockRowValue
            (hiddenCurve (decodeInitialization z).1
              (simultaneousStep (decodeInitialization z).2
                (populationGradient (decodeInitialization z).1
                  (decodeInitialization z).2 target.eval)
                (etaKick n r expansion)))
            (hiddenCurve (decodeInitialization z).1 (decodeInitialization z).2)
            (initializationOuterFeatureMatrix n r z k) x y
            (Sum.inr (Sum.inr i)) * f (some i) y ∂normalizedIntervalMeasure) := by
  let fixed := (decodeInitialization z).1
  let initial := (decodeInitialization z).2
  let updated := simultaneousStep initial
    (populationGradient fixed initial target.eval) (etaKick n r expansion)
  let e := nonAmplitudeEnvironmentTuple n r z
  let U := sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
  let T := initializationPostFirstKickOutputFeatureEuclideanSynthesis target
    (etaKick n r expansion) z
  let Theta : ℝ → Fin r → ℝ := hiddenCurve fixed updated
  let Psi : ℝ → Fin r → ℝ := hiddenCurve fixed initial
  let rows : Fin n → ℝ × (Fin r → ℝ) := initializationOuterFeatureMatrix n r z
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hc : c ^ 2 = (n : ℝ)⁻¹ := by
    dsimp [c]
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [inv_pow, Real.sq_sqrt hnR.le]
  have hadjoint (k : Fin n) :
      ContinuousLinearMap.adjoint U f k = c *
        (∫ y, initialOuterFeatureFromEnvironment e k y * f none y
          ∂normalizedIntervalMeasure +
          ∑ i, ∫ y, initialHiddenResponseFeature e k i y * f (some i) y
            ∂normalizedIntervalMeasure) := by
    simpa [U, c] using
      sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_adjoint_basis e f k
  have hnewPhase (k : Fin n) (x : ℝ) :
      outerPhase fixed updated k x =
        (rows k).1 + ∑ i, (rows k).2 i * Theta x i := by
    simpa [fixed, updated, rows, Theta] using
      outerPhase_eq_initializationOuterFeatureMatrixRowPhase z updated k x
  have holdPhase (k : Fin n) (y : ℝ) :
      initialOuterPhaseFromEnvironment e k y =
        (rows k).1 + ∑ i, (rows k).2 i * Psi y i := by
    rw [initialOuterPhaseFromEnvironment_nonAmplitudeEnvironmentTuple]
    simpa [fixed, initial, rows, Psi] using
      outerPhase_eq_initializationOuterFeatureMatrixRowPhase z initial k y
  have hweight (k : Fin n) (i : Fin r) :
      (rows k).2 i = initialOuterWeightFromEnvironment e k i := by
    rw [initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple]
    simp [rows, initializationOuterFeatureMatrix,
      initializationOuterFeatureRowPair, initializationOuterWeightRowVector,
      decodeInitialization]
  have hscalar (k : Fin n) (x y : ℝ) :
      deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) x y
          (Sum.inl (0 : Fin 1)) =
        outerFeature fixed updated k x * initialOuterFeatureFromEnvironment e k y := by
    rw [deterministicTubeRenewalThreeBlockRowValue_scalar_apply]
    rw [outerFeature, hnewPhase, initialOuterFeatureFromEnvironment,
      holdPhase]
  have hright (k : Fin n) (i : Fin r) (x y : ℝ) :
      deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) x y
          (Sum.inr (Sum.inr i)) =
        outerFeature fixed updated k x * initialHiddenResponseFeature e k i y := by
    rw [deterministicTubeRenewalThreeBlockRowValue_right_apply]
    rw [outerFeature, hnewPhase, initialHiddenResponseFeature, holdPhase]
    rw [← hweight k i]
    ring
  have hscalarInt (k : Fin n) (x : ℝ) :
      (∫ y, deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) x y
          (Sum.inl (0 : Fin 1)) * f none y ∂normalizedIntervalMeasure) =
        outerFeature fixed updated k x *
          ∫ y, initialOuterFeatureFromEnvironment e k y * f none y
            ∂normalizedIntervalMeasure := by
    calc
      _ = ∫ y, outerFeature fixed updated k x *
          (initialOuterFeatureFromEnvironment e k y * f none y)
          ∂normalizedIntervalMeasure := by
            apply integral_congr_ae
            filter_upwards with y
            rw [hscalar]
            ring
      _ = _ := integral_const_mul _ _
  have hrightInt (k : Fin n) (i : Fin r) (x : ℝ) :
      (∫ y, deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) x y
          (Sum.inr (Sum.inr i)) * f (some i) y ∂normalizedIntervalMeasure) =
        outerFeature fixed updated k x *
          ∫ y, initialHiddenResponseFeature e k i y * f (some i) y
            ∂normalizedIntervalMeasure := by
    calc
      _ = ∫ y, outerFeature fixed updated k x *
          (initialHiddenResponseFeature e k i y * f (some i) y)
          ∂normalizedIntervalMeasure := by
            apply integral_congr_ae
            filter_upwards with y
            rw [hright]
            ring
      _ = _ := integral_const_mul _ _
  have haction : T (ContinuousLinearMap.adjoint U f) =ᵐ[normalizedIntervalMeasure]
      fun x ↦ c * ∑ k,
        (ContinuousLinearMap.adjoint U f k) * outerFeature fixed updated k x := by
    change initializationPostFirstKickOutputFeatureEuclideanSynthesis target
      (etaKick n r expansion) z (ContinuousLinearMap.adjoint U f) =ᵐ[normalizedIntervalMeasure] _
    have hsynthesis := outerFeatureSynthesis_coeFn_ae fixed updated
      (EuclideanSpace.equiv (Fin n) ℝ (ContinuousLinearMap.adjoint U f))
    rw [initializationPostFirstKickOutputFeatureEuclideanSynthesis_apply]
    filter_upwards [Lp.coeFn_smul c
        (outerFeatureSynthesis fixed updated
          (EuclideanSpace.equiv (Fin n) ℝ (ContinuousLinearMap.adjoint U f))),
      hsynthesis] with x hscale hsynth
    rw [hscale]
    have hpoint := congrArg (fun a : ℝ => c * a) hsynth
    simpa only [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv,
      PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul] using hpoint
  change T (ContinuousLinearMap.adjoint U f) =ᵐ[normalizedIntervalMeasure] _
  filter_upwards [haction] with x hx
  rw [hx]
  simp_rw [hadjoint]
  have hrow :
      (∑ k,
        (∫ y, deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k) x y
            (Sum.inl (0 : Fin 1)) * f none y ∂normalizedIntervalMeasure +
          ∑ i, ∫ y, deterministicTubeRenewalThreeBlockRowValue
            Theta Psi (rows k) x y (Sum.inr (Sum.inr i)) * f (some i) y
            ∂normalizedIntervalMeasure)) =
        ∑ k, (outerFeature fixed updated k x *
            ∫ y, initialOuterFeatureFromEnvironment e k y * f none y
              ∂normalizedIntervalMeasure +
          ∑ i, outerFeature fixed updated k x *
            ∫ y, initialHiddenResponseFeature e k i y * f (some i) y
              ∂normalizedIntervalMeasure) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hscalarInt]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact hrightInt k i x
  have hscaleSum :
      c * ∑ k, (c *
          (∫ y, initialOuterFeatureFromEnvironment e k y * f none y
              ∂normalizedIntervalMeasure +
            ∑ i, ∫ y, initialHiddenResponseFeature e k i y * f (some i) y
              ∂normalizedIntervalMeasure)) * outerFeature fixed updated k x =
        c ^ 2 * ∑ k, (outerFeature fixed updated k x *
            ∫ y, initialOuterFeatureFromEnvironment e k y * f none y
              ∂normalizedIntervalMeasure +
          ∑ i, outerFeature fixed updated k x *
            ∫ y, initialHiddenResponseFeature e k i y * f (some i) y
              ∂normalizedIntervalMeasure) := by
    calc
      _ = ∑ k, c * (c *
          (∫ y, initialOuterFeatureFromEnvironment e k y * f none y
              ∂normalizedIntervalMeasure +
            ∑ i, ∫ y, initialHiddenResponseFeature e k i y * f (some i) y
            ∂normalizedIntervalMeasure)) * outerFeature fixed updated k x := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = ∑ k, c ^ 2 * (outerFeature fixed updated k x *
          ∫ y, initialOuterFeatureFromEnvironment e k y * f none y
            ∂normalizedIntervalMeasure +
          ∑ i, outerFeature fixed updated k x *
            ∫ y, initialHiddenResponseFeature e k i y * f (some i) y
              ∂normalizedIntervalMeasure) := by
            apply Finset.sum_congr rfl
            intro k hk
            let A := ∫ y, initialOuterFeatureFromEnvironment e k y * f none y
              ∂normalizedIntervalMeasure
            let B : Fin r → ℝ := fun i ↦
              ∫ y, initialHiddenResponseFeature e k i y * f (some i) y
                ∂normalizedIntervalMeasure
            change c * (c * (A + ∑ i, B i)) * outerFeature fixed updated k x = _
            have hsum : (∑ i, B i) * outerFeature fixed updated k x =
                ∑ i, outerFeature fixed updated k x * B i := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i hi
              ring
            calc
              _ = c ^ 2 * (outerFeature fixed updated k x * A +
                  (∑ i, B i) * outerFeature fixed updated k x) := by ring
              _ = _ := by rw [hsum]
      _ = c ^ 2 * ∑ k, (outerFeature fixed updated k x *
          ∫ y, initialOuterFeatureFromEnvironment e k y * f none y
            ∂normalizedIntervalMeasure +
          ∑ i, outerFeature fixed updated k x *
            ∫ y, initialHiddenResponseFeature e k i y * f (some i) y
              ∂normalizedIntervalMeasure) := by
            rw [← Finset.mul_sum]
  calc
    _ = c ^ 2 * ∑ k, (outerFeature fixed updated k x *
          ∫ y, initialOuterFeatureFromEnvironment e k y * f none y
            ∂normalizedIntervalMeasure +
        ∑ i, outerFeature fixed updated k x *
          ∫ y, initialHiddenResponseFeature e k i y * f (some i) y
            ∂normalizedIntervalMeasure) := hscaleSum
    _ = (n : ℝ)⁻¹ * ∑ k,
          (∫ y, deterministicTubeRenewalThreeBlockRowValue Theta Psi (rows k)
              x y (Sum.inl (0 : Fin 1)) * f none y ∂normalizedIntervalMeasure +
            ∑ i, ∫ y, deterministicTubeRenewalThreeBlockRowValue
              Theta Psi (rows k) x y (Sum.inr (Sum.inr i)) * f (some i) y
              ∂normalizedIntervalMeasure) := by
      rw [hc, ← hrow]

end

end MMNNTrain
