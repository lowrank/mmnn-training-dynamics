import MMNNTrain.Initialization.Fields.Uniform.InitializationHiddenResponseL2Fields
import MMNNTrain.Initialization.Conditioning.OuterWeights.InitializationOuterResponseTaylor
import MMNNTrain.Initialization.Compression.Taylor.InitializationSourceTaylorPolynomial

/-!
Joint smoothness gives the missing measurable dependence of the boundary
Taylor coefficients on a finite initialization environment.
-/

namespace MMNNTrain

open Set

noncomputable section

/-- The `k`-th source derivative, retaining the finite parameter separately. -/
def parametricIteratedDeriv {E : Type*} (F : E → ℝ → ℝ) : ℕ → E → ℝ → ℝ
  | 0 => F
  | k + 1 => fun e x => deriv (parametricIteratedDeriv F k e) x

theorem parametricIteratedDeriv_eq_iteratedDeriv {E : Type*} (F : E → ℝ → ℝ)
    (k : ℕ) (e : E) :
    parametricIteratedDeriv F k e = iteratedDeriv k (F e) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [parametricIteratedDeriv, iteratedDeriv_succ] using congrArg deriv ih

/-- Every parameterized iterated source derivative remains jointly smooth. -/
theorem contDiff_uncurry_parametricIteratedDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ → ℝ) (hF : ContDiff ℝ ⊤ F.uncurry) (k : ℕ) :
    ContDiff ℝ ⊤ (parametricIteratedDeriv F k).uncurry := by
  induction k with
  | zero => simpa [parametricIteratedDeriv] using hF
  | succ k ih =>
    let G : (E × ℝ) → ℝ → ℝ := fun ex y => parametricIteratedDeriv F k ex.1 y
    have hG : ContDiff ℝ ⊤ G.uncurry := by
      change ContDiff ℝ ⊤ fun p : (E × ℝ) × ℝ =>
        parametricIteratedDeriv F k p.1.1 p.2
      exact ih.comp ((contDiff_fst.fst).prodMk contDiff_snd)
    change ContDiff ℝ ⊤ fun ex : E × ℝ =>
      (fderiv ℝ (fun y => parametricIteratedDeriv F k ex.1 y) ex.2) 1
    simpa only [G] using hG.fderiv_apply contDiff_snd contDiff_const (by simp)

/-- A boundary Taylor coefficient of a jointly smooth scalar family is Borel
measurable in its finite parameter. -/
theorem measurable_parametric_iteratedDerivWithin_coefficient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : E → ℝ → ℝ) (hF : ContDiff ℝ ⊤ F.uncurry) (k : ℕ) :
    Measurable (fun e : E => iteratedDerivWithin k (F e) (Icc 0 1) 0) := by
  have hcont := contDiff_uncurry_parametricIteratedDeriv F hF k
  have hslice (e : E) : ContDiffAt ℝ k (F e) 0 := by
    change ContDiffAt ℝ k (F.uncurry ∘ fun x : ℝ => (e, x)) 0
    exact (hF.of_le (by simp)).contDiffAt.comp 0
      ((contDiff_const.prodMk contDiff_id).contDiffAt)
  have heq (e : E) : iteratedDerivWithin k (F e) (Icc 0 1) 0 =
      parametricIteratedDeriv F k e 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) (hslice e)
      (by norm_num), ← parametricIteratedDeriv_eq_iteratedDeriv]
  rw [show (fun e : E => iteratedDerivWithin k (F e) (Icc 0 1) 0) =
      fun e : E => parametricIteratedDeriv F k e 0 by funext e; exact heq e]
  exact (hcont.continuous.comp (continuous_id.prodMk continuous_const)).measurable

/-- The affine source rescaling, retaining a finite parameter. -/
def sourceTaylorParameterMap {E : Type*} (et : E × ℝ) : E × ℝ :=
  (et.1, 2 * et.2 - 1)

theorem contDiff_sourceTaylorParameterMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiff ℝ ⊤ (sourceTaylorParameterMap : E × ℝ → E × ℝ) :=
  contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const)

/-- The source-rescaled initial outer feature is jointly smooth. -/
theorem contDiff_uncurry_sourceTaylorRescaled_initialOuterFeatureFromEnvironment
    {n r : ℕ} (k : Fin n) :
    ContDiff ℝ ⊤ (fun et : NonAmplitudeEnvironment n r × ℝ =>
      sourceTaylorRescaled (initialOuterFeatureFromEnvironment et.1 k) et.2) := by
  change ContDiff ℝ ⊤ ((fun ex : NonAmplitudeEnvironment n r × ℝ =>
    initialOuterFeatureFromEnvironment ex.1 k ex.2) ∘ sourceTaylorParameterMap)
  exact (contDiff_uncurry_initialOuterFeatureFromEnvironment k).comp
    contDiff_sourceTaylorParameterMap

/-- The source-rescaled initial cosine response is jointly smooth. -/
theorem contDiff_uncurry_sourceTaylorRescaled_initialHiddenResponseFeature
    {n r : ℕ} (k : Fin n) (i : Fin r) :
    ContDiff ℝ ⊤ (fun et : NonAmplitudeEnvironment n r × ℝ =>
      sourceTaylorRescaled (initialHiddenResponseFeature et.1 k i) et.2) := by
  change ContDiff ℝ ⊤ ((fun ex : NonAmplitudeEnvironment n r × ℝ =>
    initialHiddenResponseFeature ex.1 k i ex.2) ∘ sourceTaylorParameterMap)
  exact (contDiff_uncurry_initialHiddenResponseFeature k i).comp
    contDiff_sourceTaylorParameterMap

/-- Each boundary Taylor coefficient of an initial outer feature is measurable
in the complementary initialization environment. -/
theorem measurable_initialOuterFeature_sourceTaylor_coefficient
    {n r : ℕ} (k : Fin n) (m : ℕ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      iteratedDerivWithin m
        (sourceTaylorRescaled (initialOuterFeatureFromEnvironment e k)) (Icc 0 1) 0) :=
  measurable_parametric_iteratedDerivWithin_coefficient
    (fun e => sourceTaylorRescaled (initialOuterFeatureFromEnvironment e k))
    (contDiff_uncurry_sourceTaylorRescaled_initialOuterFeatureFromEnvironment k) m

/-- Each boundary Taylor coefficient of an initial cosine response is
measurable in the complementary initialization environment. -/
theorem measurable_initialHiddenResponseFeature_sourceTaylor_coefficient
    {n r : ℕ} (k : Fin n) (i : Fin r) (m : ℕ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      iteratedDerivWithin m
        (sourceTaylorRescaled (initialHiddenResponseFeature e k i)) (Icc 0 1) 0) :=
  measurable_parametric_iteratedDerivWithin_coefficient
    (fun e => sourceTaylorRescaled (initialHiddenResponseFeature e k i))
    (contDiff_uncurry_sourceTaylorRescaled_initialHiddenResponseFeature k i) m

/-- The direct outer-feature source column of the canonical lift is the
environment-first outer feature. -/
theorem initialOuterFeatureFromEnvironment_eq_outerFeature_nonAmplitudeEnvironmentLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) (x : ℝ) :
    initialOuterFeatureFromEnvironment e k x =
      outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k x := by
  rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]

/-- The direct cosine-response source column of the canonical lift is the
environment-first response feature. -/
theorem initialHiddenResponseFeature_eq_outerWeightCosineFeature_nonAmplitudeEnvironmentLift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) (i : Fin r) (x : ℝ) :
    initialHiddenResponseFeature e k i x =
      outerWeightCosineFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k i x := by
  unfold initialHiddenResponseFeature outerWeightCosineFeature
  rw [← initialOuterPhaseFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k x,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift,
    ← initialOuterWeightFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r e) k i,
    nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift]

/-- The boundary Taylor coefficients of the literal canonical-lift outer
source column are measurable. -/
theorem measurable_outerFeature_nonAmplitudeEnvironmentLift_sourceTaylor_coefficient
    {n r : ℕ} (k : Fin n) (m : ℕ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      iteratedDerivWithin m (sourceTaylorRescaled
        (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k)) (Icc 0 1) 0) := by
  let F : NonAmplitudeEnvironment n r → ℝ → ℝ := fun e x =>
    outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k x
  have hF : F = fun e => initialOuterFeatureFromEnvironment e k := by
    funext e x
    exact (initialOuterFeatureFromEnvironment_eq_outerFeature_nonAmplitudeEnvironmentLift
      e k x).symm
  change Measurable (fun e : NonAmplitudeEnvironment n r =>
    iteratedDerivWithin m (sourceTaylorRescaled (F e)) (Icc 0 1) 0)
  rw [hF]
  exact measurable_initialOuterFeature_sourceTaylor_coefficient k m

/-- The boundary Taylor coefficients of the literal canonical-lift cosine
response source column are measurable. -/
theorem measurable_outerWeightCosineFeature_nonAmplitudeEnvironmentLift_sourceTaylor_coefficient
    {n r : ℕ} (k : Fin n) (i : Fin r) (m : ℕ) :
    Measurable (fun e : NonAmplitudeEnvironment n r =>
      iteratedDerivWithin m (sourceTaylorRescaled
        (outerWeightCosineFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k i)) (Icc 0 1) 0) := by
  let F : NonAmplitudeEnvironment n r → ℝ → ℝ := fun e x =>
    outerWeightCosineFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r e)).2 k i x
  have hF : F = fun e => initialHiddenResponseFeature e k i := by
    funext e x
    exact (initialHiddenResponseFeature_eq_outerWeightCosineFeature_nonAmplitudeEnvironmentLift
      e k i x).symm
  change Measurable (fun e : NonAmplitudeEnvironment n r =>
    iteratedDerivWithin m (sourceTaylorRescaled (F e)) (Icc 0 1) 0)
  rw [hF]
  exact measurable_initialHiddenResponseFeature_sourceTaylor_coefficient k i m

end

end MMNNTrain
