import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorHighCompressionError
import MMNNTrain.Model.Target.TargetHighGramCoordinates
import MMNNTrain.Scaffold.LinearAlgebra.TwoByTwoGramLowerBound

/-!
The finite uncut direct-Taylor compression has its own output covariance and
two-coordinate target Gram. This removes the hard spectral selector from the
deterministic covariance transfer; a later analytic tail may therefore target
the finite direct compression itself.
-/

namespace MMNNTrain

open MeasureTheory

noncomputable section

/-- The output covariance of the uncut finite direct-Taylor compression. -/
noncomputable def sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Lp ℝ 2 normalizedIntervalMeasure →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
  (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M).comp
    (ContinuousLinearMap.adjoint
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M))

/-- The output-coordinate direct-Taylor compression is within the source
direct-Taylor error of the actual source map. -/
theorem opNorm_sourceOutput_sub_directTaylorCompression_le_of_error
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) {delta : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ delta) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e -
      sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M‖ ≤ delta := by
  have hdelta_nonneg : 0 ≤ delta := (norm_nonneg _).trans hdelta
  apply ContinuousLinearMap.opNorm_le_bound _ hdelta_nonneg
  intro x
  change ‖(PiLp.proj (𝕜 := ℝ)
      2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none)
      (sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e x) -
      (PiLp.proj (𝕜 := ℝ)
        2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none)
      (sourceInitialAmplitudeDirectTaylorL2HilbertEuclideanCompressionAmbient e M x)‖ ≤
    delta * ‖x‖
  rw [← map_sub]
  have hcoordinate (y : InitialAmplitudeL2HilbertField r) :
      ‖(PiLp.proj (𝕜 := ℝ)
          2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none) y‖ ≤ ‖y‖ :=
    PiLp.norm_apply_le y none
  calc
    ‖(PiLp.proj (𝕜 := ℝ)
        2 (fun _ : Option (Fin r) => Lp ℝ 2 normalizedIntervalMeasure) none)
        (sourceInitialAmplitudeDirectTaylorEuclideanError e M x)‖ ≤
        ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M x‖ :=
      hcoordinate _
    _ ≤ ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ * ‖x‖ :=
      (sourceInitialAmplitudeDirectTaylorEuclideanError e M).le_opNorm x
    _ ≤ delta * ‖x‖ := mul_le_mul_of_nonneg_right hdelta (norm_nonneg _)

/-- The actual output covariance is within `2 delta + delta²` of the
uncut direct-Taylor compression covariance. -/
theorem opNorm_sourceOutputCovariance_sub_directTaylorCompressionCovariance_le_of_error
    {n r : ℕ} (hn : n ≠ 0) (e : NonAmplitudeEnvironment n r) (M : ℕ) {delta : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError e M‖ ≤ delta) :
    ‖sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e -
      sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M‖ ≤
      2 * delta + delta ^ 2 := by
  exact opNorm_comp_adjoint_sub_le_two_mul_add_sq
    (sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap e)
    (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M) delta
    (opNorm_sourceInitialAmplitudeOutputL2HilbertEuclideanContinuousLinearMap_le_one hn e)
    (opNorm_sourceOutput_sub_directTaylorCompression_le_of_error e M hdelta)

namespace RealTrigPolynomial

/-- The finite `2 × 2` target Gram of the uncut direct-Taylor compression. -/
noncomputable def directTaylorCompressionTargetGram (target : RealTrigPolynomial)
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.gram ℝ fun i =>
    ContinuousLinearMap.adjoint
      (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M)
      (target.centeredTargetL2Basis i)

/-- The target Gram quadratic form is the uncut compression covariance form
on the corresponding centered target synthesis. -/
theorem directTaylorCompressionTargetGram_quadratic_eq_covariance
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (a : Fin 2 → ℝ) :
    dotProduct a (Matrix.mulVec (target.directTaylorCompressionTargetGram e M) a) =
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M
          (target.centeredTargetL2Synthesis (a 0) (a 1)))
        (target.centeredTargetL2Synthesis (a 0) (a 1)) := by
  let C := sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompression e M
  let f := target.centeredTargetL2Synthesis (a 0) (a 1)
  have hsum : ∑ i, a i • ContinuousLinearMap.adjoint C
      (target.centeredTargetL2Basis i) = ContinuousLinearMap.adjoint C f := by
    calc
      ∑ i, a i • ContinuousLinearMap.adjoint C (target.centeredTargetL2Basis i) =
          ∑ i, ContinuousLinearMap.adjoint C (a i • target.centeredTargetL2Basis i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
      _ = ContinuousLinearMap.adjoint C
          (∑ i, a i • target.centeredTargetL2Basis i) :=
        (map_sum (ContinuousLinearMap.adjoint C)
          (fun i => a i • target.centeredTargetL2Basis i) Finset.univ).symm
      _ = ContinuousLinearMap.adjoint C f := by
        rw [target.sum_smul_centeredTargetL2Basis]
  calc
    dotProduct a (Matrix.mulVec (target.directTaylorCompressionTargetGram e M) a) =
        inner ℝ (∑ i, a i • ContinuousLinearMap.adjoint C
          (target.centeredTargetL2Basis i))
          (∑ i, a i • ContinuousLinearMap.adjoint C
            (target.centeredTargetL2Basis i)) := by
      rw [directTaylorCompressionTargetGram]
      simpa only [star_trivial] using
        (Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ)
          (fun i => ContinuousLinearMap.adjoint C (target.centeredTargetL2Basis i)) a a)
    _ = inner ℝ (ContinuousLinearMap.adjoint C f) (ContinuousLinearMap.adjoint C f) := by
      rw [hsum]
    _ = inner ℝ (C (ContinuousLinearMap.adjoint C f)) f :=
      ContinuousLinearMap.adjoint_inner_right C (ContinuousLinearMap.adjoint C f) f
    _ = inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M
          (target.centeredTargetL2Synthesis (a 0) (a 1)))
        (target.centeredTargetL2Synthesis (a 0) (a 1)) := by
      rfl

/-- The uncut direct-Taylor target Gram is positive semidefinite. -/
theorem directTaylorCompressionTargetGram_posSemidef
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r) (M : ℕ) :
    (target.directTaylorCompressionTargetGram e M).PosSemidef := by
  rw [directTaylorCompressionTargetGram]
  exact Matrix.posSemidef_gram ℝ _

/-- A weighted lower form for the uncut target Gram gives the corresponding
lower covariance form on the literal target space. -/
theorem directTaylorCompressionCovariance_quadratic_lower_on_target_of_matrix
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) (κ : ℝ)
    (hlower : ∀ a : Fin 2 → ℝ,
      κ * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec (target.directTaylorCompressionTargetGram e M) a))
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    κ * ‖f‖ ^ 2 ≤
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M f)
        f := by
  obtain ⟨a, b, hab⟩ := target.exists_centeredTargetL2Synthesis_eq_of_mem hf
  let c : Fin 2 → ℝ := ![a, b]
  have hmatrix := hlower c
  rw [target.directTaylorCompressionTargetGram_quadratic_eq_covariance e M c] at hmatrix
  change κ * (a ^ 2 + b ^ 2 * target.centeredTargetL2Energy) ≤
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M
          (target.centeredTargetL2Synthesis a b))
        (target.centeredTargetL2Synthesis a b) at hmatrix
  rw [← target.norm_sq_centeredTargetL2Synthesis_eq, hab] at hmatrix
  exact hmatrix

/-- A determinant and trace certificate gives a weighted lower form for the
uncut direct-Taylor target Gram. -/
theorem directTaylorCompressionTargetGram_quadratic_lower_of_det_lower_trace_upper
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) {d T : ℝ}
    (hd : 0 ≤ d) (hdet : d ≤ (target.directTaylorCompressionTargetGram e M).det)
    (htrace : target.directTaylorCompressionTargetGram e M 0 0 +
        target.directTaylorCompressionTargetGram e M 1 1 ≤ T) (hT : 0 < T)
    (a : Fin 2 → ℝ) :
    (d / (T * max 1 target.centeredTargetL2Energy)) *
        (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
      dotProduct a (Matrix.mulVec (target.directTaylorCompressionTargetGram e M) a) := by
  exact Matrix.quadratic_lower_fin_two_weighted_of_posSemidef_det_lower_trace_upper
    (target.directTaylorCompressionTargetGram e M)
    (target.directTaylorCompressionTargetGram_posSemidef e M) hd hdet htrace hT a

/-- The same raw determinant/trace certificate gives coercivity of the
uncut direct-Taylor output covariance on the target space. -/
theorem directTaylorCompressionCovariance_quadratic_lower_on_target_of_det_lower_trace_upper
    (target : RealTrigPolynomial) {n r : ℕ} (e : NonAmplitudeEnvironment n r)
    (M : ℕ) {d T : ℝ}
    (hd : 0 ≤ d) (hdet : d ≤ (target.directTaylorCompressionTargetGram e M).det)
    (htrace : target.directTaylorCompressionTargetGram e M 0 0 +
        target.directTaylorCompressionTargetGram e M 1 1 ≤ T) (hT : 0 < T)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / (T * max 1 target.centeredTargetL2Energy)) * ‖f‖ ^ 2 ≤
      inner ℝ
        (sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M f)
        f := by
  exact target.directTaylorCompressionCovariance_quadratic_lower_on_target_of_matrix e M
    (d / (T * max 1 target.centeredTargetL2Energy))
    (fun a => target.directTaylorCompressionTargetGram_quadratic_lower_of_det_lower_trace_upper
      e M hd hdet htrace hT a) f hf

/-- An uncut direct-Taylor target-Gram lower form transfers to the actual
initialized output covariance with only the direct-Taylor error loss. -/
theorem normalizedOutputFeatureCovariance_lower_of_directTaylorCompressionTargetGram
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta kappa : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hmatrix : ∀ a : Fin 2 → ℝ,
      kappa * (a 0 ^ 2 + a 1 ^ 2 * target.centeredTargetL2Energy) ≤
        dotProduct a (Matrix.mulVec
          (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M) a))
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (kappa - (2 * delta + delta ^ 2)) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  let e := nonAmplitudeEnvironmentTuple n r z
  let raw := sourceInitialAmplitudeOutputL2HilbertEuclideanDirectTaylorCompressionCovariance e M
  let actual := normalizedOutputFeatureCovariance (decodeInitialization z).1
    (decodeInitialization z).2
  have hraw : kappa * ‖f‖ ^ 2 ≤ inner ℝ (raw f) f := by
    dsimp only [raw, e]
    exact target.directTaylorCompressionCovariance_quadratic_lower_on_target_of_matrix
      (nonAmplitudeEnvironmentTuple n r z) M kappa hmatrix f hf
  have hsource : sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance e = actual := by
    dsimp only [e, actual]
    calc
      sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance
          (nonAmplitudeEnvironmentTuple n r z) =
          normalizedOutputFeatureCovariance
            (decodeInitialization (nonAmplitudeEnvironmentLift n r
              (nonAmplitudeEnvironmentTuple n r z))).1
            (decodeInitialization (nonAmplitudeEnvironmentLift n r
              (nonAmplitudeEnvironmentTuple n r z))).2 :=
      sourceInitialAmplitudeOutputL2HilbertEuclideanCovariance_eq_normalizedOutputFeatureCovariance
        hn (nonAmplitudeEnvironmentTuple n r z)
      _ = normalizedOutputFeatureCovariance (decodeInitialization z).1
            (decodeInitialization z).2 :=
        normalizedOutputFeatureCovariance_eq_nonAmplitudeEnvironmentLift z
  have hperturb : ‖raw - actual‖ ≤ 2 * delta + delta ^ 2 := by
    rw [← hsource, norm_sub_rev]
    exact opNorm_sourceOutputCovariance_sub_directTaylorCompressionCovariance_le_of_error
      hn e M hdelta
  have herror :
      inner ℝ (raw f) f - inner ℝ (actual f) f ≤
        (2 * delta + delta ^ 2) * ‖f‖ ^ 2 := by
    calc
      inner ℝ (raw f) f - inner ℝ (actual f) f = inner ℝ ((raw - actual) f) f := by
        rw [sub_apply, inner_sub_left]
      _ ≤ ‖(raw - actual) f‖ * ‖f‖ := real_inner_le_norm _ _
      _ ≤ (‖raw - actual‖ * ‖f‖) * ‖f‖ := by
        gcongr
        exact (raw - actual).le_opNorm f
      _ ≤ (2 * delta + delta ^ 2) * ‖f‖ ^ 2 := by
        calc
          (‖raw - actual‖ * ‖f‖) * ‖f‖ ≤
              ((2 * delta + delta ^ 2) * ‖f‖) * ‖f‖ := by
            gcongr
          _ = (2 * delta + delta ^ 2) * ‖f‖ ^ 2 := by ring
  calc
    (kappa - (2 * delta + delta ^ 2)) * ‖f‖ ^ 2 =
        kappa * ‖f‖ ^ 2 - (2 * delta + delta ^ 2) * ‖f‖ ^ 2 := by ring
    _ ≤ inner ℝ (raw f) f - (2 * delta + delta ^ 2) * ‖f‖ ^ 2 :=
      sub_le_sub_right hraw _
    _ ≤ inner ℝ (actual f) f := by linarith

/-- A raw direct-Taylor determinant and trace certificate gives the actual
initialized covariance lower bound without any spectral-cutoff premise. -/
theorem normalizedOutputFeatureCovariance_lower_of_directTaylorCompression_det
    (target : RealTrigPolynomial) {n r : ℕ} (hn : n ≠ 0)
    (z : InitializationCoordinate n r → ℝ) (M : ℕ) {delta d T : ℝ}
    (hdelta : ‖sourceInitialAmplitudeDirectTaylorEuclideanError
      (nonAmplitudeEnvironmentTuple n r z) M‖ ≤ delta)
    (hd : 0 ≤ d) (hdet : d ≤
      (target.directTaylorCompressionTargetGram (nonAmplitudeEnvironmentTuple n r z) M).det)
    (htrace : target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M 0 0 +
      target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r z) M 1 1 ≤ T) (hT : 0 < T)
    (f : Lp ℝ 2 normalizedIntervalMeasure) (hf : f ∈ target.targetL2Subspace) :
    (d / (T * max 1 target.centeredTargetL2Energy) - (2 * delta + delta ^ 2)) * ‖f‖ ^ 2 ≤
      inner ℝ (normalizedOutputFeatureCovariance (decodeInitialization z).1
        (decodeInitialization z).2 f) f := by
  apply target.normalizedOutputFeatureCovariance_lower_of_directTaylorCompressionTargetGram
    hn z M hdelta
  intro a
  exact target.directTaylorCompressionTargetGram_quadratic_lower_of_det_lower_trace_upper
    (nonAmplitudeEnvironmentTuple n r z) M hd hdet htrace hT a
  exact hf

end RealTrigPolynomial

end

end MMNNTrain
