import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionSpectralCutoff

/-!
The continuous-cutoff nesting needed to expose the strict-high source amplitude
from a lower cutoff.  The proof uses a continuous scalar ramp in the existing
functional calculus, so it does not select an eigenbasis or assume a spectral
gap.
-/

namespace MMNNTrain

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The continuous ramp which is zero below `a`, one above `b`, and factors
through the lower hinge when `a < b`. -/
def sourceActualCompressionCutoffRamp (a b x : ℝ) : ℝ :=
  (x - a)⁺ / max (x - a) (b - a)

/-- The bounded continuous multiplier which factors the cutoff ramp through
the lower hinge. -/
def sourceActualCompressionCutoffMultiplier (a b x : ℝ) : ℝ :=
  1 / max (x - a) (b - a)

theorem continuous_sourceActualCompressionCutoffRamp {a b : ℝ} (hab : a < b) :
    Continuous (sourceActualCompressionCutoffRamp a b) := by
  apply (continuous_posPart.comp (continuous_id.sub continuous_const)).div
    ((continuous_id.sub continuous_const).max continuous_const)
  intro x
  exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hab) (le_max_right _ _))

theorem continuous_sourceActualCompressionCutoffMultiplier {a b : ℝ} (hab : a < b) :
    Continuous (sourceActualCompressionCutoffMultiplier a b) := by
  apply continuous_const.div ((continuous_id.sub continuous_const).max continuous_const)
  intro x
  exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hab) (le_max_right _ _))

theorem sourceActualCompressionCutoffRamp_mul_hinge_right {a b : ℝ} (hab : a < b) (x : ℝ) :
    sourceActualCompressionCutoffRamp a b x * (x - b)⁺ = (x - b)⁺ := by
  by_cases hxb : x ≤ b
  · rw [posPart_eq_zero.mpr (sub_nonpos.mpr hxb)]
    ring
  · have hbx : b < x := lt_of_not_ge hxb
    have hax : a < x := hab.trans hbx
    have hxma : 0 < x - a := sub_pos.mpr hax
    have hmax : max (x - a) (b - a) = x - a := by
      apply max_eq_left
      linarith
    rw [sourceActualCompressionCutoffRamp, posPart_eq_self.mpr hxma.le, hmax,
      div_self (ne_of_gt hxma), one_mul]

theorem sourceActualCompressionCutoffRamp_eq_hinge_mul_multiplier (a b x : ℝ) :
    sourceActualCompressionCutoffRamp a b x =
      (x - a)⁺ * sourceActualCompressionCutoffMultiplier a b x := by
  simp only [sourceActualCompressionCutoffRamp, sourceActualCompressionCutoffMultiplier,
    div_eq_mul_inv]
  ring

/-- The positive cutoff is the scalar hinge of the original coordinate Gram.
This re-expression supplies the common functional-calculus base for two
different thresholds. -/
theorem sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_eq_cfc_hinge
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) (a : ℝ) :
    sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a =
      cfc (fun x : ℝ ↦ (x - a)⁺)
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e) := by
  rw [sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_eq_posPart,
    CFC.posPart_def, cfcₙ_eq_cfc]
  let H := sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e
  have hself : IsSelfAdjoint H :=
    sourceShiftedLegendreHilbertOrthonormalCoordinateGram_posSemidef (M := M) e |>.isHermitian
  have hshift : cfc (fun x : ℝ ↦ x - a) H = H - a • 1 := by
    calc
      cfc (fun x : ℝ ↦ x - a) H =
          cfc (fun x : ℝ ↦ x) H - cfc (fun _ : ℝ ↦ a) H := by
        convert cfc_sub (fun x : ℝ ↦ x) (fun _ ↦ a) H continuous_id.continuousOn
          continuous_const.continuousOn using 1
      _ = H - a • 1 := by
        rw [cfc_id' ℝ H (ha := hself), cfc_const a H (ha := hself),
          Algebra.algebraMap_eq_smul_one]
  change cfc (fun x : ℝ ↦ x⁺) (H - a • 1) = cfc (fun x : ℝ ↦ (x - a)⁺) H
  rw [← hshift,
    ← cfc_comp' (fun x : ℝ ↦ x⁺) (fun x : ℝ ↦ x - a) H (ha := hself)]

/-- Raising a strict continuous cutoff can only shrink its range.  The proof
factors the higher hinge through a lower hinge by a continuous ramp. -/
theorem range_sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_le_of_lt
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {a b : ℝ} (hab : a < b) :
    LinearMap.range
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
          (M := M) e b).toEuclideanLin ≤
      LinearMap.range
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
          (M := M) e a).toEuclideanLin := by
  let H := sourceShiftedLegendreHilbertOrthonormalCoordinateGram (M := M) e
  have hself : IsSelfAdjoint H :=
    sourceShiftedLegendreHilbertOrthonormalCoordinateGram_posSemidef (M := M) e |>.isHermitian
  have hhinge_a : Continuous (fun x : ℝ ↦ (x - a)⁺) :=
    continuous_posPart.comp (continuous_id.sub continuous_const)
  have hhinge_b : Continuous (fun x : ℝ ↦ (x - b)⁺) :=
    continuous_posPart.comp (continuous_id.sub continuous_const)
  have hramp := continuous_sourceActualCompressionCutoffRamp hab
  have hmult := continuous_sourceActualCompressionCutoffMultiplier hab
  have hcut_a :=
    sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_eq_cfc_hinge
      (M := M) e a
  have hcut_b :=
    sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_eq_cfc_hinge
      (M := M) e b
  have hramp_factor : cfc (sourceActualCompressionCutoffRamp a b) H =
      sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a *
        cfc (sourceActualCompressionCutoffMultiplier a b) H := by
    calc
      cfc (sourceActualCompressionCutoffRamp a b) H =
          cfc (fun x : ℝ ↦
            (x - a)⁺ * sourceActualCompressionCutoffMultiplier a b x) H :=
        cfc_congr fun x _ ↦
          sourceActualCompressionCutoffRamp_eq_hinge_mul_multiplier a b x
      _ = cfc (fun x : ℝ ↦ (x - a)⁺) H *
          cfc (sourceActualCompressionCutoffMultiplier a b) H :=
        cfc_mul (fun x : ℝ ↦ (x - a)⁺) (sourceActualCompressionCutoffMultiplier a b) H
          hhinge_a.continuousOn hmult.continuousOn
      _ = sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a *
          cfc (sourceActualCompressionCutoffMultiplier a b) H := by
        rw [← hcut_a]
  have hhigh_factor :
      sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b =
        cfc (sourceActualCompressionCutoffRamp a b) H *
          sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b := by
    calc
      sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b =
          cfc (fun x : ℝ ↦ (x - b)⁺) H := hcut_b
      _ = cfc (fun x : ℝ ↦ sourceActualCompressionCutoffRamp a b x * (x - b)⁺) H :=
        cfc_congr fun x _ ↦
          (sourceActualCompressionCutoffRamp_mul_hinge_right hab x).symm
      _ = cfc (sourceActualCompressionCutoffRamp a b) H *
          cfc (fun x : ℝ ↦ (x - b)⁺) H :=
        cfc_mul (sourceActualCompressionCutoffRamp a b) (fun x : ℝ ↦ (x - b)⁺) H
          hramp.continuousOn hhinge_b.continuousOn
      _ = cfc (sourceActualCompressionCutoffRamp a b) H *
          sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b := by
        rw [← hcut_b]
  have hfactor :
      sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b =
        sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a *
          (cfc (sourceActualCompressionCutoffMultiplier a b) H *
            sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b) := by
    calc
      sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b =
          cfc (sourceActualCompressionCutoffRamp a b) H *
            sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b :=
        hhigh_factor
      _ = (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a *
          cfc (sourceActualCompressionCutoffMultiplier a b) H) *
            sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b := by
        rw [hramp_factor]
      _ = sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a *
          (cfc (sourceActualCompressionCutoffMultiplier a b) H *
            sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b) :=
        mul_assoc _ _ _
  rintro x ⟨y, rfl⟩
  refine ⟨(cfc (sourceActualCompressionCutoffMultiplier a b) H).toEuclideanLin
    ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e b).toEuclideanLin y), ?_⟩
  have happly := congrArg (fun K : Matrix (Fin n) (Fin n) ℝ ↦ K.toEuclideanLin y) hfactor
  change ((Matrix.toLpLin 2 2
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e a)) ∘ₗ
      ((Matrix.toLpLin 2 2 (cfc (sourceActualCompressionCutoffMultiplier a b) H)) ∘ₗ
        (Matrix.toLpLin 2 2
          (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b)))) y =
    Matrix.toLpLin 2 2
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff (M := M) e b) y
  rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same]
  exact happly.symm

/-- The weak form of continuous-cutoff range nesting, including equal
thresholds. -/
theorem range_sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {a b : ℝ} (hab : a ≤ b) :
    LinearMap.range
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
          (M := M) e b).toEuclideanLin ≤
      LinearMap.range
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
          (M := M) e a).toEuclideanLin := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact range_sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_le_of_lt
      (M := M) e hlt
  · exact le_rfl

/-- A strict-high projection is unchanged after projecting first onto any
lower continuous cutoff range. -/
theorem sourceActualCompressionStrictHighProjection_comp_lowerCutoffProjection_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {a tau : ℝ} (h : a ≤ tau ^ 2) :
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin ∘ₗ
      (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) e a).toEuclideanLin =
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin
  let L : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e a).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ _
  let _ : CompleteSpace L := FiniteDimensional.complete ℝ _
  have hKL : K ≤ L := by
    exact range_sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff_le
      (M := M) e h
  rw [sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq,
    sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjection_toEuclideanLin_eq]
  exact congrArg ContinuousLinearMap.toLinearMap
    (Submodule.starProjection_comp_starProjection_of_le hKL)

/-- Pointwise form of cutoff nesting: the high amplitude is a deterministic
function of the lower-cutoff amplitude whenever the lower threshold is
strictly smaller. -/
theorem sourceActualCompressionStrictHighProjection_apply_lowerCutoffProjection_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {a tau : ℝ} (h : a ≤ tau ^ 2)
    (x : InitialAmplitudeEuclideanSpace n) :
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin
      ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) e a).toEuclideanLin x) =
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x := by
  exact LinearMap.congr_fun
    (sourceActualCompressionStrictHighProjection_comp_lowerCutoffProjection_eq (M := M) e h) x

/-- The threshold-parameter form of nesting.  For nonnegative parameters,
`sigma ≤ tau` gives `sigma² ≤ tau²`, so the high component is determined by
the cutoff amplitude at `sigma²`. -/
theorem sourceActualCompressionStrictHighProjection_apply_sigmaCutoff_eq
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {sigma tau : ℝ}
    (hsigma : 0 ≤ sigma) (hsigma_tau : sigma ≤ tau) (x : InitialAmplitudeEuclideanSpace n) :
    (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin
      ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) e (sigma ^ 2)).toEuclideanLin x) =
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x := by
  apply sourceActualCompressionStrictHighProjection_apply_lowerCutoffProjection_eq (M := M) e
  nlinarith

/-- The algebraic cutoff band is the strict-high complement of the lower
cutoff amplitude.  This is the form that makes its source norm contractive. -/
theorem sourceActualCompressionCutoffBand_apply_eq_strictHighComplement_lowerCutoff
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {a tau : ℝ} (h : a ≤ tau ^ 2)
    (x : InitialAmplitudeEuclideanSpace n) :
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) e a).toEuclideanLin x -
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x =
      (sourceActualCompressionStrictHighComplementMatrix (M := M) e tau).toEuclideanLin
        ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) e a).toEuclideanLin x) := by
  rw [sourceActualCompressionStrictHighComplementMatrix, map_sub, Matrix.toLpLin_one,
    LinearMap.sub_apply, LinearMap.id_apply,
    sourceActualCompressionStrictHighProjection_apply_lowerCutoffProjection_eq (M := M) e h]

/-- The finite shifted-Legendre compression of the cutoff band costs at most
the strict threshold times the exposed lower-cutoff amplitude. -/
theorem norm_sourceCompression_cutoffBand_apply_le_tau_mul_lowerCutoff
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {a tau : ℝ} (htau : 0 ≤ tau)
    (h : a ≤ tau ^ 2) (x : InitialAmplitudeEuclideanSpace n) :
    ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
        ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
          (M := M) e a).toEuclideanLin x -
          (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x)‖ ≤
      tau * ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) e a).toEuclideanLin x‖ := by
  rw [sourceActualCompressionCutoffBand_apply_eq_strictHighComplement_lowerCutoff (M := M) e h]
  exact norm_sourceCompression_strictHighComplement_apply_le e tau htau _

/-- The lower-cutoff band costs no more source norm than the lower-cutoff
amplitude itself. -/
theorem norm_sourceActualCompressionCutoffBand_apply_le_lowerCutoff
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {a tau : ℝ} (h : a ≤ tau ^ 2)
    (x : InitialAmplitudeEuclideanSpace n) :
    ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
      (M := M) e a).toEuclideanLin x -
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin x‖ ≤
      ‖(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoffProjectionMatrix
        (M := M) e a).toEuclideanLin x‖ := by
  rw [sourceActualCompressionCutoffBand_apply_eq_strictHighComplement_lowerCutoff (M := M) e h]
  exact norm_sourceActualCompressionStrictHighComplement_apply_le e tau _

end

end MMNNTrain
