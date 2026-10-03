import MMNNTrain.Initialization.Compression.Spectral.InitializationActualCompressionSpectralCutoff
import MMNNTrain.Initialization.Reference.InitializationActualStrictHighProjectedGaussianGlobalTail
import MMNNTrain.Initialization.EntryKick.Output.InitializationPostKickActualResidualStrictSourceSplit

/-!
The actual strict-high source projection is the positive-cutoff range of the
genuine shifted-Legendre compression Gram.  This file records the corresponding
cross-operator bound for an arbitrary output map.  Unlike the direct-Taylor
`H^10` cutoff estimate, this uses exactly the projector in the literal
post-kick strict-high field.
-/

namespace MMNNTrain

open MeasureTheory Set

noncomputable section

local instance {r M : ℕ} : FiniteDimensional ℝ (shiftedLegendreL2HilbertSubspace r M) :=
  finiteDimensional_shiftedLegendreL2HilbertSubspace r M

local instance {r M : ℕ} : CompleteSpace (shiftedLegendreL2HilbertSubspace r M) :=
  FiniteDimensional.complete ℝ (shiftedLegendreL2HilbertSubspace r M)

set_option maxHeartbeats 800000
/-- The output operator restricted to the actual strict-high source space is
controlled by its mixed operator with the adjoint of the actual finite source
compression. -/
theorem opNorm_comp_sourceActualCompressionStrictHighProjection_le
    {n r M : ℕ} (e : NonAmplitudeEnvironment n r) {tau : ℝ}
    (htau : 0 < tau) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : InitialAmplitudeEuclideanSpace n →L[ℝ] F) :
    ‖T.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau))‖ ≤
      tau⁻¹ * ‖T.comp
        (sourceShiftedLegendreL2HilbertEuclideanCompression e M).adjoint‖ := by
  let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
    (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin
  let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
  let P : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n :=
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau)
  let S := sourceShiftedLegendreL2HilbertEuclideanCompression e M
  have hPlinear :
      (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin =
        K.starProjection.toLinearMap := by
    simpa only [K] using
      (sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq (M := M) e tau)
  have hP : P = K.starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun f : Module.End ℝ (InitialAmplitudeEuclideanSpace n) ↦ f x) hPlinear
  have hPadjoint : P.adjoint = P := by
    rw [hP]
    exact LinearMap.IsSymmetric.clm_adjoint_eq K.starProjection_isSymmetric
  have hgram_invariant : ∀ {u : InitialAmplitudeEuclideanSpace n}, u ∈ K →
      sourceShiftedLegendreL2HilbertEuclideanGram e M u ∈ K := by
    intro u hu
    rcases hu with ⟨v, rfl⟩
    rw [sourceHilbertCoordinateGram_apply_eq_shift_add e (tau ^ 2)]
    refine ⟨(sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
      (M := M) e (tau ^ 2)).toEuclideanLin v + (tau ^ 2) • v, ?_⟩
    have hcutoff := congrArg (fun A : Module.End ℝ (InitialAmplitudeEuclideanSpace n) ↦ A v)
      (sourceHilbertCoordinateGramShift_toEuclideanLin_compPositiveCutoff_eq
        (M := M) e (tau ^ 2))
    have hshift :
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramShift
          (M := M) e (tau ^ 2)).toEuclideanLin
            ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
              (M := M) e (tau ^ 2)).toEuclideanLin v) =
          (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
            (M := M) e (tau ^ 2)).toEuclideanLin
              ((sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
                (M := M) e (tau ^ 2)).toEuclideanLin v) := by
      simpa only [LinearMap.comp_apply] using hcutoff
    rw [hshift, map_add, map_smul]
  have hcross (u v : InitialAmplitudeEuclideanSpace n) :
      inner ℝ (S u) (S v) =
        inner ℝ (sourceShiftedLegendreL2HilbertEuclideanGram e M u) v := by
    rw [sourceShiftedLegendreL2HilbertEuclideanGram, LinearMap.comp_apply]
    exact (LinearMap.adjoint_inner_left S.toLinearMap v (S u)).symm
  have horth (x : InitialAmplitudeEuclideanSpace n) : inner ℝ
      (S (K.starProjection x)) (S (x - K.starProjection x)) = 0 := by
    rw [hcross]
    apply Submodule.inner_right_of_mem_orthogonal
      (hgram_invariant (Submodule.starProjection_apply_mem K x))
    exact Submodule.sub_starProjection_mem_orthogonal (K := K) x
  have hsplit (x : InitialAmplitudeEuclideanSpace n) :
      S x = S (K.starProjection x) + S (x - K.starProjection x) := by
    rw [← map_add]
    congr 1
    abel
  have hpyth (x : InitialAmplitudeEuclideanSpace n) :
      ‖S x‖ ^ 2 = ‖S (K.starProjection x)‖ ^ 2 +
        ‖S (x - K.starProjection x)‖ ^ 2 := by
    rw [hsplit]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth x)
  have henergy (x : InitialAmplitudeEuclideanSpace n) :
      ‖S (K.starProjection x)‖ ^ 2 ≤ ‖S x‖ ^ 2 := by
    calc
      ‖S (K.starProjection x)‖ ^ 2 ≤
          ‖S (K.starProjection x)‖ ^ 2 + ‖S (x - K.starProjection x)‖ ^ 2 := by
        exact le_add_of_nonneg_right (sq_nonneg _)
      _ = ‖S x‖ ^ 2 := (hpyth x).symm
  have hcontract (x : InitialAmplitudeEuclideanSpace n) :
      ‖S (P x)‖ ≤ ‖S x‖ := by
    rw [hP]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (henergy x)
  have hhigh (x : InitialAmplitudeEuclideanSpace n) :
      tau * ‖P x‖ ≤ ‖S x‖ := by
    have hlower : tau ^ 2 * ‖P x‖ ^ 2 ≤ ‖S (P x)‖ ^ 2 := by
      change tau ^ 2 *
          ‖(sourceActualCompressionStrictHighProjectionMatrix
            (M := M) e tau).toEuclideanLin x‖ ^ 2 ≤
        ‖sourceShiftedLegendreL2HilbertEuclideanCompression e M
          ((sourceActualCompressionStrictHighProjectionMatrix
            (M := M) e tau).toEuclideanLin x)‖ ^ 2
      exact sq_norm_sourceCompression_strictHighProjection_lower e tau x
    have hsquare : (tau * ‖P x‖) ^ 2 ≤ ‖S x‖ ^ 2 := by
      rw [mul_pow]
      calc
        tau ^ 2 * ‖P x‖ ^ 2 ≤ ‖S (P x)‖ ^ 2 := hlower
        _ ≤ ‖S x‖ ^ 2 := by
          nlinarith [hcontract x, norm_nonneg (S (P x)), norm_nonneg (S x)]
    exact (sq_le_sq₀ (mul_nonneg htau.le (norm_nonneg _)) (norm_nonneg _)).mp hsquare
  have hAdjointBound :
      ‖(T.comp P).adjoint‖ ≤ tau⁻¹ * ‖S.comp T.adjoint‖ := by
    apply ContinuousLinearMap.opNorm_le_bound (T.comp P).adjoint
      (M := tau⁻¹ * ‖S.comp T.adjoint‖)
      (mul_nonneg (inv_nonneg.mpr htau.le) (norm_nonneg (S.comp T.adjoint)))
    intro y
    rw [ContinuousLinearMap.adjoint_comp, hPadjoint]
    calc
      ‖P (T.adjoint y)‖ ≤ ‖S (T.adjoint y)‖ / tau := by
        apply (le_div_iff₀ htau).2
        simpa [mul_comm] using hhigh (T.adjoint y)
      _ = tau⁻¹ * ‖S.comp T.adjoint y‖ := by
        rw [ContinuousLinearMap.comp_apply, div_eq_mul_inv]
        ring
      _ ≤ tau⁻¹ * (‖S.comp T.adjoint‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left ((S.comp T.adjoint).le_opNorm y)
          (inv_nonneg.mpr htau.le)
      _ = (tau⁻¹ * ‖S.comp T.adjoint‖) * ‖y‖ := by ring
  have hcrossNorm : ‖S.comp T.adjoint‖ = ‖T.comp S.adjoint‖ := by
    calc
      ‖S.comp T.adjoint‖ = ‖(T.comp S.adjoint).adjoint‖ := by
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      _ = ‖T.comp S.adjoint‖ := ContinuousLinearMap.adjoint.norm_map _
  calc
    ‖T.comp P‖ = ‖(T.comp P).adjoint‖ :=
      (ContinuousLinearMap.adjoint.norm_map _).symm
    _ ≤ tau⁻¹ * ‖S.comp T.adjoint‖ := hAdjointBound
    _ = tau⁻¹ * ‖T.comp S.adjoint‖ := by rw [hcrossNorm]

/-- A mixed-operator bound on a good event converts the actual
environment-selected strict-high amplitude tail into a tail for the literal
adaptive post-kick output field.  The good event must imply full entry, where
the deterministic compression estimates apply.  The post-kick synthesis map
may depend on the entire initialization sample: no conditional Gaussian
assertion is made about that adaptive map. -/
theorem measure_initializationPostFirstKickOutputStrictHighField_badEvent_le_of_mixedOperator_on_goodEvent
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0)
    (eta tau : ℝ) (htau : 0 < tau)
    (B A W H C radius : ℝ) (hC : 0 ≤ C)
    {goodEvent : Set (InitializationCoordinate n r → ℝ)}
    (hgoodSubset : goodEvent ⊆ fullEntryEvent n r B A W H)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hmixed : ∀ z ∈ goodEvent,
      ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z).comp
        (sourceShiftedLegendreL2HilbertEuclideanCompression
          (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤ C)
    (hradius : (tau⁻¹ * C) * Real.sqrt
      ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2)) < radius) :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | radius < ‖initializationPostFirstKickOutputStrictHighField
        target (M := M) eta tau z‖} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        goodEventᶜ + ENNReal.ofReal delta := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let q : ℝ := (4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
    (Real.log delta⁻¹ + 1 / 2)
  let ampHigh := fun z : InitializationCoordinate n r → ℝ ↦
    (sourceActualCompressionStrictHighProjectionMatrix
      (M := M) (nonAmplitudeEnvironmentTuple n r z) tau).toEuclideanLin
      (initializationStandardizedOutputAmplitudeEuclideanVector n r z)
  have hinv : (1 : ℝ) ≤ delta⁻¹ := (one_le_inv₀ hdelta).2 hdeltaOne
  have hlog : 0 ≤ Real.log delta⁻¹ := Real.log_nonneg hinv
  have hq : 0 < q := by
    dsimp only [q]
    positivity
  have hR2 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq.le
  have htail : μ {z | q ≤ ‖ampHigh z‖ ^ 2} ≤ ENNReal.ofReal delta := by
    simpa only [μ, q, ampHigh] using
      (measure_initializationActualStrictHighAmplitude_norm_sq_ge_of_failureBudget
        (r := r) (M := M) hn tau hdelta)
  have hsubset :
      {z | radius < ‖initializationPostFirstKickOutputStrictHighField
        target (M := M) eta tau z‖} ⊆
        goodEventᶜ ∪ {z | q ≤ ‖ampHigh z‖ ^ 2} := by
    intro z hz
    by_cases hgood : z ∈ goodEvent
    · have hentry : z ∈ fullEntryEvent n r B A W H := hgoodSubset hgood
      right
      by_contra hnotAmplitude
      have hampSq : ‖ampHigh z‖ ^ 2 < q := lt_of_not_ge hnotAmplitude
      have hampNorm : ‖ampHigh z‖ < Real.sqrt q := by
        rw [← hR2] at hampSq
        exact (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hampSq
      let e : NonAmplitudeEnvironment n r := nonAmplitudeEnvironmentTuple n r z
      let xi : InitialAmplitudeEuclideanSpace n :=
        initializationStandardizedOutputAmplitudeEuclideanVector n r z
      let P : InitialAmplitudeEuclideanSpace n →L[ℝ] InitialAmplitudeEuclideanSpace n :=
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau)
      let high : InitialAmplitudeEuclideanSpace n := ampHigh z
      let K : Submodule ℝ (InitialAmplitudeEuclideanSpace n) := LinearMap.range
        (sourceShiftedLegendreHilbertOrthonormalCoordinateGramPositiveCutoff
          (M := M) e (tau ^ 2)).toEuclideanLin
      let _ : CompleteSpace K := FiniteDimensional.complete ℝ K
      have hPlinear :
          (sourceActualCompressionStrictHighProjectionMatrix (M := M) e tau).toEuclideanLin =
            K.starProjection.toLinearMap := by
        simpa only [K] using
          (sourceActualCompressionStrictHighProjectionMatrix_toEuclideanLin_eq
            (M := M) e tau)
      have hP : P = K.starProjection := by
        apply ContinuousLinearMap.ext
        intro x
        exact congrArg (fun f : Module.End ℝ (InitialAmplitudeEuclideanSpace n) ↦ f x)
          hPlinear
      have hhigh_mem : high ∈ K := by
        dsimp only [high, ampHigh]
        rw [hPlinear]
        exact Submodule.starProjection_apply_mem K xi
      have hPfix : P high = high := by
        rw [hP]
        exact K.starProjection_eq_self_iff.mpr hhigh_mem
      let T : InitialAmplitudeEuclideanSpace n →L[ℝ] Lp ℝ 2 normalizedIntervalMeasure :=
        initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z
      let S := sourceShiftedLegendreL2HilbertEuclideanCompression e M
      have hbridge :=
        opNorm_comp_sourceActualCompressionStrictHighProjection_le (M := M) e htau T
      have hmixed' : ‖T.comp S.adjoint‖ ≤ C := by
        simpa only [T, S, e] using hmixed z hgood
      have hoperator : ‖T.comp P‖ ≤ tau⁻¹ * C :=
        hbridge.trans (mul_le_mul_of_nonneg_left hmixed'
          (inv_nonneg.mpr htau.le))
      have hfield : ‖T high‖ ≤ (tau⁻¹ * C) * ‖high‖ := by
        calc
          ‖T high‖ = ‖(T.comp P) high‖ := by
            rw [ContinuousLinearMap.comp_apply, hPfix]
          _ ≤ ‖T.comp P‖ * ‖high‖ := (T.comp P).le_opNorm high
          _ ≤ (tau⁻¹ * C) * ‖high‖ :=
            mul_le_mul_of_nonneg_right hoperator (norm_nonneg _)
      have hcoefficient : 0 ≤ tau⁻¹ * C :=
        mul_nonneg (inv_nonneg.mpr htau.le) hC
      have hfield' : ‖T high‖ ≤ (tau⁻¹ * C) * Real.sqrt q := by
        exact hfield.trans (mul_le_mul_of_nonneg_left hampNorm.le hcoefficient)
      have hfieldRadius : ‖T high‖ ≤ radius := hfield'.trans hradius.le
      have hz' : radius < ‖T high‖ := by
        change radius < ‖T high‖ at hz
        exact hz
      exact (not_lt_of_ge hfieldRadius) hz'
    · exact Or.inl (by simpa only [Set.mem_compl_iff] using hgood)
  calc
    μ {z | radius < ‖initializationPostFirstKickOutputStrictHighField
        target (M := M) eta tau z‖} ≤
        μ (goodEventᶜ ∪ {z | q ≤ ‖ampHigh z‖ ^ 2}) :=
      measure_mono hsubset
    _ ≤ μ goodEventᶜ + μ {z | q ≤ ‖ampHigh z‖ ^ 2} :=
      measure_union_le _ _
    _ ≤ μ goodEventᶜ + ENNReal.ofReal delta :=
      add_le_add le_rfl htail

/-- A mixed-operator bound on full entry is the special case of the
good-event tail transfer with the full-entry event itself as the good set. -/
theorem measure_initializationPostFirstKickOutputStrictHighField_badEvent_le_of_mixedOperator
    {n r M : ℕ} (target : RealTrigPolynomial) (hn : n ≠ 0)
    (eta tau : ℝ) (htau : 0 < tau)
    (B A W H C radius : ℝ) (hC : 0 ≤ C)
    {delta : ℝ} (hdelta : 0 < delta) (hdeltaOne : delta ≤ 1)
    (hmixed : ∀ z ∈ fullEntryEvent n r B A W H,
      ‖(initializationPostFirstKickOutputFeatureEuclideanSynthesis target eta z).comp
        (sourceShiftedLegendreL2HilbertEuclideanCompression
          (nonAmplitudeEnvironmentTuple n r z) M).adjoint‖ ≤ C)
    (hradius : (tau⁻¹ * C) * Real.sqrt
      ((4 * (((r + 1) * (M + 1) : ℕ) : ℝ) / 3) *
        (Real.log delta⁻¹ + 1 / 2)) < radius) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
      {z | radius < ‖initializationPostFirstKickOutputStrictHighField
        target (M := M) eta tau z‖} ≤
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ + ENNReal.ofReal delta := by
  exact
    measure_initializationPostFirstKickOutputStrictHighField_badEvent_le_of_mixedOperator_on_goodEvent
      target hn eta tau htau B A W H C radius hC
      (goodEvent := fullEntryEvent n r B A W H) (by intro z hz; exact hz)
      hdelta hdeltaOne hmixed hradius

end

end MMNNTrain
