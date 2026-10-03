import MMNNTrain.Initialization.SourceOutput.InitializationSourceCoordinateGramRidge
import MMNNTrain.Initialization.Covariance.InitializationTrigonometricFiveGramRawWitness
import MMNNTrain.Model.Analysis.ParametricL2Icc
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
Measurability of the actual normalized source Hilbert field on Euclidean
coordinate vectors.  The proof uses the compact-source `L²` lift for each
output/hidden-response component and then reassembles the finite Hilbert
direct sum.  No measurable spectral choice is involved.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

private instance : IsFiniteMeasure normalizedIntervalMeasure := ⟨by
  rw [normalizedIntervalMeasure_univ]
  norm_num⟩

private instance : MeasurableSpace (Lp ℝ 2 normalizedIntervalMeasure) :=
  borel (Lp ℝ 2 normalizedIntervalMeasure)

private instance : BorelSpace (Lp ℝ 2 normalizedIntervalMeasure) := ⟨rfl⟩

private theorem continuous_sourceIccEmbedding {n r : ℕ} :
    Continuous (fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
      (ex.1, (ex.2 : ℝ))) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

set_option maxHeartbeats 1000000 in
theorem continuous_sourceInitialAmplitudeCoordinateFunction_on_sourceIcc
    {n r : ℕ} (q : Option (Fin r)) (k : Fin n) :
    Continuous (fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
      sourceInitialAmplitudeCoordinateFunction ex.1 q k ex.2) := by
  cases q with
  | none =>
      change Continuous (fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        (Real.sqrt (n : ℝ))⁻¹ * initialOuterFeatureFromEnvironment ex.1 k ex.2)
      have hfeature : Continuous (fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
          initialOuterFeatureFromEnvironment ex.1 k ex.2) := by
        change Continuous ((fun ez : NonAmplitudeEnvironment n r × ℝ ↦
          initialOuterFeatureFromEnvironment ez.1 k ez.2) ∘
          fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦ (ex.1, (ex.2 : ℝ)))
        exact (continuous_uncurry_initialOuterFeatureFromEnvironment (n := n) (r := r) k).comp
          (continuous_sourceIccEmbedding (n := n) (r := r))
      exact continuous_const.mul hfeature
  | some i =>
      change Continuous (fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        (Real.sqrt (n : ℝ))⁻¹ * initialHiddenResponseFeature ex.1 k i ex.2)
      have hfeature : Continuous (fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
          initialHiddenResponseFeature ex.1 k i ex.2) := by
        change Continuous ((fun ez : NonAmplitudeEnvironment n r × ℝ ↦
          initialHiddenResponseFeature ez.1 k i ez.2) ∘
          fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦ (ex.1, (ex.2 : ℝ)))
        exact (continuous_uncurry_initialHiddenResponseFeature (n := n) (r := r) k i).comp
          (continuous_sourceIccEmbedding (n := n) (r := r))
      exact continuous_const.mul hfeature

private theorem sourceInitialAmplitudeCoordinateGramColumn_apply_eq_parametricL2Icc
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (q : Option (Fin r)) (k : Fin n) :
    sourceInitialAmplitudeCoordinateGramColumn e k q =
      parametricL2Icc
        (fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
          sourceInitialAmplitudeCoordinateFunction ex.1 q k ex.2)
        (continuous_sourceInitialAmplitudeCoordinateFunction_on_sourceIcc q k) e := by
  rw [Lp.ext_iff]
  filter_upwards [sourceInitialAmplitudeCoordinateGramColumn_coeFn_ae e k q,
    parametricL2Icc_coeFn_ae_eq_of_eq_on_sourceIcc
      (fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        sourceInitialAmplitudeCoordinateFunction ex.1 q k ex.2)
      (continuous_sourceInitialAmplitudeCoordinateFunction_on_sourceIcc q k)
      (fun e x ↦ sourceInitialAmplitudeCoordinateFunction e q k x)
      (by
        intro p x hx
        rfl) e] with x hcolumn hlift
  rw [hcolumn, hlift]

private theorem sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basisFun_eq_lift
    {n r : ℕ} (e : NonAmplitudeEnvironment n r) (k : Fin n) :
    sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (EuclideanSpace.basisFun (Fin n) ℝ k) =
      WithLp.toLp 2 (fun q ↦
        parametricL2Icc
          (fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
            sourceInitialAmplitudeCoordinateFunction ex.1 q k ex.2)
          (continuous_sourceInitialAmplitudeCoordinateFunction_on_sourceIcc q k) e) := by
  apply PiLp.ext
  intro q
  change sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
      (EuclideanSpace.basisFun (Fin n) ℝ k) q =
    parametricL2Icc
      (fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
        sourceInitialAmplitudeCoordinateFunction ex.1 q k ex.2)
      (continuous_sourceInitialAmplitudeCoordinateFunction_on_sourceIcc q k) e
  have hcoordinate : (EuclideanSpace.equiv (Fin n) ℝ)
      (EuclideanSpace.basisFun (Fin n) ℝ k) = Pi.single k 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_apply, hcoordinate,
    ← sourceInitialAmplitudeCoordinateGramColumn_eq_source_apply]
  exact sourceInitialAmplitudeCoordinateGramColumn_apply_eq_parametricL2Icc e q k

/-- The actual source Hilbert field on every Euclidean coordinate vector is
measurable in the non-amplitude environment. -/
theorem measurable_sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basisFun
    {n r : ℕ} (k : Fin n) :
    Measurable (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
  have heq : (fun e : NonAmplitudeEnvironment n r ↦
      sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap e
        (EuclideanSpace.basisFun (Fin n) ℝ k)) =
      fun e ↦ WithLp.toLp 2 (fun q ↦
        parametricL2Icc
          (fun ex : NonAmplitudeEnvironment n r × Set.Icc (-1 : ℝ) 1 ↦
            sourceInitialAmplitudeCoordinateFunction ex.1 q k ex.2)
          (continuous_sourceInitialAmplitudeCoordinateFunction_on_sourceIcc q k) e) := by
    funext e
    exact sourceInitialAmplitudeL2HilbertEuclideanContinuousLinearMap_basisFun_eq_lift e k
  rw [heq]
  exact (WithLp.measurable_toLp 2
    (Option (Fin r) → Lp ℝ 2 normalizedIntervalMeasure)).comp
    (measurable_pi_lambda _ fun q ↦
      measurable_parametricL2Icc _
        (continuous_sourceInitialAmplitudeCoordinateFunction_on_sourceIcc q k))

end

end MMNNTrain
