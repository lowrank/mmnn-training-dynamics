import MMNNTrain.Initialization.Compression.Taylor.InitializationDirectTaylorTargetGramMeasurability
import MMNNTrain.Initialization.Covariance.InitializationOuterFeatureMatrixFiberFiveCoefficient

/-!
Row-local direct-Taylor correlations on the common outer-feature environment.

The literal raw direct-Taylor target Gram is a sum of products of these
correlations.  This file isolates its conditional row independence but does
not claim a bound for the unbounded Taylor correlations or a concentration
estimate.
-/

namespace MMNNTrain

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RealTrigPolynomial

/-- The unnormalized direct-Taylor correlation of one complete outer row on a
fixed common environment fiber. -/
def outerFeatureMatrixFiberDirectTaylorCorrelation {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i : Fin 2) (k : Fin n)
    (p : ℝ × (Fin r → ℝ)) : ℝ :=
  sourceTaylorCorrelation
    (outerFeature
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))))).1
      (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e (outerFeatureMatrixConstantRows p))))).2 k)
    M (target.centeredTargetL2Basis i)

/-- On a fixed common environment fiber, a direct-Taylor correlation in row
`k` depends only on that row's complete phase/weight pair. -/
theorem sourceTaylorCorrelation_outerFeatureMatrixReassembly_eq_rowCoefficient
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (i : Fin 2) (k : Fin n) :
    sourceTaylorCorrelation
      (outerFeature (decodeInitialization (outerFeatureMatrixReassembly n r e rows)).1
        (decodeInitialization (outerFeatureMatrixReassembly n r e rows)).2 k)
      M (target.centeredTargetL2Basis i) =
      target.outerFeatureMatrixFiberDirectTaylorCorrelation e M i k (rows k) := by
  unfold outerFeatureMatrixFiberDirectTaylorCorrelation
  have hcanonical :
      (fun x ↦ outerFeature
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e
              (outerFeatureMatrixConstantRows (rows k)))))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r
            (outerFeatureMatrixReassembly n r e
              (outerFeatureMatrixConstantRows (rows k)))))).2 k x) =
      fun x ↦ outerFeature
        (decodeInitialization (outerFeatureMatrixReassembly n r e
          (outerFeatureMatrixConstantRows (rows k)))).1
        (decodeInitialization (outerFeatureMatrixReassembly n r e
          (outerFeatureMatrixConstantRows (rows k)))).2 k x := by
    funext x
    rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
      (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r
          (outerFeatureMatrixReassembly n r e
            (outerFeatureMatrixConstantRows (rows k))))) k x,
      nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift,
      initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
  apply congrArg (fun f : ℝ → ℝ ↦
    sourceTaylorCorrelation f M (target.centeredTargetL2Basis i))
  funext x
  calc
    outerFeature (decodeInitialization (outerFeatureMatrixReassembly n r e rows)).1
        (decodeInitialization (outerFeatureMatrixReassembly n r e rows)).2 k x =
        outerFeature (decodeInitialization (outerFeatureMatrixReassembly n r e
          (outerFeatureMatrixConstantRows (rows k)))).1
          (decodeInitialization (outerFeatureMatrixReassembly n r e
            (outerFeatureMatrixConstantRows (rows k)))).2 k x :=
      outerFeature_outerFeatureMatrixReassembly_eq_of_eq_at e rows
        (outerFeatureMatrixConstantRows (rows k)) k x
        (by simp [outerFeatureMatrixConstantRows])
    _ = _ := (congrFun hcanonical x).symm

/-- The literal initialized direct-Taylor correlation is the row-local
correlation at its common environment and complete outer row. -/
theorem sourceTaylorCorrelation_eq_outerFeatureMatrixFiber_rowCoefficient
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ)
    (z : InitializationCoordinate n r → ℝ) (i : Fin 2) (k : Fin n) :
    sourceTaylorCorrelation
      (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 k)
      M (target.centeredTargetL2Basis i) =
      target.outerFeatureMatrixFiberDirectTaylorCorrelation
        (outerFeatureMatrixEnvironmentTuple n r z) M i k
        (initializationOuterFeatureMatrix n r z k) := by
  have hfeature :
      (fun x ↦ outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r
        (nonAmplitudeEnvironmentTuple n r z))).1
        (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).2 k x) =
      fun x ↦ outerFeature
        (decodeInitialization (outerFeatureMatrixReassembly n r
          (outerFeatureMatrixEnvironmentTuple n r z)
          (initializationOuterFeatureMatrix n r z))).1
        (decodeInitialization (outerFeatureMatrixReassembly n r
          (outerFeatureMatrixEnvironmentTuple n r z)
          (initializationOuterFeatureMatrix n r z))).2 k x := by
    funext x
    calc
      outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r z))).2 k x =
          outerFeature (decodeInitialization z).1 (decodeInitialization z).2 k x := by
        rw [← initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple
          (nonAmplitudeEnvironmentLift n r (nonAmplitudeEnvironmentTuple n r z)) k x,
          nonAmplitudeEnvironmentTuple_nonAmplitudeEnvironmentLift,
          initialOuterFeatureFromEnvironment_nonAmplitudeEnvironmentTuple]
      _ = outerFeature
          (decodeInitialization (outerFeatureMatrixReassembly n r
            (outerFeatureMatrixEnvironmentTuple n r z)
            (initializationOuterFeatureMatrix n r z))).1
          (decodeInitialization (outerFeatureMatrixReassembly n r
            (outerFeatureMatrixEnvironmentTuple n r z)
            (initializationOuterFeatureMatrix n r z))).2 k x := by
        rw [outerFeatureMatrixReassembly_environment_rows_eq z]
  calc
    sourceTaylorCorrelation
        (outerFeature (decodeInitialization (nonAmplitudeEnvironmentLift n r
          (nonAmplitudeEnvironmentTuple n r z))).1
          (decodeInitialization (nonAmplitudeEnvironmentLift n r
            (nonAmplitudeEnvironmentTuple n r z))).2 k)
        M (target.centeredTargetL2Basis i) =
        sourceTaylorCorrelation
          (outerFeature
            (decodeInitialization (outerFeatureMatrixReassembly n r
              (outerFeatureMatrixEnvironmentTuple n r z)
              (initializationOuterFeatureMatrix n r z))).1
            (decodeInitialization (outerFeatureMatrixReassembly n r
              (outerFeatureMatrixEnvironmentTuple n r z)
              (initializationOuterFeatureMatrix n r z))).2 k)
          M (target.centeredTargetL2Basis i) := by
      exact congrArg (fun f : ℝ → ℝ ↦
        sourceTaylorCorrelation f M (target.centeredTargetL2Basis i)) hfeature
    _ = _ := sourceTaylorCorrelation_outerFeatureMatrixReassembly_eq_rowCoefficient
      (outerFeatureMatrixEnvironmentTuple n r z) target M
      (initializationOuterFeatureMatrix n r z) i k

/-- On every common-environment fiber, a literal raw target-Gram entry is the
finite sum of products of complete-row direct-Taylor correlations. -/
theorem directTaylorCompressionTargetGram_outerFeatureMatrixReassembly_entry_eq_sum
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (rows : Fin n → ℝ × (Fin r → ℝ))
    (i j : Fin 2) :
    target.directTaylorCompressionTargetGram
        (nonAmplitudeEnvironmentTuple n r (outerFeatureMatrixReassembly n r e rows)) M i j =
      ∑ k, ((Real.sqrt (n : ℝ))⁻¹ *
          target.outerFeatureMatrixFiberDirectTaylorCorrelation e M i k (rows k)) *
        ((Real.sqrt (n : ℝ))⁻¹ *
          target.outerFeatureMatrixFiberDirectTaylorCorrelation e M j k (rows k)) := by
  rw [directTaylorCompressionTargetGram_entry_eq_sum]
  simp_rw [sourceTaylorCorrelation_eq_outerFeatureMatrixFiber_rowCoefficient target M
    (outerFeatureMatrixReassembly n r e rows)]
  rw [outerFeatureMatrixEnvironmentTuple_outerFeatureMatrixReassembly,
    initializationOuterFeatureMatrix_outerFeatureMatrixReassembly]

/-- The direct-Taylor row correlation is measurable in its complete outer row
on every fixed common environment fiber. -/
theorem measurable_outerFeatureMatrixFiberDirectTaylorCorrelation
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i : Fin 2) (k : Fin n) :
    Measurable (target.outerFeatureMatrixFiberDirectTaylorCorrelation e M i k) := by
  apply (measurable_sourceTaylorCorrelation_outerFeature_nonAmplitudeEnvironmentLift k M
    (target.centeredTargetL2Basis i)).comp
  refine measurable_pi_lambda _ fun c ↦ ?_
  exact (measurable_pi_apply (c : InitializationCoordinate n r)).comp
    ((measurable_outerFeatureMatrixReassembly n r).comp
      (measurable_const.prodMk (measurable_pi_lambda _ fun _ ↦ measurable_id)))

/-- The direct-Taylor row correlation is jointly measurable in the common
environment and its complete phase/weight row. -/
theorem measurable_uncurry_outerFeatureMatrixFiberDirectTaylorCorrelation
    {n r : ℕ} (target : RealTrigPolynomial) (M : ℕ) (i : Fin 2) (k : Fin n) :
    Measurable
      (fun p : ((Finset.univ \ initializationOuterFeatureCoordinates n r :
        Finset (InitializationCoordinate n r)) → ℝ) × (ℝ × (Fin r → ℝ)) ↦
        target.outerFeatureMatrixFiberDirectTaylorCorrelation p.1 M i k p.2) := by
  apply (measurable_sourceTaylorCorrelation_outerFeature_nonAmplitudeEnvironmentLift k M
    (target.centeredTargetL2Basis i)).comp
  refine measurable_pi_lambda _ fun c ↦ ?_
  exact (measurable_pi_apply (c : InitializationCoordinate n r)).comp
    ((measurable_outerFeatureMatrixReassembly n r).comp
      (measurable_fst.prodMk (measurable_pi_lambda _ fun _ ↦ measurable_snd)))

/-- On a fixed common environment fiber, the direct-Taylor correlations of
all complete outer rows are jointly independent under their literal product law. -/
theorem iIndepFun_outerFeatureMatrixFiberDirectTaylorCorrelation
    {n r : ℕ}
    (e : (Finset.univ \ initializationOuterFeatureCoordinates n r :
      Finset (InitializationCoordinate n r)) → ℝ)
    (target : RealTrigPolynomial) (M : ℕ) (i : Fin 2) :
    iIndepFun
      (fun k rows ↦ target.outerFeatureMatrixFiberDirectTaylorCorrelation e M i k (rows k))
      (Measure.pi fun k ↦ (initializationProbabilitySpace n r :
        Measure (InitializationCoordinate n r → ℝ)).map
          (initializationOuterFeatureRowPair n r k)) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure
      ((initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ)).map
        (initializationOuterFeatureRowPair n r k)) := fun k ↦
    Measure.isProbabilityMeasure_map
      ((measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)).aemeasurable
  exact iIndepFun_pi
    (X := fun k p ↦ target.outerFeatureMatrixFiberDirectTaylorCorrelation e M i k p)
    (fun k ↦
      (measurable_outerFeatureMatrixFiberDirectTaylorCorrelation e target M i k).aemeasurable)

end RealTrigPolynomial

end

end MMNNTrain
