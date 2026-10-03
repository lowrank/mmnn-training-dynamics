import MMNNTrain.Paper.ExactKickPointH10EnvironmentMoment
import MMNNTrain.Paper.ExactKickPointH10FiniteUnion

/-!
## Mathematical correspondence

Role: Paper-specific moment, environment, or chord proof step.
Mathematical content: Unions the good-environment coordinate derivative moment tails over the hidden
coordinates and derivative starts.
Lean entry:
`measure_iUnion_exactKickPointH10CoordinateDerivative_goodEnvironment_abs_gt_scaled_logpow_le`.
Manuscript references (secondary): `lem: exact kick upper`.
A supporting module is not by itself a proof of the full referenced paper statement.
-/

/-!
# Good-environment finite union for exact-kick point-score derivatives

The fixed-environment high-moment estimate is applied to the globally
measurable, zero-extended coordinate energy.  The existing scalar Markov
schedule and finite-union adapter then handle all hidden coordinates and
derivative starts `0` through `8` in one step.
-/

namespace MMNNTrain

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The good-environment tail for all hidden coordinates and derivative
starts `0` through `8`.  The moment order is `q = m + 1`; the chosen scale
`Rtail = 2 * sqrt 11 * (1 + coefficientSum)` makes `6 * Rtail` exactly the
constant in the fixed-coordinate moment bound.  Its only probabilistic
inputs are the already established good-environment moment theorem and the
existing scalar Markov/finite-union adapter. -/
theorem measure_iUnion_exactKickPointH10CoordinateDerivative_goodEnvironment_abs_gt_scaled_logpow_le
    {n r : ℕ} (hn : 0 < n) (hr : 25 ≤ r) (threshold : ℝ)
    (hthreshold : threshold ≤ (n : ℝ) / (2 * (r : ℝ)))
    (target : RealTrigPolynomial) (htarget : populationNormSq target.eval = 1)
    (hRscale : (1 + target.coefficientSum) ^ 2 ≤ (r : ℝ) / 4)
    (D K : ℝ) (hlog : 1 < Real.log (n : ℝ)) (hD : 0 < D) (hK : 0 < K)
    (m : ℕ) (hm : 1 ≤ m)
    (hcharge :
      6 * (6 * (2 * Real.sqrt 11 * (1 + target.coefficientSum))) ^ (m + 1) *
          ((m + 1).factorial : ℝ) ≤
        (Real.log (n : ℝ)) ^ (K * ((m + 1 : ℕ) : ℝ) - D)) :
    let μ : Measure (InitializationCoordinate n r → ℝ) :=
      initializationProbabilitySpace n r
    let X := nonAmplitudeEnvironmentTuple n r
    let Y := initializationOutputAmplitudeVector n r
    let E := exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
    μ (⋃ ij : Fin r × Fin 9, {z |
      X z ∈ E ∧
        (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
          |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
            (X z) target.eval (Y z) ij.1 ij.2.1|}) ≤
      ((r : ℝ≥0∞) * 9) * ENNReal.ofReal (logarithmicTailTolerance n D) := by
  dsimp only
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let X := nonAmplitudeEnvironmentTuple n r
  let Y := initializationOutputAmplitudeVector n r
  let E := exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
  let P : (InitializationCoordinate n r → ℝ) →
      NonAmplitudeEnvironment n r × (Fin n → ℝ) := fun z ↦ (X z, Y z)
  let g : (Fin r × Fin 9) → (NonAmplitudeEnvironment n r × (Fin n → ℝ)) → ℝ :=
    fun ij ea ↦ exactKickPointScoreH10CoordinateIntegratedEnergyFormula
      ea.1 target.eval ea.2 ij.1 ij.2.1
  let Rtail : ℝ := 2 * Real.sqrt 11 * (1 + target.coefficientSum)
  let q : ℝ := ((m + 1 : ℕ) : ℝ)
  let f : (Fin r × Fin 9) → (InitializationCoordinate n r → ℝ) → ℝ :=
    fun ij ↦ (E.preimage X).indicator (g ij ∘ P)
  have hrpos : 0 < r := by omega
  have hq : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (show 2 ≤ m + 1 by omega)
  have hqne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcoeff : 0 ≤ target.coefficientSum := target.coefficientSum_nonneg
  have hRtail : 0 < Rtail := by
    dsimp [Rtail]
    positivity
  have hbase : 6 * Rtail = 12 * Real.sqrt 11 * (1 + target.coefficientSum) := by
    dsimp [Rtail]
    ring
  have hX : Measurable X := by
    simpa only [X] using measurable_initializationNonAmplitudeEnvironmentTuple n r
  have hY : Measurable Y := by
    simpa only [Y] using measurable_initializationOutputAmplitudeVector n r
  have hP : Measurable P := by
    simpa only [P] using hX.prodMk hY
  have hE : MeasurableSet E :=
    measurableSet_exactKickUpperAmplitudeMomentGoodEnvironment n r threshold
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hEnvprob : IsProbabilityMeasure (μ.map X) :=
    Measure.isProbabilityMeasure_map hX.aemeasurable
  have hEprob : (μ.map X) E ≤ 1 := by
    calc
      (μ.map X) E ≤ (μ.map X) Set.univ := measure_mono (Set.subset_univ E)
      _ = 1 := measure_univ
  have hf : ∀ ij, AEMeasurable
      (fun z ↦ ENNReal.ofReal (|f ij z| ^ ((m + 1 : ℕ) : ℝ))) μ := by
    intro ij
    have hqnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    have hpow : Continuous (fun x : ℝ ↦ |x| ^ ((m + 1 : ℕ) : ℝ)) :=
      (Real.continuous_rpow_const hqnonneg).comp continuous_abs
    have hEnergy : Measurable (g ij) := by
      simpa only [g] using
        measurable_exactKickPointScoreH10CoordinateIntegratedEnergyFormula
          target.eval target.continuous_eval ij.1 ij.2.1
    have hEnergySample : Measurable (g ij ∘ P) := hEnergy.comp hP
    have hF : Measurable (fun z ↦ f ij z) := by
      change Measurable ((E.preimage X).indicator (g ij ∘ P))
      exact hEnergySample.indicator (hE.preimage hX)
    exact (ENNReal.measurable_ofReal.comp
      (hpow.measurable.comp hF)).aemeasurable
  have hmoment : ∀ ij,
      ∫⁻ z, ENNReal.ofReal (|f ij z| ^ ((m + 1 : ℕ) : ℝ)) ∂μ ≤
        ENNReal.ofReal (6 * ((m + 1 : ℕ) : ℝ) *
          (6 * Rtail / Real.sqrt (r : ℝ)) ^ ((m + 1 : ℕ) : ℝ) *
          Real.Gamma ((m + 1 : ℕ) : ℝ)) := by
    intro ij
    have hgood :=
      lintegral_exactKickPointScoreIteratedDerivativeH10Coordinate_rpow_on_goodEnvironment_le
        hn hr threshold hthreshold target htarget hRscale ij.1 ij.2.1 (p := q) hq
    have hgood' :
        ∫⁻ z, (Set.indicator {z | X z ∈ E}
          (fun z ↦ ENNReal.ofReal
            (|exactKickPointScoreH10CoordinateIntegratedEnergyFormula
              (X z) target.eval (Y z) ij.1 ij.2.1| ^ ((m + 1 : ℕ) : ℝ))) z) ∂μ ≤
          ENNReal.ofReal (6 * q *
            (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
              Real.sqrt (r : ℝ)) ^ q * Real.Gamma q) *
            (μ.map X) E := by
      simpa only [μ, X, Y, E, q] using hgood
    calc
      ∫⁻ z, ENNReal.ofReal (|f ij z| ^ ((m + 1 : ℕ) : ℝ)) ∂μ =
          ∫⁻ z, (Set.indicator {z | X z ∈ E}
            (fun z ↦ ENNReal.ofReal
              (|exactKickPointScoreH10CoordinateIntegratedEnergyFormula
                (X z) target.eval (Y z) ij.1 ij.2.1| ^ ((m + 1 : ℕ) : ℝ))) z) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [] with z
        by_cases hz : X z ∈ E
        · have hgood : z ∈ E.preimage X := Set.mem_preimage.mpr hz
          have hvalue : f ij z =
              exactKickPointScoreH10CoordinateIntegratedEnergyFormula
                (X z) target.eval (Y z) ij.1 ij.2.1 := by
            change (E.preimage X).indicator (g ij ∘ P) z = _
            rw [Set.indicator_of_mem hgood]
            rfl
          rw [hvalue]
          simp [hz]
        · have hbad : z ∉ E.preimage X := by
            simpa using hz
          have hzero : |f ij z| = 0 := by
            change |(E.preimage X).indicator (g ij ∘ P) z| = 0
            rw [Set.indicator_of_notMem hbad]
            simp
          rw [hzero]
          rw [Real.zero_rpow hqne]
          simp [hz]
      _ ≤ ENNReal.ofReal (6 * q *
          (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
            Real.sqrt (r : ℝ)) ^ q * Real.Gamma q) *
            (μ.map X) E := hgood'
      _ ≤ ENNReal.ofReal (6 * q *
          (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
            Real.sqrt (r : ℝ)) ^ q * Real.Gamma q) := by
        calc
          _ ≤ ENNReal.ofReal (6 * q *
              (12 * Real.sqrt 11 * (1 + target.coefficientSum) /
                Real.sqrt (r : ℝ)) ^ q * Real.Gamma q) * 1 :=
            by gcongr
          _ = _ := by simp
      _ = ENNReal.ofReal (6 * ((m + 1 : ℕ) : ℝ) *
          (6 * Rtail / Real.sqrt (r : ℝ)) ^ ((m + 1 : ℕ) : ℝ) *
          Real.Gamma ((m + 1 : ℕ) : ℝ)) := by
        simp only [q, hbase]
  have htail := measure_iUnion_exactKickCoordinate_abs_gt_scaled_logpow_le_of_moment
    μ f n r D K Rtail m hlog hrpos hD hK hRtail hcharge hf hmoment
  have hsubset :
      (⋃ ij : Fin r × Fin 9, {z | X z ∈ E ∧
        (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
          |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
            (X z) target.eval (Y z) ij.1 ij.2.1|}) ⊆
        ⋃ ij : Fin r × Fin 9, {z |
          (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) < |f ij z|} := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨ij, hij⟩
    apply Set.mem_iUnion.mpr
    refine ⟨ij, ?_⟩
    rcases hij with ⟨he, hlarge⟩
    have hgood : z ∈ E.preimage X := Set.mem_preimage.mpr he
    have hvalue : f ij z =
        exactKickPointScoreH10CoordinateIntegratedEnergyFormula
          (X z) target.eval (Y z) ij.1 ij.2.1 := by
      change (E.preimage X).indicator (g ij ∘ P) z = _
      rw [Set.indicator_of_mem hgood]
      rfl
    change (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) < |f ij z|
    rw [hvalue]
    exact hlarge
  calc
    μ (⋃ ij : Fin r × Fin 9, {z | X z ∈ E ∧
        (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) <
          |exactKickPointScoreH10CoordinateIntegratedEnergyFormula
            (X z) target.eval (Y z) ij.1 ij.2.1|}) ≤
        μ (⋃ ij : Fin r × Fin 9, {z |
          (Real.log (n : ℝ)) ^ K / Real.sqrt (r : ℝ) < |f ij z|}) :=
      measure_mono hsubset
    _ ≤ (Fintype.card (Fin r × Fin 9) : ℝ≥0∞) *
        ENNReal.ofReal (logarithmicTailTolerance n D) := htail
    _ = ((r : ℝ≥0∞) * 9) * ENNReal.ofReal (logarithmicTailTolerance n D) := by
      simp [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]

end

end MMNNTrain
