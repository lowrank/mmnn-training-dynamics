import MMNNTrain.Initialization.Compression.ComplexAnalytic.InitializationComplexDiskLatticeFullHiddenOuterEnvelope
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedPostKickHiddenCurve
import MMNNTrain.Initialization.EntryKick.Fields.InitializationFirstKickCompactifiedChordEnergyBridge
import MMNNTrain.Initialization.Fields.Score.InitializationCompactifiedExactScoreUniformPostKickLower
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A uniform initial hidden shell from the existing complex-disk event

The full-hidden disk event controls every initialized hidden coordinate on a
complex disk. Cauchy's estimate bounds its real derivative, and the mean
value theorem then controls every compactified source chord. This avoids the
coordinatewise `n * H` cap, which is too large at the manuscript schedule.
-/

namespace MMNNTrain

open MeasureTheory Set Metric

noncomputable section

/-- The disk event bounds each initialized hidden coordinate on the real
source interval. -/
theorem initializationFullHiddenDisk_abs_hiddenCoordinate_le
    {n r N : ℕ} {R nodeBound energyBound biasBound : ℝ}
    (hR : 0 < R) (hN : 0 < N) (hsource : 1 ≤ R)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    (i : Fin r) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i x| ≤
      initializationComplexDiskLatticeFullHiddenEnvelope
        n R N nodeBound energyBound biasBound := by
  have hxnorm : ‖(x : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    linarith
  have h := initializationComplexDiskLatticeFullHiddenGoodEvent_complexHiddenCoordinate_bound
    R nodeBound energyBound biasBound N hR hN hz i hxnorm
  rw [complexHiddenCoordinate_ofReal] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs,
    initializationComplexDiskLatticeFullHiddenEnvelope] using h

/-- Cauchy's estimate turns the same disk event into a uniform real first
derivative bound on the source interval. -/
theorem initializationFullHiddenDisk_abs_deriv_hiddenCoordinate_le
    {n r N : ℕ} {R nodeBound energyBound biasBound : ℝ}
    (hR : 0 < R) (hN : 0 < N) (hsource : 2 ≤ R)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    (i : Fin r) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |deriv (hiddenCoordinate (decodeInitialization z).1
      (decodeInitialization z).2 i) x| ≤
      initializationComplexDiskLatticeFullHiddenEnvelope
        n R N nodeBound energyBound biasBound := by
  let f : ℂ → ℂ := complexHiddenCoordinate
    (decodeInitialization z).1 (decodeInitialization z).2 i
  let C := initializationComplexDiskLatticeFullHiddenEnvelope
    n R N nodeBound energyBound biasBound
  have hf : Differentiable ℂ f :=
    differentiable_complexHiddenCoordinate _ _ _
  have hcircle : ∀ ζ ∈ sphere (x : ℂ) 1, ‖f ζ‖ ≤ C := by
    intro ζ hζ
    have hxnorm : ‖(x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hdist : ‖ζ - (x : ℂ)‖ = 1 := mem_sphere_iff_norm.mp hζ
    have hζnorm : ‖ζ‖ ≤ R := by
      calc
        ‖ζ‖ = ‖(ζ - (x : ℂ)) + (x : ℂ)‖ := by congr 1; ring
        _ ≤ ‖ζ - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
        _ ≤ R := by linarith
    simpa only [f, C, initializationComplexDiskLatticeFullHiddenEnvelope] using
      initializationComplexDiskLatticeFullHiddenGoodEvent_complexHiddenCoordinate_bound
        R nodeBound energyBound biasBound N hR hN hz i hζnorm
  have hcomplex : ‖deriv f (x : ℂ)‖ ≤ C := by
    simpa only [div_one] using
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (by norm_num : (0 : ℝ) < 1) hf.diffContOnCl hcircle
  have hreal : deriv (hiddenCoordinate (decodeInitialization z).1
      (decodeInitialization z).2 i) x = (deriv f (x : ℂ)).re := by
    have hderiv := (hf (x : ℂ)).hasDerivAt.real_of_complex
    have heq : (fun y : ℝ ↦ (f y).re) =
        hiddenCoordinate (decodeInitialization z).1 (decodeInitialization z).2 i := by
      funext y
      dsimp only [f]
      rw [complexHiddenCoordinate_ofReal]
      rfl
    rw [heq] at hderiv
    exact hderiv.deriv
  rw [hreal]
  exact (Complex.abs_re_le_norm _).trans hcomplex

/-- All compactified initial chords, including the diagonal derivative, have
the same width-independent coordinate cap. -/
theorem initializationFullHiddenDisk_abs_hiddenCoordinateCompactifiedDividedDifference_le
    {n r N : ℕ} {R nodeBound energyBound biasBound : ℝ}
    (hR : 0 < R) (hN : 0 < N) (hsource : 2 ≤ R)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    (i : Fin r) {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    |hiddenCoordinateCompactifiedDividedDifference (decodeInitialization z).1
      (decodeInitialization z).2 i x y| ≤
      initializationComplexDiskLatticeFullHiddenEnvelope
        n R N nodeBound energyBound biasBound := by
  let fixed := (decodeInitialization z).1
  let trainable := (decodeInitialization z).2
  let f := hiddenCoordinate fixed trainable i
  let C := initializationComplexDiskLatticeFullHiddenEnvelope
    n R N nodeBound energyBound biasBound
  by_cases hxy : x = y
  · subst y
    simpa only [hiddenCoordinateCompactifiedDividedDifference, ↓reduceIte, f, C,
      fixed, trainable] using
      initializationFullHiddenDisk_abs_deriv_hiddenCoordinate_le
        hR hN hsource hz i hx
  · have hderiv : ∀ t ∈ Icc (-1 : ℝ) 1, ‖deriv f t‖ ≤ C := by
      intro t ht
      simpa only [f, C, fixed, trainable, Real.norm_eq_abs] using
        initializationFullHiddenDisk_abs_deriv_hiddenCoordinate_le
          hR hN hsource hz i ht
    have hdiff : ∀ t ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ f t := by
      intro t _
      exact (hasDerivAt_hiddenCoordinate fixed trainable i t).differentiableAt
    have hmv : |f x - f y| ≤ C * |x - y| := by
      simpa only [Real.norm_eq_abs] using
        (Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv
          (convex_Icc _ _) hy hx)
    have hdiffpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    unfold hiddenCoordinateCompactifiedDividedDifference
    rw [ite_eq_right hxy, abs_div]
    exact (div_le_iff₀ hdiffpos).mpr hmv

/-- The complex-disk event gives the manuscript's initial compactified-chord
energy form without a factor of the input width in the coordinate cap. -/
theorem initializationFullHiddenDisk_initialHiddenChordEnergy_le
    {n r N : ℕ} {R nodeBound energyBound biasBound : ℝ}
    (hR : 0 < R) (hN : 0 < N) (hsource : 2 ≤ R)
    (hnodeBound : 0 ≤ nodeBound) (hbiasBound : 0 ≤ biasBound)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    (∑ i : Fin r,
      (hiddenCoordinateCompactifiedDividedDifference (decodeInitialization z).1
        (decodeInitialization z).2 i x y) ^ 2) ≤
      (r : ℝ) *
        (initializationComplexDiskLatticeFullHiddenEnvelope
          n R N nodeBound energyBound biasBound) ^ 2 := by
  let C := initializationComplexDiskLatticeFullHiddenEnvelope
    n R N nodeBound energyBound biasBound
  have hC : 0 ≤ C := initializationComplexDiskLatticeFullHiddenEnvelope_nonneg
    n R N nodeBound energyBound biasBound hR hN hnodeBound hbiasBound
  calc
    (∑ i : Fin r,
      (hiddenCoordinateCompactifiedDividedDifference (decodeInitialization z).1
        (decodeInitialization z).2 i x y) ^ 2) ≤
        ∑ _i : Fin r, C ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact sq_le_sq.mpr (by
        simpa only [abs_of_nonneg hC, C] using
          initializationFullHiddenDisk_abs_hiddenCoordinateCompactifiedDividedDifference_le
            hR hN hsource hz i hx hy)
    _ = (r : ℝ) * C ^ 2 := by simp

/-- Euclidean form of the initial compactified-chord shell. -/
theorem initializationFullHiddenDisk_norm_initialHiddenChord_le
    {n r N : ℕ} {R nodeBound energyBound biasBound : ℝ}
    (hR : 0 < R) (hN : 0 < N) (hsource : 2 ≤ R)
    (hnodeBound : 0 ≤ nodeBound) (hbiasBound : 0 ≤ biasBound)
    {z : InitializationCoordinate n r → ℝ}
    (hz : z ∈ initializationComplexDiskLatticeFullHiddenGoodEvent
      n r R N nodeBound energyBound biasBound)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    ‖hiddenCurveCompactifiedDividedDifferenceEuclideanVector
      (decodeInitialization z).1 (decodeInitialization z).2 x y‖ ≤
      Real.sqrt ((r : ℝ) *
        (initializationComplexDiskLatticeFullHiddenEnvelope
          n R N nodeBound energyBound biasBound) ^ 2) := by
  rw [norm_hiddenCurveCompactifiedDividedDifferenceEuclideanVector]
  exact Real.sqrt_le_sqrt
    (initializationFullHiddenDisk_initialHiddenChordEnergy_le
      hR hN hsource hnodeBound hbiasBound hz hx hy)

/-- The exact score event and the disk shell imply a uniform post-kick chord
lower bound with the improved initial envelope. -/
theorem fullEntryEvent_inter_fullHiddenDisk_inter_compl_exactScore_subset_postKickUniform
    {n r N : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    (R nodeBound energyBound biasBound expansion u : ℝ)
    (hn : n ≠ 0) (hR : 0 < R) (hN : 0 < N) (hsource : 2 ≤ R)
    (hnodeBound : 0 ≤ nodeBound) (hbiasBound : 0 ≤ biasBound)
    (hu : 0 ≤ u)
    (hmargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) *
        (initializationComplexDiskLatticeFullHiddenEnvelope
          n R N nodeBound energyBound biasBound) ^ 2)) :
    fullEntryEvent n r B A W H ∩
        initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound ∩
        (compactifiedExactScoreEndpointSmallEvent target u)ᶜ ⊆
      initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
        n r target expansion
          ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
            Real.sqrt ((r : ℝ) *
              (initializationComplexDiskLatticeFullHiddenEnvelope
                n R N nodeBound energyBound biasBound) ^ 2)) ^ 2) := by
  intro z hz k
  have hfrequency : ∀ j, |(decodeInitialization z).1.innerFrequency j| ≤ 1 := by
    apply decodeInitialization_innerFrequency_abs_le_one_of_mem_allInnerFrequencyUnitEvent z
    exact basicEntryUniformSupportEvent_mem_allInnerFrequencyUnitEvent B A W z
      (fullEntryEvent_mem_basicEntryUniformSupportEvent B A W H z hz.1.1)
  have hscore : initialHiddenKickCompactifiedChordScoreEnergyAtLeast
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
      k.1.1 k.1.2 (u ^ 2) := by
    change u ^ 2 ≤ ∑ i, (initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        k.1.1 k.1.2 i) ^ 2
    let S := ∑ i, (initialHiddenKickCompactifiedChordScore
      (nonAmplitudeEnvironmentTuple n r z) target.eval
      (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
        k.1.1 k.1.2 i) ^ 2
    have hnot : ¬ ‖initialHiddenKickCompactifiedChordScoreEuclideanVector
        (nonAmplitudeEnvironmentTuple n r z) target.eval
        (initializationOutputAmplitudeVector n r z) (decodeInitialization z).1
          k.1.1 k.1.2‖ ≤ u := by
      intro hk
      apply hz.2
      exact ⟨k, hk⟩
    have hroot : u < Real.sqrt S := by
      rw [norm_initialHiddenKickCompactifiedChordScoreEuclideanVector] at hnot
      exact lt_of_not_ge hnot
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsqrt : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS
    dsimp only [S] at hsqrt ⊢
    nlinarith [Real.sqrt_nonneg S]
  have hinitial := initializationFullHiddenDisk_norm_initialHiddenChord_le
    hR hN hsource hnodeBound hbiasBound hz.1.2 k.2.1 k.2.2
  exact initialHiddenKickCompactifiedChordScoreEnergyAtLeast_firstKick_hiddenChordEnergy_lower
    z target.continuous_eval hn expansion k.1.1 k.1.2 (u ^ 2)
      (Real.sqrt ((r : ℝ) *
        (initializationComplexDiskLatticeFullHiddenEnvelope
          n R N nodeBound energyBound biasBound) ^ 2))
      hfrequency (sq_nonneg u) hinitial hscore hmargin

/-- The eventwise compactified-score handoff has an unconditional tail form.
It is the direct probability splice needed after the chart-uniform lower
score in manuscript equation `eq: component exact kick lower`; the lower
margin and all three component tails deliberately remain hypotheses. -/
theorem measure_initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent_compl_le_of_fullEntry_disk_score
    {n r N : ℕ} (B A W H : ℝ) (target : RealTrigPolynomial)
    (R nodeBound energyBound biasBound expansion u : ℝ)
    (hn : n ≠ 0) (hR : 0 < R) (hN : 0 < N) (hsource : 2 ≤ R)
    (hnodeBound : 0 ≤ nodeBound) (hbiasBound : 0 ≤ biasBound) (hu : 0 ≤ u)
    {entryFailure diskFailure scoreFailure : ENNReal}
    (hentryTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (fullEntryEvent n r B A W H)ᶜ ≤ entryFailure)
    (hdiskTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationComplexDiskLatticeFullHiddenGoodEvent
          n r R N nodeBound energyBound biasBound)ᶜ ≤ diskFailure)
    (hscoreTail :
      (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (compactifiedExactScoreEndpointSmallEvent target u) ≤ scoreFailure)
    (hmargin : 0 ≤ Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
      Real.sqrt ((r : ℝ) *
        (initializationComplexDiskLatticeFullHiddenEnvelope
          n R N nodeBound energyBound biasBound) ^ 2)) :
    (initializationProbabilitySpace n r : Measure (InitializationCoordinate n r → ℝ))
        (initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
          n r target expansion
            ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
              Real.sqrt ((r : ℝ) *
                (initializationComplexDiskLatticeFullHiddenEnvelope
                  n R N nodeBound energyBound biasBound) ^ 2)) ^ 2))ᶜ ≤
      entryFailure + diskFailure + scoreFailure := by
  let μ : Measure (InitializationCoordinate n r → ℝ) := initializationProbabilitySpace n r
  let F := fullEntryEvent n r B A W H
  let D := initializationComplexDiskLatticeFullHiddenGoodEvent
    n r R N nodeBound energyBound biasBound
  let S : Set (InitializationCoordinate n r → ℝ) :=
    compactifiedExactScoreEndpointSmallEvent target u
  let P := initializationPostFirstKickCompactifiedChordUniformEnergyLowerEvent
    n r target expansion
      ((Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) *
          (initializationComplexDiskLatticeFullHiddenEnvelope
            n R N nodeBound energyBound biasBound) ^ 2)) ^ 2)
  have hsubset : F ∩ D ∩ Sᶜ ⊆ P := by
    simpa only [F, D, S, P] using
      fullEntryEvent_inter_fullHiddenDisk_inter_compl_exactScore_subset_postKickUniform
        B A W H target R nodeBound energyBound biasBound expansion u hn hR hN hsource
          hnodeBound hbiasBound hu hmargin
  have hcompl : Pᶜ ⊆ (Fᶜ ∪ Dᶜ) ∪ S := by
    intro z hz
    by_cases hF : z ∈ F
    · by_cases hD : z ∈ D
      · by_cases hS : z ∈ S
        · exact Or.inr hS
        · exact False.elim (hz (hsubset ⟨⟨hF, hD⟩, hS⟩))
      · exact Or.inl (Or.inr hD)
    · exact Or.inl (Or.inl hF)
  calc
    μ Pᶜ ≤ μ ((Fᶜ ∪ Dᶜ) ∪ S) := measure_mono hcompl
    _ ≤ μ (Fᶜ ∪ Dᶜ) + μ S := measure_union_le _ _
    _ = μ S + μ (Fᶜ ∪ Dᶜ) := add_comm _ _
    _ ≤ μ S + (μ Fᶜ + μ Dᶜ) := add_le_add_right (measure_union_le _ _) _
    _ = (μ Fᶜ + μ Dᶜ) + μ S := add_comm _ _
    _ ≤ entryFailure + diskFailure + scoreFailure :=
      add_le_add (add_le_add hentryTail hdiskTail) hscoreTail

/-- A normalized score margin dominates the localized Gaussian Schur
threshold. This is the scalar condition to be checked at manuscript scales. -/
theorem canonicalLowerChordThreshold_le_diskScoreMargin_sq
    (r : ℕ) {C expansion u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hdominance : C + Real.sqrt (6144 * Real.pi) ≤ |expansion| * u) :
    6144 * Real.pi * (r : ℝ) ≤
      (Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * C ^ 2)) ^ 2 := by
  have hscore : Real.sqrt (u ^ 2) = u := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
  have hinitial : Real.sqrt ((r : ℝ) * C ^ 2) = Real.sqrt (r : ℝ) * C := by
    rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
  have hthreshold : Real.sqrt (6144 * Real.pi * (r : ℝ)) =
      Real.sqrt (r : ℝ) * Real.sqrt (6144 * Real.pi) := by
    rw [show 6144 * Real.pi * (r : ℝ) = (r : ℝ) * (6144 * Real.pi) by ring]
    exact Real.sqrt_mul (Nat.cast_nonneg r) _
  have hroot : Real.sqrt (6144 * Real.pi * (r : ℝ)) ≤
      Real.sqrt (r : ℝ) * |expansion| * Real.sqrt (u ^ 2) -
        Real.sqrt ((r : ℝ) * C ^ 2) := by
    rw [hthreshold, hscore, hinitial]
    have hscaled := mul_le_mul_of_nonneg_left hdominance
      (Real.sqrt_nonneg (r : ℝ))
    nlinarith
  have hsq := pow_le_pow_left₀
    (Real.sqrt_nonneg (6144 * Real.pi * (r : ℝ))) hroot 2
  rw [Real.sq_sqrt (by positivity : 0 ≤ 6144 * Real.pi * (r : ℝ))] at hsq
  exact hsq

end

end MMNNTrain
